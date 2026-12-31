import OMAReductions.R_sharp_plane_spanner_stretch_factor_R1_H2_R1
-- Based on Mo, Cheng and Ding, Ramulux (Apache-2.0), arXiv:2612.41435
-- https://github.com/MoGuanlin/ramulux at f6adf19. Modified for the finite graph interface,
-- with a direct induction on the charge of a strip, avoiding any initial price assumption.

private theorem circleMap_zero_norm_arg (z : ℂ) : circleMap 0 ‖z‖ z.arg = z := by
  rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]

private theorem Filter.Tendsto.im {α : Type*} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (h : Filter.Tendsto f l (nhds z)) : Filter.Tendsto (fun a => (f a).im) l (nhds z.im) :=
  (Complex.continuous_im.tendsto _).comp h

private theorem Filter.Tendsto.re {α : Type*} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (h : Filter.Tendsto f l (nhds z)) : Filter.Tendsto (fun a => (f a).re) l (nhds z.re) :=
  (Complex.continuous_re.tendsto _).comp h

private theorem tendsto_nhds_unique_of_forall {α β : Type*} [TopologicalSpace β] [T2Space β]
    {f g : α → β} {l : Filter α} [l.NeBot] {a b : β}
    (h : Filter.Tendsto f l (nhds a)) (k : Filter.Tendsto g l (nhds b))
    (e : ∀ i, f i = g i) : a = b :=
  tendsto_nhds_unique (h.congr e) k
noncomputable section




namespace DelaunayDirect

open EuclideanGeometry

abbrev Point := EuclideanSpace ℝ (Fin 2)

variable {S : Finset Point}

def Consecutive (x y : S) : Prop :=
  x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : Point) (z : Point) (y : Point)

def Compatible (G : SimpleGraph S) (x y : S) : Prop :=
  ∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : Point⦄,
    Sbtw ℝ (x : Point) z (y : Point) → Sbtw ℝ (u : Point) z (v : Point) →
    s(x, y) = s(u, v)

def EmptyCircle (S : Finset Point) (c : Sphere Point) : Prop :=
  ∀ z : S, c.radius ≤ dist (z : Point) c.center

structure LegalDelaunay (S : Finset Point) where
  card_ge : 2 ≤ S.card
  graph : SimpleGraph S
  clear : ∀ ⦃x y⦄, graph.Adj x y → Consecutive x y
  noncrossing : ∀ ⦃x y⦄, graph.Adj x y → Compatible graph x y
  maximal : ∀ ⦃x y⦄, Consecutive x y → Compatible graph x y → graph.Adj x y
  empty_circle : ∀ ⦃x y⦄, graph.Adj x y →
    ∃ c : Sphere Point, (x : Point) ∈ c ∧ (y : Point) ∈ c ∧ EmptyCircle S c

def powerDifference (c d : Sphere Point) : Point →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x => c.power x - d.power x)
    ((2 : ℝ) • innerₗ Point (d.center - c.center)) 0 fun x => by
      simp only [Sphere.power, dist_eq_norm, norm_sub_sq_real, vsub_eq_sub, sub_zero,
        LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, vadd_eq_add, inner_sub_left,
        real_inner_comm, inner_zero_left, norm_zero]
      ring

@[simp] theorem powerDifference_apply (c d : Sphere Point) (x : Point) :
    powerDifference c d x = c.power x - d.power x := rfl

namespace EmptyCircle

theorem consecutive {c : Sphere Point} (hc : EmptyCircle S c) {x y : S} (hxy : x ≠ y)
    (hx : (x : Point) ∈ c) (hy : (y : Point) ∈ c) : Consecutive x y := by
  refine ⟨hxy, fun z hz => ?_⟩
  exact (c.dist_center_lt_radius_of_sbtw hx hy hz).not_ge ((hc z).trans_eq (_root_.dist_comm _ _))

private theorem compare_chord {c d : Sphere Point} {a b z : Point}
    (ha : a ∈ c) (hb : b ∈ c) (hz : Sbtw ℝ a z b)
    (hda : 0 ≤ d.power a) (hdb : 0 ≤ d.power b) :
    c.power z ≤ d.power z ∧ (d.power z ≤ c.power z → d.power a = 0 ∧ d.power b = 0) := by
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hz.mem_image_Ioo
  have he : d.power (AffineMap.lineMap a b r) - c.power (AffineMap.lineMap a b r) =
      (1 - r) * (d.power a - c.power a) + r * (d.power b - c.power b) := by
    simpa only [powerDifference_apply, AffineMap.lineMap_apply_ring] using
      (powerDifference d c).apply_lineMap a b r
  have hc {p : Point} : c.power p = 0 ↔ p ∈ c :=
    Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)
  rw [hc.mpr ha, hc.mpr hb, sub_zero, sub_zero] at he
  have h₁ := mul_nonneg (sub_nonneg.mpr hr'.le) hda
  have h₂ := mul_nonneg hr.le hdb
  refine ⟨sub_nonneg.mp (he.symm ▸ add_nonneg h₁ h₂), fun h => ?_⟩
  have hzero := sub_nonpos.mpr h
  rw [he] at hzero
  exact ⟨(mul_eq_zero.mp (le_antisymm (by linarith) h₁)).resolve_left (sub_pos.mpr hr').ne',
    (mul_eq_zero.mp (le_antisymm (by linarith) h₂)).resolve_left hr.ne'⟩

theorem mem_of_chord_intersection {c d : Sphere Point} (hc : EmptyCircle S c)
    (hd : EmptyCircle S d) {x y u v : S} {z : Point}
    (hx : (x : Point) ∈ c) (hy : (y : Point) ∈ c)
    (hu : (u : Point) ∈ d) (hv : (v : Point) ∈ d)
    (hxy : Sbtw ℝ (x : Point) z (y : Point)) (huv : Sbtw ℝ (u : Point) z (v : Point)) :
    (u : Point) ∈ c ∧ (v : Point) ∈ c := by
  have hr := Sphere.radius_nonneg_of_mem hx
  have hp (w : S) := (Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr (hc w)
  have hq (w : S) := (Sphere.power_nonneg_iff_radius_le_dist_center
    (Sphere.radius_nonneg_of_mem hu)).mpr (hd w)
  have hle := (compare_chord hx hy hxy (hq x) (hq y)).1
  simp only [← Sphere.power_eq_zero_iff_mem_sphere hr]
  exact (compare_chord hu hv huv (hp u) (hp v)).2 hle

end EmptyCircle

namespace LegalDelaunay

variable (D : LegalDelaunay S) {x y : S}

theorem adj_of_strict_empty_circle (hxy : x ≠ y) {c : Sphere Point}
    (hx : (x : Point) ∈ c) (hy : (y : Point) ∈ c)
    (hout : ∀ z : S, z ≠ x → z ≠ y → c.radius < dist (z : Point) c.center) :
    D.graph.Adj x y := by
  have hc : EmptyCircle S c := by
    intro z
    by_cases hzx : z = x
    · exact hzx.symm ▸ (mem_sphere.mp hx).ge
    by_cases hzy : z = y
    · exact hzy.symm ▸ (mem_sphere.mp hy).ge
    exact (hout z hzx hzy).le
  have only_endpoints (z : S) (hz : (z : Point) ∈ c) : z = x ∨ z = y := by
    by_contra! h
    exact (hout z h.1 h.2).not_ge (mem_sphere.mp hz).le
  refine D.maximal (hc.consecutive hxy hx hy) ?_
  intro u v huv z hxy' huv'
  obtain ⟨d, hu, hv, hd⟩ := D.empty_circle huv
  obtain ⟨hu', hv'⟩ := hc.mem_of_chord_intersection hd hx hy hu hv hxy' huv'
  have hne := huv.ne
  rw [Sym2.eq_iff]
  grind [only_endpoints u hu', only_endpoints v hv']

theorem exists_in_diameter (hxy : x ≠ y) (hn : ¬ D.graph.Adj x y) :
    ∃ z : S, z ≠ x ∧ z ≠ y ∧
      dist (z : Point) (midpoint ℝ (x : Point) (y : Point)) ≤ dist x y / 2 := by
  by_contra! h
  have hd := Sphere.isDiameter_ofDiameter (x : Point) (y : Point)
  exact hn (D.adj_of_strict_empty_circle hxy hd.left_mem hd.right_mem h)

theorem pair_induction (P : S → S → Prop) (refl : ∀ x, P x x)
    (edge : ∀ x y, D.graph.Adj x y → P x y)
    (split : ∀ x y z : S, x ≠ y → z ≠ x → z ≠ y →
      dist (z : Point) (midpoint ℝ (x : Point) (y : Point)) ≤ dist x y / 2 →
      P x z → P z y → P x y) (p q : S) : P p q := by
  by_contra hpq
  let T := {r : S × S // ¬ P r.1 r.2}
  have : Nonempty T := ⟨⟨(p, q), hpq⟩⟩
  obtain ⟨⟨⟨x, y⟩, hbad⟩, hmin⟩ := Finite.exists_min (fun r : T => dist r.val.1 r.val.2)
  have ih (a b : S) (hlt : dist a b < dist x y) : P a b := by
    by_contra hab
    exact hlt.not_ge (hmin ⟨(a, b), hab⟩)
  have hxy : x ≠ y := fun e => hbad (e ▸ refl x)
  obtain ⟨z, hzx, hzy, hz⟩ := D.exists_in_diameter hxy (fun h => hbad (edge x y h))
  have h := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (z : Point) (x : Point) (y : Point)
  change dist z x ^ 2 + dist z y ^ 2 = 2 * (_ + (dist x y / 2) ^ 2) at h
  have hsq := (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).mpr hz
  apply hbad
  refine split x y z hxy hzx hzy hz (ih x z ?_) (ih z y ?_)
  · rw [_root_.dist_comm x z]
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    nlinarith only [h, hsq, sq_pos_of_pos (dist_pos.mpr hzy)]
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    nlinarith only [h, hsq, sq_pos_of_pos (dist_pos.mpr hzx)]

theorem preconnected : D.graph.Preconnected :=
  D.pair_induction D.graph.Reachable SimpleGraph.Reachable.refl (fun _ _ h => h.reachable)
    (fun _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)

end LegalDelaunay

def Admissible (D : LegalDelaunay S) (h : S → ℝ) : Prop :=
  ∀ ⦃x y : S⦄, D.graph.Adj x y → |h x - h y| ≤ dist x y

def edgeLength : Sym2 S → ℝ := Sym2.lift ⟨dist, _root_.dist_comm⟩

def walkLength {G : SimpleGraph S} {x y : S} (w : G.Walk x y) : ℝ :=
  (w.edges.map edgeLength).sum

section Walk

variable {G : SimpleGraph S} {x y z : S}

@[simp] theorem walkLength_nil (x : S) : walkLength (G := G) (.nil : G.Walk x x) = 0 := rfl

@[simp] theorem walkLength_cons (h : G.Adj x y) (w : G.Walk y z) :
    walkLength (w.cons h) = dist x y + walkLength w := rfl

@[simp] theorem walkLength_append (w : G.Walk x y) (v : G.Walk y z) :
    walkLength (w.append v) = walkLength w + walkLength v := by
  simp [walkLength, SimpleGraph.Walk.edges_append]

@[simp] theorem walkLength_reverse (w : G.Walk x y) :
    walkLength w.reverse = walkLength w := by
  simp [walkLength, SimpleGraph.Walk.edges_reverse]

theorem walkLength_bypass_le [DecidableEq S] (w : G.Walk x y) :
    walkLength w.bypass ≤ walkLength w := by
  apply (w.edges_bypass_sublist_edges.map edgeLength).sum_le_sum
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact Sym2.inductionOn e fun a b => (dist_nonneg : 0 ≤ dist a b)

end Walk

def d_D (D : LegalDelaunay S) (x y : S) : ℝ :=
  sInf (Set.range fun w : D.graph.Walk x y => walkLength w)

section Distance

variable {D : LegalDelaunay S} {x y : S} {h : S → ℝ}

theorem Admissible.le_walkLength (hh : Admissible D h) (w : D.graph.Walk x y) :
    |h x - h y| ≤ walkLength w := by
  induction w with
  | nil => simp
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem Admissible.dist_right (D : LegalDelaunay S) (z : S) :
    Admissible D (fun x => dist x z) :=
  fun _ _ _ => abs_dist_sub_le _ _ _

theorem d_D_le_walkLength (w : D.graph.Walk x y) : d_D D x y ≤ walkLength w := by
  refine csInf_le ⟨dist x y, ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  simpa [abs_of_nonneg dist_nonneg] using (Admissible.dist_right D y).le_walkLength v

theorem exists_shortest_path (D : LegalDelaunay S) (x y : S) :
    ∃ w : D.graph.Path x y, walkLength w.val = d_D D x y := by
  classical
  obtain ⟨v⟩ := D.preconnected x y
  have : Nonempty (D.graph.Path x y) := ⟨v.toPath⟩
  obtain ⟨w, hw⟩ := Finite.exists_min (fun p : D.graph.Path x y => walkLength p.val)
  refine ⟨w, le_antisymm (le_csInf ⟨_, v, rfl⟩ ?_) (d_D_le_walkLength w.val)⟩
  rintro _ ⟨u, rfl⟩
  exact (hw u.toPath).trans (walkLength_bypass_le u)

theorem Admissible.le_d_D (hh : Admissible D h) (x y : S) :
    |h x - h y| ≤ d_D D x y := by
  obtain ⟨w, hw⟩ := exists_shortest_path D x y
  exact (hh.le_walkLength w.val).trans_eq hw

theorem dist_le_d_D (D : LegalDelaunay S) (x y : S) : dist x y ≤ d_D D x y := by
  simpa [abs_of_nonneg dist_nonneg] using (Admissible.dist_right D y).le_d_D x y

theorem d_D_nonneg (D : LegalDelaunay S) (x y : S) : 0 ≤ d_D D x y :=
  dist_nonneg.trans (dist_le_d_D D x y)

@[simp] theorem d_D_self (D : LegalDelaunay S) (x : S) : d_D D x x = 0 :=
  le_antisymm (d_D_le_walkLength (D := D) (.nil : D.graph.Walk x x)) (d_D_nonneg D x x)

theorem d_D_eq_dist_of_adj (hxy : D.graph.Adj x y) : d_D D x y = dist x y := by
  refine le_antisymm ?_ (dist_le_d_D D x y)
  simpa [SimpleGraph.Adj.toWalk] using d_D_le_walkLength hxy.toWalk

theorem d_D_comm (D : LegalDelaunay S) (x y : S) : d_D D x y = d_D D y x := by
  have aux (a b : S) : d_D D a b ≤ d_D D b a := by
    obtain ⟨w, hw⟩ := exists_shortest_path D b a
    simpa [hw] using d_D_le_walkLength w.val.reverse
  exact le_antisymm (aux x y) (aux y x)

theorem d_D_triangle (D : LegalDelaunay S) (x y z : S) :
    d_D D x z ≤ d_D D x y + d_D D y z := by
  obtain ⟨w, hw⟩ := exists_shortest_path D x y
  obtain ⟨v, hv⟩ := exists_shortest_path D y z
  simpa [hw, hv] using d_D_le_walkLength (w.val.append v.val)

theorem admissible_d_D (D : LegalDelaunay S) (p : S) : Admissible D (d_D D p) := by
  intro x y e
  rw [← d_D_eq_dist_of_adj e, abs_sub_le_iff]
  have h := d_D_triangle D p y x
  rw [d_D_comm D y x] at h
  constructor <;> linarith [d_D_triangle D p x y]

end Distance


end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect

open Set AffineMap

variable {S : Finset Point} {X Q A B : S} {Y : Point}

namespace Consecutive

theorem symm (h : Consecutive X Q) : Consecutive Q X :=
  ⟨h.1.symm, fun Z hz => h.2 Z hz.symm⟩

theorem sbtw_of_mem_segment (h : Consecutive X Q) (hy : Sbtw ℝ (X : Point) Y (Q : Point))
    (hab : Y ∈ segment ℝ (A : Point) (B : Point)) :
    Sbtw ℝ (A : Point) Y (B : Point) := by
  have hne (Z : S) : Y ≠ Z := fun he => h.2 Z (he ▸ hy)
  exact ⟨mem_segment_iff_wbtw.mp hab, hne A, hne B⟩

private theorem endpoint_of_overlap (h : Consecutive X Q) (hab : Consecutive A B)
    (hy : Sbtw ℝ (X : Point) Y (Q : Point)) (hz : Sbtw ℝ (A : Point) Y (B : Point))
    (hx : (X : Point) ∈ line[ℝ, (A : Point), (B : Point)]) : X = A ∨ X = B := by
  by_contra! hne
  have hxa := Subtype.coe_ne_coe.mpr hne.1
  have hxb := Subtype.coe_ne_coe.mpr hne.2
  rcases (collinear_insert_of_mem_affineSpan_pair hx).wbtw_or_wbtw_or_wbtw with hw | hw | hw
  · exact h.2 A (hy.wbtw.trans_sbtw_left
      ⟨hw.trans_right_left hz.wbtw, hxa.symm, hz.left_ne⟩)
  · exact h.2 B (hy.wbtw.trans_sbtw_left
      ⟨hw.symm.trans_right_left hz.symm.wbtw, hxb.symm, hz.right_ne⟩)
  · exact hab.2 X ⟨hw.symm, hxa, hxb⟩

theorem eq_of_collinear_overlap (h : Consecutive X Q) (hab : Consecutive A B)
    (hy : Sbtw ℝ (X : Point) Y (Q : Point)) (hz : Sbtw ℝ (A : Point) Y (B : Point))
    (hx : (X : Point) ∈ line[ℝ, (A : Point), (B : Point)]) : s(X, Q) = s(A, B) := by
  have hq := AffineSubspace.right_mem_of_wbtw hy.wbtw hx hz.wbtw.mem_affineSpan hy.left_ne
  have hx' := h.endpoint_of_overlap hab hy hz hx
  have hq' := h.symm.endpoint_of_overlap hab hy.symm hz hq
  rw [Sym2.eq_iff]
  grind [h.1]

theorem opposite_of_intersection (h : Consecutive X Q) (hab : Consecutive A B)
    (hy : Sbtw ℝ (X : Point) Y (Q : Point)) (hz : Sbtw ℝ (A : Point) Y (B : Point))
    (hne : s(X, Q) ≠ s(A, B)) :
    line[ℝ, (A : Point), (B : Point)].SOppSide (X : Point) (Q : Point) :=
  hy.sOppSide_of_notMem_of_mem (fun hx => hne (h.eq_of_collinear_overlap hab hy hz hx))
    hz.wbtw.mem_affineSpan

end Consecutive

namespace TerminalRefinement

variable {D : LegalDelaunay S} {t u : ℝ} {C E : S}

def crossingFractions (D : LegalDelaunay S) (X Q : S) : Set ℝ :=
  {t | t ∈ Ioo (0 : ℝ) 1 ∧ ∃ A B : S, D.graph.Adj A B ∧
    lineMap (X : Point) (Q : Point) t ∈ segment ℝ (A : Point) (B : Point)}

structure Crossing (D : LegalDelaunay S) (X Q A B : S) (t : ℝ) : Prop where
  edge : D.graph.Adj A B
  onQuery : Sbtw ℝ (X : Point) (lineMap (X : Point) (Q : Point) t) (Q : Point)
  onEdge : Sbtw ℝ (A : Point) (lineMap (X : Point) (Q : Point) t) (B : Point)

namespace Crossing

theorem of_mem_segment (h : Consecutive X Q) (ht : t ∈ Ioo (0 : ℝ) 1) (e : D.graph.Adj A B)
    (hy : lineMap (X : Point) (Q : Point) t ∈ segment ℝ (A : Point) (B : Point)) :
    Crossing D X Q A B t := by
  have hq := sbtw_lineMap_iff.mpr ⟨Subtype.coe_ne_coe.mpr h.1, ht⟩
  exact ⟨e, hq, h.sbtw_of_mem_segment hq hy⟩

variable (c : Crossing D X Q A B t)
include c

theorem fraction : t ∈ Ioo (0 : ℝ) 1 := (sbtw_lineMap_iff.mp c.onQuery).2

theorem mem : t ∈ crossingFractions D X Q :=
  ⟨c.fraction, A, B, c.edge, c.onEdge.wbtw.mem_segment⟩

theorem swap : Crossing D X Q B A t := ⟨c.edge.symm, c.onQuery, c.onEdge.symm⟩

theorem transverse (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    line[ℝ, (A : Point), (B : Point)].SOppSide (X : Point) (Q : Point) ∧
    line[ℝ, (X : Point), (Q : Point)].SOppSide (A : Point) (B : Point) := by
  have hd : s(X, Q) ≠ s(A, B) := fun he => hne ((D.graph.adj_congr_of_sym2 he).mpr c.edge)
  exact ⟨h.opposite_of_intersection (D.clear c.edge) c.onQuery c.onEdge hd,
    (D.clear c.edge).opposite_of_intersection h c.onEdge c.onQuery hd.symm⟩

theorem fraction_eq_of_mem_line (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hu : lineMap (X : Point) (Q : Point) u ∈ line[ℝ, (A : Point), (B : Point)]) :
    t = u := by
  by_contra htu
  have hdiff := (lineMap_injective ℝ (Subtype.coe_ne_coe.mpr h.1)).ne htu
  have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne c.onQuery.wbtw.mem_affineSpan
    (lineMap_mem_affineSpan_pair u _ _) hdiff
  have h₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne c.onEdge.wbtw.mem_affineSpan hu hdiff
  apply (c.transverse h hne).1.left_notMem
  rw [← h₂, h₁]
  exact left_mem_affineSpan_pair _ _ _

theorem fraction_eq (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (d : Crossing D X Q C E u) (he : s(A, B) = s(C, E)) : t = u := by
  apply c.fraction_eq_of_mem_line h hne
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact d.onEdge.wbtw.mem_affineSpan
  · exact d.swap.onEdge.wbtw.mem_affineSpan

end Crossing

theorem mem_crossingFractions_iff (h : Consecutive X Q) :
    t ∈ crossingFractions D X Q ↔ ∃ A B : S, Crossing D X Q A B t := by
  constructor
  · rintro ⟨ht, A, B, e, hy⟩
    exact ⟨A, B, Crossing.of_mem_segment h ht e hy⟩
  · rintro ⟨A, B, c⟩
    exact c.mem

theorem crossingFractions_nonempty (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    (crossingFractions D X Q).Nonempty := by
  by_contra hempty
  apply hne
  refine D.maximal h ?_
  intro A B e Y hq hy
  obtain ⟨t, ht, rfl⟩ := hq.mem_image_Ioo
  exact (hempty ⟨t, ht, A, B, e, hy.wbtw.mem_segment⟩).elim

theorem crossingFractions_finite (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    (crossingFractions D X Q).Finite := by
  have he : crossingFractions D X Q = ⋃ A : S, ⋃ B : S, {t | Crossing D X Q A B t} := by
    ext t
    simp only [mem_crossingFractions_iff h, mem_iUnion, mem_ofPred_eq]
  rw [he]
  refine finite_iUnion fun A => finite_iUnion fun B => Set.Subsingleton.finite ?_
  intro t c u d
  exact Crossing.fraction_eq c h hne d rfl

structure OrderedCuts (D : LegalDelaunay S) (X Q : S) (n : ℕ) where
  pos : 0 < n
  fraction : Fin (n + 1) ↪o ℝ
  range_eq : range fraction = insert 1 (crossingFractions D X Q)

theorem exists_orderedCuts (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ n, Nonempty (OrderedCuts D X Q n) := by
  have hf := crossingFractions_finite h hne
  have hp := Finset.card_pos.mpr (hf.toFinset_nonempty.mpr (crossingFractions_nonempty h hne))
  have h1 : 1 ∉ hf.toFinset := fun hm => (lt_irrefl _) (hf.mem_toFinset.mp hm).1.2
  refine ⟨_, ⟨⟨hp, (insert 1 hf.toFinset).orderEmbOfFin (Finset.card_insert_of_notMem h1), ?_⟩⟩⟩
  rw [Finset.range_orderEmbOfFin, Finset.coe_insert, hf.coe_toFinset]

theorem disjoint_crossingFractions_iff (D : LegalDelaunay S) (X Q : S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Disjoint (Ioo a b) (crossingFractions D X Q) ↔
      ∀ ⦃A B : S⦄, D.graph.Adj A B →
        Disjoint (openSegment ℝ (lineMap (X : Point) (Q : Point) a)
          (lineMap (X : Point) (Q : Point) b)) (segment ℝ (A : Point) (B : Point)) := by
  have him := image_openSegment ℝ (lineMap (X : Point) (Q : Point)) a b
  rw [openSegment_eq_Ioo hab] at him
  constructor
  · intro hd A B e
    rw [← him, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hy
    exact disjoint_left.mp hd ht ⟨Ioo_subset_Ioo ha hb ht, A, B, e, hy⟩
  · intro hd
    rw [disjoint_left]
    rintro t ht ⟨_, A, B, e, hy⟩
    exact disjoint_left.mp (hd e) (him ▸ mem_image_of_mem _ ht) hy

namespace OrderedCuts

variable {n : ℕ} (s : OrderedCuts D X Q n)

def point (j : Fin (n + 1)) : Point := lineMap (X : Point) (Q : Point) (s.fraction j)

theorem point_injective (h : Consecutive X Q) : Function.Injective s.point :=
  (lineMap_injective ℝ (Subtype.coe_ne_coe.mpr h.1)).comp s.fraction.injective

theorem le_one (j : Fin (n + 1)) : s.fraction j ≤ 1 := by
  have hm := s.range_eq ▸ (mem_range_self (f := s.fraction) j)
  exact (mem_insert_iff.mp hm).elim Eq.le fun ht => ht.1.2.le

theorem last : s.fraction (Fin.last n) = 1 := by
  obtain ⟨j, hj⟩ : 1 ∈ range s.fraction := s.range_eq.symm ▸ mem_insert _ _
  exact le_antisymm (s.le_one _) (hj.symm.trans_le (s.fraction.monotone (Fin.le_last j)))

theorem point_last : s.point (Fin.last n) = Q := by
  rw [point, s.last, lineMap_apply_one]

theorem mem (i : Fin n) : s.fraction i.castSucc ∈ crossingFractions D X Q := by
  have hm := s.range_eq ▸ (mem_range_self (f := s.fraction) i.castSucc)
  exact (mem_insert_iff.mp hm).resolve_left
    ((s.fraction.strictMono i.castSucc_lt_last).trans_eq s.last).ne

theorem first : IsLeast (crossingFractions D X Q) (s.fraction 0) := by
  refine ⟨s.mem ⟨0, s.pos⟩, ?_⟩
  intro t ht
  obtain ⟨j, rfl⟩ : t ∈ range s.fraction := s.range_eq.symm ▸ mem_insert_of_mem 1 ht
  exact s.fraction.monotone (Fin.zero_le j)

theorem between (i : Fin n) : Wbtw ℝ (s.point i.castSucc) (s.point i.succ) (Q : Point) := by
  have hw := Wbtw.of_le_of_le (s.fraction.monotone i.castSucc_le_succ) (s.le_one i.succ)
  simpa only [point, lineMap_apply_one] using hw.map (lineMap (X : Point) (Q : Point))

theorem gap (i : Fin n) :
    Disjoint (Ioo (s.fraction i.castSucc) (s.fraction i.succ)) (crossingFractions D X Q) := by
  refine disjoint_left.mpr ?_
  intro t ht hm
  obtain ⟨j, rfl⟩ : t ∈ range s.fraction := s.range_eq.symm ▸ mem_insert_of_mem 1 hm
  exact (s.fraction.lt_iff_lt.mp ht.2).not_ge
    (Fin.castSucc_lt_iff_succ_le.mp (s.fraction.lt_iff_lt.mp ht.1))

theorem clear (i : Fin n) (e : D.graph.Adj A B) :
    Disjoint (openSegment ℝ (s.point i.castSucc) (s.point i.succ))
      (segment ℝ (A : Point) (B : Point)) :=
  (disjoint_crossingFractions_iff D X Q (s.mem i).1.1.le
    (s.fraction.strictMono Fin.castSucc_lt_succ) (s.le_one i.succ)).mp (s.gap i) e

theorem first_clear (e : D.graph.Adj A B) :
    Disjoint (openSegment ℝ (X : Point) (s.point 0)) (segment ℝ (A : Point) (B : Point)) := by
  have ht : s.fraction 0 ∈ Ioo (0 : ℝ) 1 := s.first.1.1
  have hd : Disjoint (Ioo 0 (s.fraction 0)) (crossingFractions D X Q) :=
    disjoint_left.mpr fun _ hu hm => hu.2.not_ge (s.first.2 hm)
  simpa only [point, lineMap_apply_zero] using
    (disjoint_crossingFractions_iff D X Q le_rfl ht.1 ht.2.le).mp hd e

end OrderedCuts

theorem exists_first_crossing (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (t : ℝ) (A B : S), Crossing D X Q A B t ∧ IsLeast (crossingFractions D X Q) t ∧
      ∀ ⦃C E : S⦄, D.graph.Adj C E →
        Disjoint (openSegment ℝ (X : Point) (lineMap (X : Point) (Q : Point) t))
          (segment ℝ (C : Point) (E : Point)) := by
  obtain ⟨n, ⟨s⟩⟩ := exists_orderedCuts h hne
  obtain ⟨A, B, c⟩ := (mem_crossingFractions_iff h).mp s.first.1
  exact ⟨_, A, B, c, s.first, fun _ _ e => s.first_clear e⟩

end TerminalRefinement

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect

open EuclideanGeometry Set
open scoped RealInnerProductSpace EuclideanSpace

namespace TerminalRefinement

section Plane

variable {A B Q Y n : Point}

theorem inner_sub_eq_zero_iff_mem_line (hab : A ≠ B) (hn : n ≠ 0) (hb : ⟪n, B - A⟫ = 0) :
    ⟪n, Y - A⟫ = 0 ↔ Y ∈ line[ℝ, A, B] := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ A B) Y,
    direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub]
  refine ⟨fun hy => Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn
    (sub_ne_zero.mpr hab.symm) hy hb, fun hy => ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
  rw [← hr, real_inner_smul_right, hb, mul_zero]

theorem exists_normal_toward (hab : A ≠ B) (hq : Q ∉ line[ℝ, A, B]) :
    ∃ n : Point, ⟪n, B - A⟫ = 0 ∧ 0 < ⟪n, Q - A⟫ := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let v := o.rightAngleRotation (B - A)
  have hv : v ≠ 0 := (map_ne_zero_iff _ o.rightAngleRotation.injective).mpr
    (sub_ne_zero.mpr hab.symm)
  have hb : ⟪v, B - A⟫ = 0 := o.inner_rightAngleRotation_self _
  refine ⟨⟪v, Q - A⟫ • v, ?_, ?_⟩
  · rw [real_inner_smul_left, hb, mul_zero]
  · rw [real_inner_smul_left, mul_self_pos]
    exact (inner_sub_eq_zero_iff_mem_line hab hv hb).not.mpr hq

theorem sSameSide_iff_inner_pos (hab : A ≠ B) (hb : ⟪n, B - A⟫ = 0)
    (hq : 0 < ⟪n, Q - A⟫) :
    line[ℝ, A, B].SSameSide Y Q ↔ 0 < ⟪n, Y - A⟫ := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hq
  have hzero (P : Point) := inner_sub_eq_zero_iff_mem_line (Y := P) hab hn hb
  have ho := (hzero Q).not.mp hq.ne'
  have ha := left_mem_affineSpan_pair ℝ A B
  constructor
  · intro h
    have hm : Y ∈ {P | line[ℝ, A, B].SSameSide Q P} := h.symm
    rw [AffineSubspace.setOfPred_sSameSide_eq_image2 ho ha] at hm
    obtain ⟨r, hr, P, hp, rfl⟩ := hm
    dsimp only
    rw [vadd_eq_add, vsub_eq_sub, add_sub_assoc, inner_add_right, (hzero P).mpr hp,
      add_zero, real_inner_smul_right]
    exact mul_pos hr hq
  · intro hy
    let r := ⟪n, Y - A⟫ / ⟪n, Q - A⟫
    have hp : Y - r • (Q - A) ∈ line[ℝ, A, B] := by
      rw [← hzero, sub_right_comm, inner_sub_right, real_inner_smul_right,
        show r * ⟪n, Q - A⟫ = ⟪n, Y - A⟫ from div_mul_cancel₀ _ hq.ne', sub_self]
    have hs := AffineSubspace.sSameSide_smul_vsub_vadd_left ho ha hp (div_pos hy hq)
    rwa [vadd_eq_add, vsub_eq_sub, add_comm, sub_add_cancel] at hs

theorem power_eq_sub_inner {c d : Sphere Point} (ha : A ∈ c) (ha' : A ∈ d) (Y : Point) :
    d.power Y = c.power Y - 2 * ⟪d.center - c.center, Y - A⟫ := by
  rw [Sphere.power, Sphere.power, ← mem_sphere.mp ha, ← mem_sphere.mp ha']
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm]
  ring

end Plane

private theorem first_contact {ι : Type*} [Finite ι] (p h : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∃ i, 0 < h i) :
    ∃ (z : ι) (t : ℝ), 0 < h z ∧ p z = t * h z ∧ ∀ i, t * h i ≤ p i := by
  let T := {i : ι // 0 < h i}
  obtain ⟨q, hq⟩ := hq
  have : Nonempty T := ⟨⟨q, hq⟩⟩
  obtain ⟨z, hmin⟩ := Finite.exists_min (fun i : T => p i.val / h i.val)
  have ht := div_nonneg (hp z.val) z.property.le
  refine ⟨z.val, _, z.property, (div_mul_cancel₀ _ z.property.ne').symm, fun i => ?_⟩
  rcases lt_or_ge 0 (h i) with hi | hi
  · exact (le_div_iff₀ hi).mp (hmin ⟨i, hi⟩)
  · exact (mul_nonpos_of_nonneg_of_nonpos ht hi).trans (hp i)

variable {S : Finset Point} {A B X Q : S} {c d : Sphere Point}

structure IncidentCircle (A B Q : S) (c : Sphere Point) : Prop where
  ne : A ≠ B
  left_mem : (A : Point) ∈ c
  right_mem : (B : Point) ∈ c
  empty : EmptyCircle S c
  contact : ∃ Z : S, (Z : Point) ∈ c ∧
    line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point)

theorem exists_incidentCircle (hab : A ≠ B) (ha : (A : Point) ∈ c) (hb : (B : Point) ∈ c)
    (hc : EmptyCircle S c) (hq : (Q : Point) ∉ line[ℝ, (A : Point), (B : Point)]) :
    ∃ d, IncidentCircle A B Q d := by
  have hab' := Subtype.coe_ne_coe.mpr hab
  obtain ⟨n, hn, hnq⟩ := exists_normal_toward hab' hq
  let H (Y : S) := 2 * ⟪n, (Y : Point) - A⟫
  have hp (Y : S) : 0 ≤ c.power Y :=
    (Sphere.power_nonneg_iff_radius_le_dist_center (Sphere.radius_nonneg_of_mem ha)).mpr (hc Y)
  obtain ⟨Z, t, hz, heq, hle⟩ := first_contact (fun Y : S => c.power Y) H hp
    ⟨Q, mul_pos two_pos hnq⟩
  let d : Sphere Point := ⟨c.center + t • n, dist (A : Point) (c.center + t • n)⟩
  have hda : (A : Point) ∈ d := rfl
  have hr := Sphere.radius_nonneg_of_mem hda
  have hpow (Y : S) : d.power Y = c.power Y - t * H Y := by
    rw [power_eq_sub_inner ha hda, show d.center - c.center = t • n from add_sub_cancel_left _ _,
      real_inner_smul_left, mul_left_comm]
  refine ⟨d, hab, hda, ?_, ?_, Z, ?_, ?_⟩
  · rw [← Sphere.power_eq_zero_iff_mem_sphere hr, hpow,
      (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)).mpr hb]
    simp only [H, hn, mul_zero, sub_zero]
  · intro Y
    rw [← Sphere.power_nonneg_iff_radius_le_dist_center hr, hpow]
    exact sub_nonneg.mpr (hle Y)
  · rw [← Sphere.power_eq_zero_iff_mem_sphere hr, hpow, sub_eq_zero]
    exact heq
  · exact (sSameSide_iff_inner_pos hab' hn hnq).mpr (pos_of_mul_pos_right hz two_pos.le)

namespace IncidentCircle

theorem radius_pos (hc : IncidentCircle A B Q c) : 0 < c.radius := by
  have h := dist_triangle_right (A : Point) (B : Point) c.center
  rw [mem_sphere.mp hc.left_mem, mem_sphere.mp hc.right_mem] at h
  have hd := dist_pos.mpr (Subtype.coe_ne_coe.mpr hc.ne)
  linarith only [h, hd]

theorem swap (hc : IncidentCircle A B Q c) : IncidentCircle B A Q c := by
  refine ⟨hc.ne.symm, hc.right_mem, hc.left_mem, hc.empty, ?_⟩
  simpa only [pair_comm (B : Point) (A : Point)] using hc.contact

theorem unique (hc : IncidentCircle A B Q c) (hd : IncidentCircle A B Q d) : c = d := by
  by_contra hne
  have hab := Subtype.coe_ne_coe.mpr hc.ne
  have hn := sub_ne_zero.mpr
    ((Sphere.center_ne_iff_ne_of_mem hd.left_mem hc.left_mem).mpr (Ne.symm hne))
  have hr := hc.radius_pos.le
  have hr' := hd.radius_pos.le
  have hdiff (P : S) : 2 * ⟪d.center - c.center, (P : Point) - A⟫ = c.power P - d.power P := by
    rw [power_eq_sub_inner hc.left_mem hd.left_mem, sub_sub_cancel]
  have hb : ⟪d.center - c.center, (B : Point) - A⟫ = 0 := by
    rw [← mul_eq_zero_iff_left (two_ne_zero : (2 : ℝ) ≠ 0), hdiff,
      (Sphere.power_eq_zero_iff_mem_sphere hr).mpr hc.right_mem,
      (Sphere.power_eq_zero_iff_mem_sphere hr').mpr hd.right_mem, sub_self]
  obtain ⟨Z, hz, hZ⟩ := hd.contact
  have hpos : 0 < ⟪d.center - c.center, (Z : Point) - A⟫ := by
    refine lt_of_le_of_ne ?_ (Ne.symm ((inner_sub_eq_zero_iff_mem_line hab hn hb).not.mpr
      hZ.left_notMem))
    rw [← mul_nonneg_iff_of_pos_left (two_pos : (0 : ℝ) < 2), hdiff,
      (Sphere.power_eq_zero_iff_mem_sphere hr').mpr hz, sub_zero]
    exact (Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr (hc.empty Z)
  obtain ⟨Y, hy, hY⟩ := hc.contact
  have hYpos := (sSameSide_iff_inner_pos hab hb hpos).mp (hY.trans hZ.symm)
  have hle := (Sphere.power_nonneg_iff_radius_le_dist_center hr').mpr (hd.empty Y)
  rw [power_eq_sub_inner hc.left_mem hd.left_mem,
    (Sphere.power_eq_zero_iff_mem_sphere hr).mpr hy, sub_nonneg] at hle
  exact (mul_pos two_pos hYpos).not_ge hle

end IncidentCircle

end TerminalRefinement

open TerminalRefinement

variable {S : Finset Point} {A B X Q : S}

theorem LegalDelaunay.existsUnique_incidentCircle (D : LegalDelaunay S) (e : D.graph.Adj A B)
    (hq : (Q : Point) ∉ line[ℝ, (A : Point), (B : Point)]) :
    ∃! c, IncidentCircle A B Q c := by
  obtain ⟨c, ha, hb, hc⟩ := D.empty_circle e
  obtain ⟨d, hd⟩ := exists_incidentCircle e.ne ha hb hc hq
  exact ⟨d, hd, fun _ h => h.unique hd⟩

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect

open EuclideanGeometry Set

variable {S : Finset Point} {c d : Sphere Point}

namespace TerminalRefinement

def cellHull (S : Finset Point) (c : Sphere Point) : Set Point :=
  convexHull ℝ ((S : Set Point) ∩ (c : Set Point))

theorem cellHull_subset_closedBall (S : Finset Point) (c : Sphere Point) :
    cellHull S c ⊆ Metric.closedBall c.center c.radius :=
  convexHull_min (fun _ hp => Metric.mem_closedBall.mpr (mem_sphere.mp hp.2).le)
    (convex_closedBall _ _)

theorem mem_chord_line_iff {X Q Z : Point} (hx : X ∈ c) (hq : Q ∈ c) (hz : Z ∈ c)
    (hne : X ≠ Q) : Z ∈ line[ℝ, X, Q] ↔ Z = X ∨ Z = Q := by
  constructor
  · intro h
    by_contra! hne'
    exact affineIndependent_iff_not_collinear_set.mp
      (c.cospherical.affineIndependent_of_mem_of_ne hz hx hq hne'.1 hne'.2 hne)
      (collinear_insert_of_mem_affineSpan_pair h)
  · rintro (rfl | rfl)
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _

theorem chord_intersection_of_sOppSide {X Q A B : Point} (hx : X ∈ c) (hq : Q ∈ c)
    (ha : A ∈ c) (hb : B ∈ c) (hne : X ≠ Q) (hop : line[ℝ, X, Q].SOppSide A B) :
    ∃ Y : Point, Sbtw ℝ X Y Q ∧ Sbtw ℝ A Y B := by
  obtain ⟨Y, hy, hab⟩ := hop.exists_sbtw
  have hlt := c.dist_center_lt_radius_of_sbtw ha hb hab
  rw [_root_.dist_comm] at hlt
  refine ⟨Y, sbtw_of_collinear_of_dist_center_lt_radius ?_ hx hlt hq hne, hab⟩
  rw [insert_comm]
  exact collinear_insert_of_mem_affineSpan_pair hy

end TerminalRefinement

open TerminalRefinement

variable {X Q A B : S} {Y : Point}

namespace EmptyCircle

theorem mem_cellHull_iff (hc : EmptyCircle S c) (Z : S) :
    (Z : Point) ∈ cellHull S c ↔ (Z : Point) ∈ c := by
  refine ⟨fun hz => mem_sphere.mpr (le_antisymm ?_ (hc Z)),
    fun hz => subset_convexHull ℝ _ ⟨Z.property, hz⟩⟩
  exact Metric.mem_closedBall.mp (cellHull_subset_closedBall S c hz)

end EmptyCircle

theorem LegalDelaunay.mem_of_edge_inter_chord (D : LegalDelaunay S) (hc : EmptyCircle S c)
    (hx : (X : Point) ∈ c) (hq : (Q : Point) ∈ c) (e : D.graph.Adj A B)
    (hxy : Sbtw ℝ (X : Point) Y (Q : Point)) (hab : Sbtw ℝ (A : Point) Y (B : Point)) :
    (A : Point) ∈ c ∧ (B : Point) ∈ c := by
  obtain ⟨d, ha, hb, hd⟩ := D.empty_circle e
  exact hc.mem_of_chord_intersection hd hx hq ha hb hxy hab

namespace TerminalRefinement.Crossing

variable {D : LegalDelaunay S} {t : ℝ}

theorem mem_of_chord (cut : Crossing D X Q A B t) (hc : EmptyCircle S c)
    (hx : (X : Point) ∈ c) (hq : (Q : Point) ∈ c) :
    (A : Point) ∈ c ∧ (B : Point) ∈ c :=
  D.mem_of_edge_inter_chord hc hx hq cut.edge cut.onQuery cut.onEdge

end TerminalRefinement.Crossing

namespace LegalDelaunay

variable (D : LegalDelaunay S)

theorem exists_crossing_of_missing_chord (hc : EmptyCircle S c) (hx : (X : Point) ∈ c)
    (hq : (Q : Point) ∈ c) (hXQ : X ≠ Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (t : ℝ) (A B : S), Crossing D X Q A B t ∧ (A : Point) ∈ c ∧ (B : Point) ∈ c ∧
      IsLeast (crossingFractions D X Q) t := by
  obtain ⟨t, A, B, cut, hmin, _⟩ := exists_first_crossing (hc.consecutive hXQ hx hq) hne
  obtain ⟨ha, hb⟩ := cut.mem_of_chord hc hx hq
  exact ⟨t, A, B, cut, ha, hb, hmin⟩

theorem not_adj_chord_iff (hc : EmptyCircle S c) (hx : (X : Point) ∈ c)
    (hq : (Q : Point) ∈ c) (hXQ : X ≠ Q) :
    ¬ D.graph.Adj X Q ↔ ∃ A B : S, D.graph.Adj A B ∧ (A : Point) ∈ c ∧ (B : Point) ∈ c ∧
      line[ℝ, (X : Point), (Q : Point)].SOppSide (A : Point) (B : Point) := by
  constructor
  · intro hne
    obtain ⟨_, A, B, cut, ha, hb, _⟩ := D.exists_crossing_of_missing_chord hc hx hq hXQ hne
    exact ⟨A, B, cut.edge, ha, hb, (cut.transverse (hc.consecutive hXQ hx hq) hne).2⟩
  · rintro ⟨A, B, e, ha, hb, hop⟩ edge
    obtain ⟨_, hy, hz⟩ := chord_intersection_of_sOppSide hx hq ha hb
      (Subtype.coe_ne_coe.mpr hXQ) hop
    apply hop.left_notMem
    rcases Sym2.eq_iff.mp (D.noncrossing edge e hy hz) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _

theorem adj_of_cell_side (hc : EmptyCircle S c) (hx : (X : Point) ∈ c)
    (hq : (Q : Point) ∈ c) (hXQ : X ≠ Q) {P : Point}
    (hs : ∀ Z : S, (Z : Point) ∈ c → Z ≠ X → Z ≠ Q →
      line[ℝ, (X : Point), (Q : Point)].SSameSide (Z : Point) P) :
    D.graph.Adj X Q := by
  by_contra hne
  obtain ⟨A, B, _, ha, hb, hop⟩ := (D.not_adj_chord_iff hc hx hq hXQ).mp hne
  have h (Z : S) (hz : (Z : Point) ∈ c)
      (ho : (Z : Point) ∉ line[ℝ, (X : Point), (Q : Point)]) :
      line[ℝ, (X : Point), (Q : Point)].SSameSide (Z : Point) P := by
    rw [mem_chord_line_iff hx hq hz (Subtype.coe_ne_coe.mpr hXQ), not_or] at ho
    exact hs Z hz (Subtype.coe_ne_coe.mp ho.1) (Subtype.coe_ne_coe.mp ho.2)
  exact hop.not_sSameSide ((h A ha hop.left_notMem).trans (h B hb hop.right_notMem).symm)

end LegalDelaunay

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect

open EuclideanGeometry Set
open scoped RealInnerProductSpace

namespace TerminalRefinement

section Plane

variable {A B Q Y Z W n : Point}

theorem sOppSide_iff_inner_neg (hab : A ≠ B) (hb : ⟪n, B - A⟫ = 0)
    (hq : 0 < ⟪n, Q - A⟫) :
    line[ℝ, A, B].SOppSide Y Q ↔ ⟪n, Y - A⟫ < 0 := by
  have ho := ((sSameSide_iff_inner_pos hab hb hq).mpr hq).left_notMem
  have ha := left_mem_affineSpan_pair ℝ A B
  let R := (-1 : ℝ) • (Q - A) + A
  have hr : line[ℝ, A, B].SOppSide R Q :=
    AffineSubspace.sOppSide_smul_vsub_vadd_left ho ha ha neg_one_lt_zero
  have hnr : 0 < ⟪-n, R - A⟫ := by
    simpa only [R, add_sub_cancel_right, inner_neg_left, real_inner_smul_right, neg_one_mul,
      neg_neg] using hq
  have h : line[ℝ, A, B].SOppSide Y Q ↔ line[ℝ, A, B].SSameSide Y R :=
    ⟨fun h => h.trans hr.symm, fun h => h.trans_sOppSide hr⟩
  rw [h, sSameSide_iff_inner_pos hab (by rw [inner_neg_left, hb, neg_zero]) hnr,
    inner_neg_left, neg_pos]

theorem sSameSide_or_sOppSide (hab : A ≠ B) (hy : Y ∉ line[ℝ, A, B])
    (hq : Q ∉ line[ℝ, A, B]) :
    line[ℝ, A, B].SSameSide Y Q ∨ line[ℝ, A, B].SOppSide Y Q := by
  obtain ⟨n, hb, hnq⟩ := exists_normal_toward hab hq
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hnq
  rw [sSameSide_iff_inner_pos hab hb hnq, sOppSide_iff_inner_neg hab hb hnq]
  exact lt_or_gt_of_ne (Ne.symm ((inner_sub_eq_zero_iff_mem_line hab hn hb).not.mpr hy))

theorem sSameSide_of_crossing (hz : Z ∉ line[ℝ, A, B]) (haw : Sbtw ℝ A Y W)
    (hbz : Sbtw ℝ B Y Z) : line[ℝ, A, B].SSameSide W Z := by
  have ha := left_mem_affineSpan_pair ℝ A B
  have hb := right_mem_affineSpan_pair ℝ A B
  have hy : Y ∉ line[ℝ, A, B] :=
    fun h => hz (AffineSubspace.right_mem_of_wbtw hbz.wbtw hb h hbz.left_ne)
  exact ⟨(haw.wbtw.wSameSide₃₂ ha).trans (hbz.wbtw.wSameSide₂₃ hb) hy,
    fun hw => hy (AffineSubspace.mem_of_wbtw haw.wbtw ha hw), hz⟩

end Plane

variable {S : Finset Point} {A B Q : S} {c : Sphere Point}

theorem IncidentCircle.exists_contact_order (hc : IncidentCircle A B Q c) :
    ∃ f : S → ℝ,
      (∀ Z : S, (Z : Point) ∈ c →
        (0 < f Z ↔ line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point))) ∧
      ∀ Z : S, (Z : Point) ∈ c → 0 < f Z →
        ∀ W : S, (W : Point) ∈ c → W ≠ A → W ≠ Z →
          f W ≠ f Z ∧
          (f W < f Z ↔ line[ℝ, (A : Point), (Z : Point)].SSameSide (W : Point) (B : Point)) := by
  have hab := Subtype.coe_ne_coe.mpr hc.ne
  obtain ⟨_, _, hs⟩ := hc.contact
  obtain ⟨n, hb, hq⟩ := exists_normal_toward hab hs.right_notMem
  let H (Y : S) := ⟪c.center - A, (Y : Point) - A⟫
  have hH (Y : S) (hy : (Y : Point) ∈ c) (hne : Y ≠ A) : 0 < H Y := by
    unfold H
    rw [real_inner_comm]
    exact inner_vsub_center_vsub_pos hc.left_mem hy (Subtype.coe_ne_coe.mpr hne.symm)
  let f (Y : S) := ⟪n, (Y : Point) - A⟫ / H Y
  have hpos (Z : S) (hz : (Z : Point) ∈ c) :
      0 < f Z ↔ line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point) := by
    rw [sSameSide_iff_inner_pos hab hb hq]
    by_cases hza : Z = A
    · subst Z
      simp [f]
    exact div_pos_iff_of_pos_right (hH Z hz hza)
  refine ⟨f, hpos, ?_⟩
  intro Z hz hp W hw hwa hwz
  have haz : A ≠ Z := by
    rintro rfl
    exact ((hpos _ hz).mp hp).left_notMem (left_mem_affineSpan_pair _ _ _)
  let m := f Z • (c.center - A) - n
  have hm (Y : S) : ⟪m, (Y : Point) - A⟫ = f Z * H Y - ⟪n, (Y : Point) - A⟫ := by
    simp only [m, H, inner_sub_left, real_inner_smul_left]
  have hmz : ⟪m, (Z : Point) - A⟫ = 0 := by
    rw [hm, sub_eq_zero]
    exact div_mul_cancel₀ _ (hH Z hz haz.symm).ne'
  have hmb : 0 < ⟪m, (B : Point) - A⟫ := by
    rw [hm, hb, sub_zero]
    exact mul_pos hp (hH B hc.right_mem hc.ne.symm)
  have hmne : m ≠ 0 := fun he => by simp [he] at hmb
  have haz' := Subtype.coe_ne_coe.mpr haz
  have hw' := hH W hw hwa
  constructor
  · intro he
    have hline : (W : Point) ∈ line[ℝ, (A : Point), (Z : Point)] := by
      rw [← inner_sub_eq_zero_iff_mem_line haz' hmne hmz, hm, sub_eq_zero]
      exact (div_eq_iff_mul_eq hw'.ne').mp he
    rw [mem_chord_line_iff hc.left_mem hz hw haz'] at hline
    exact hline.elim (Subtype.coe_ne_coe.mpr hwa) (Subtype.coe_ne_coe.mpr hwz)
  · rw [sSameSide_iff_inner_pos haz' hmz hmb, hm, sub_pos]
    exact div_lt_iff₀ hw'

theorem IncidentCircle.exists_cell_side (hc : IncidentCircle A B Q c) :
    ∃ C : S, (C : Point) ∈ c ∧
      line[ℝ, (A : Point), (B : Point)].SSameSide (C : Point) (Q : Point) ∧
      ∀ W : S, (W : Point) ∈ c → W ≠ A → W ≠ C →
        line[ℝ, (A : Point), (C : Point)].SSameSide (W : Point) (B : Point) := by
  obtain ⟨f, hpos, hord⟩ := hc.exists_contact_order
  obtain ⟨Z, hz, hs⟩ := hc.contact
  let V := {Y : S // (Y : Point) ∈ c}
  have : Nonempty V := ⟨⟨Z, hz⟩⟩
  obtain ⟨⟨C, hC⟩, hmax⟩ := Finite.exists_max (fun Y : V => f Y.val)
  have hp : 0 < f C := ((hpos Z hz).mpr hs).trans_le (hmax ⟨Z, hz⟩)
  refine ⟨C, hC, (hpos C hC).mp hp, fun W hw hwa hwc => ?_⟩
  obtain ⟨hne, hlt⟩ := hord C hC hp W hw hwa hwc
  exact hlt.mp ((hmax ⟨W, hw⟩).lt_of_ne hne)

end TerminalRefinement

open TerminalRefinement

variable {S : Finset Point} {A B Q Z U V : S} {c : Sphere Point} {D : LegalDelaunay S}

theorem LegalDelaunay.sSameSide_of_cell_edges (D : LegalDelaunay S)
    (e : D.graph.Adj U V) (e' : D.graph.Adj A B) (hc : EmptyCircle S c)
    (hu : (U : Point) ∈ c) (hv : (V : Point) ∈ c)
    (ha : (A : Point) ∈ c) (hb : (B : Point) ∈ c)
    (ha' : (A : Point) ∉ line[ℝ, (U : Point), (V : Point)])
    (hb' : (B : Point) ∉ line[ℝ, (U : Point), (V : Point)]) :
    line[ℝ, (U : Point), (V : Point)].SSameSide (A : Point) (B : Point) := by
  refine (sSameSide_or_sOppSide (Subtype.coe_ne_coe.mpr e.ne) ha' hb').resolve_right fun hop => ?_
  exact (D.not_adj_chord_iff hc hu hv e.ne).mpr ⟨A, B, e', ha, hb, hop⟩ e

namespace TerminalRefinement.IncidentCircle

theorem exists_separating_neighbor (hc : IncidentCircle A B Q c) (e : D.graph.Adj A B)
    (hz : (Z : Point) ∈ c)
    (hs : line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point))
    (ez : D.graph.Adj A Z) (hne : ¬ D.graph.Adj B Z) :
    ∃ W : S, (W : Point) ∈ c ∧
      line[ℝ, (A : Point), (B : Point)].SSameSide (W : Point) (Q : Point) ∧
      D.graph.Adj A W ∧ line[ℝ, (A : Point), (W : Point)].SOppSide (B : Point) (Z : Point) := by
  have hbz : B ≠ Z := by
    rintro rfl
    exact hs.left_notMem (right_mem_affineSpan_pair _ _ _)
  obtain ⟨_, U, V, cut, hu, hv, _⟩ :=
    D.exists_crossing_of_missing_chord hc.empty hc.right_mem hz hbz hne
  have h := hc.empty.consecutive hbz hc.right_mem hz
  have hop := (cut.transverse h hne).1
  have ha : (A : Point) ∈ line[ℝ, (U : Point), (V : Point)] := by
    by_contra ho
    have hb := D.sSameSide_of_cell_edges cut.edge e hc.empty hu hv hc.left_mem hc.right_mem
      ho hop.left_notMem
    have hz' := D.sSameSide_of_cell_edges cut.edge ez hc.empty hu hv hc.left_mem hz
      ho hop.right_notMem
    exact hop.not_sSameSide (hb.symm.trans hz')
  rcases (mem_chord_line_iff hu hv hc.left_mem (Subtype.coe_ne_coe.mpr cut.edge.ne)).mp ha with
    hA | hA
  · obtain rfl : A = U := Subtype.ext hA
    exact ⟨V, hv, (sSameSide_of_crossing hs.left_notMem cut.onEdge cut.onQuery).trans hs,
      cut.edge, hop⟩
  · obtain rfl : A = V := Subtype.ext hA
    exact ⟨U, hu, (sSameSide_of_crossing hs.left_notMem cut.swap.onEdge cut.onQuery).trans hs,
      cut.swap.edge, (cut.swap.transverse h hne).1⟩

theorem existsUnique_triangle (hc : IncidentCircle A B Q c) (e : D.graph.Adj A B) :
    ∃! Z : S, (Z : Point) ∈ c ∧
      line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point) ∧
      D.graph.Adj A Z ∧ D.graph.Adj B Z := by
  obtain ⟨C, hC, hsC, hside⟩ := hc.exists_cell_side
  have hac : A ≠ C := by
    rintro rfl
    exact hsC.left_notMem (left_mem_affineSpan_pair _ _ _)
  have ec := D.adj_of_cell_side hc.empty hc.left_mem hC hac hside
  obtain ⟨f, hpos, hord⟩ := hc.exists_contact_order
  let T := {Y : S // (Y : Point) ∈ c ∧ 0 < f Y ∧ D.graph.Adj A Y}
  have : Nonempty T := ⟨⟨C, hC, (hpos C hC).mpr hsC, ec⟩⟩
  obtain ⟨⟨Z, hz, hp, ez⟩, hmin⟩ := Finite.exists_min (fun Y : T => f Y.val)
  have hs := (hpos Z hz).mp hp
  have hbz : B ≠ Z := by
    rintro rfl
    exact hs.left_notMem (right_mem_affineSpan_pair _ _ _)
  refine ⟨Z, ⟨hz, hs, ez, ?_⟩, ?_⟩
  · by_contra hne
    obtain ⟨W, hw, hsw, ew, hop⟩ := hc.exists_separating_neighbor e hz hs ez hne
    have hzw : Z ≠ W := by
      rintro rfl
      exact hop.right_notMem (right_mem_affineSpan_pair _ _ _)
    have hpw := (hpos W hw).mpr hsw
    obtain ⟨hd, hlt⟩ := hord W hw hpw Z hz ez.ne.symm hzw
    exact hop.symm.not_sSameSide (hlt.mp ((hmin ⟨W, hw, hpw, ew⟩).lt_of_ne hd))
  · rintro W ⟨hw, hsw, ew, ebw⟩
    by_contra hwz
    have hoff (Y : S) (hy : (Y : Point) ∈ c) (hya : Y ≠ A) (hyz : Y ≠ Z) :
        (Y : Point) ∉ line[ℝ, (A : Point), (Z : Point)] := by
      rw [mem_chord_line_iff hc.left_mem hz hy (Subtype.coe_ne_coe.mpr ez.ne)]
      exact not_or.mpr ⟨Subtype.coe_ne_coe.mpr hya, Subtype.coe_ne_coe.mpr hyz⟩
    have hwb := D.sSameSide_of_cell_edges ez ebw.symm hc.empty hc.left_mem hz hw hc.right_mem
      (hoff W hw ew.ne.symm hwz) (hoff B hc.right_mem e.ne.symm hbz)
    have hlt := (hord Z hz hp W hw ew.ne.symm hwz).2.mpr hwb
    exact hlt.not_ge (hmin ⟨W, hw, (hpos W hw).mpr hsw, ew⟩)

end TerminalRefinement.IncidentCircle

namespace TerminalRefinement

structure IncidentTriangle (D : LegalDelaunay S) (A B Q Z : S) : Prop where
  edgeAB : D.graph.Adj A B
  edgeAZ : D.graph.Adj A Z
  edgeBZ : D.graph.Adj B Z
  side : line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point)
  onCircle : ∃ c, IncidentCircle A B Q c ∧ (Z : Point) ∈ c

namespace IncidentTriangle

theorem mem (h : IncidentTriangle D A B Q Z) (hc : IncidentCircle A B Q c) : (Z : Point) ∈ c := by
  obtain ⟨d, hd, hz⟩ := h.onCircle
  exact hd.unique hc ▸ hz

theorem unique (h : IncidentTriangle D A B Q Z) (h' : IncidentTriangle D A B Q U) : Z = U := by
  obtain ⟨c, hc, hz⟩ := h.onCircle
  exact (hc.existsUnique_triangle h.edgeAB).unique ⟨hz, h.side, h.edgeAZ, h.edgeBZ⟩
    ⟨h'.mem hc, h'.side, h'.edgeAZ, h'.edgeBZ⟩

theorem swap (h : IncidentTriangle D A B Q Z) : IncidentTriangle D B A Q Z := by
  obtain ⟨c, hc, hz⟩ := h.onCircle
  refine ⟨h.edgeAB.symm, h.edgeBZ, h.edgeAZ, ?_, c, hc.swap, hz⟩
  simpa only [pair_comm (B : Point) (A : Point)] using h.side

end IncidentTriangle

end TerminalRefinement

theorem LegalDelaunay.existsUnique_incidentTriangle (D : LegalDelaunay S) (e : D.graph.Adj A B)
    (hq : (Q : Point) ∉ line[ℝ, (A : Point), (B : Point)]) :
    ∃! Z : S, IncidentTriangle D A B Q Z := by
  obtain ⟨c, hc, _⟩ := D.existsUnique_incidentCircle e hq
  obtain ⟨Z, ⟨hz, hs, ez, eb⟩, _⟩ := hc.existsUnique_triangle e
  have h : IncidentTriangle D A B Q Z := ⟨e, ez, eb, hs, c, hc, hz⟩
  exact ⟨Z, h, fun _ h' => h'.unique h⟩

theorem TerminalRefinement.Crossing.incidentTriangles {X : S} {t : ℝ}
    (cut : Crossing D X Q A B t) (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    (∃! Z : S, IncidentTriangle D A B X Z) ∧ (∃! W : S, IncidentTriangle D A B Q W) := by
  have hop := (cut.transverse h hne).1
  exact ⟨D.existsUnique_incidentTriangle cut.edge hop.left_notMem,
    D.existsUnique_incidentTriangle cut.edge hop.right_notMem⟩

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

def chord (ρ g : ℝ) : ℝ := 2 * ρ * sin (g / 2)

variable {ρ g : ℝ}

theorem chord_pos (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) : 0 < chord ρ g :=
  mul_pos (mul_pos two_pos hρ)
    (sin_pos_of_pos_of_lt_pi (half_pos hg.1) (by linarith only [hg.2]))

private theorem norm_circleMap_sub_circleMap_sq (c : ℂ) (r a b : ℝ) :
    ‖circleMap c r a - circleMap c r b‖ ^ 2 = 2*r^2*(1-cos (a-b)) := by
  rw [← sub_sub_sub_cancel_right (circleMap c r a) (circleMap c r b) c,
    circleMap_sub_center, circleMap_sub_center, circleMap_zero, circleMap_zero,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cos_sub]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  linear_combination r^2 * Real.sin_sq_add_cos_sq a + r^2 * Real.sin_sq_add_cos_sq b

theorem dist_circleMap_eq_chord (c : ℂ) (hρ : 0 < ρ) {a b : ℝ}
    (hab : b - a ∈ Ioo 0 (2 * π)) :
    dist (circleMap c ρ a) (circleMap c ρ b) = chord ρ (b - a) := by
  apply (sq_eq_sq₀ dist_nonneg (chord_pos hρ hab).le).mp
  rw [_root_.dist_comm, dist_eq_norm, norm_circleMap_sub_circleMap_sq, chord, mul_pow,
    sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  ring

private theorem chord_law_cos (ρ a b : ℝ) :
    chord ρ (b - a) * chord ρ (b - a) =
      chord ρ a * chord ρ a + chord ρ b * chord ρ b -
        2 * chord ρ a * chord ρ b * cos ((b - a) / 2) := by
  unfold chord
  rw [sub_div, sin_sub, cos_sub]
  linear_combination
    (2 * ρ * sin (b / 2)) ^ 2 * sin_sq_add_cos_sq (a / 2) +
    (2 * ρ * sin (a / 2)) ^ 2 * sin_sq_add_cos_sq (b / 2)

theorem angle_circleMap (c : ℂ) (hρ : 0 < ρ) {x a b : ℝ}
    (hxa : x < a) (hab : a < b) (hbx : b < x + 2 * π) :
    ∠ (circleMap c ρ a) (circleMap c ρ x) (circleMap c ρ b) = (b - a) / 2 := by
  have ha : a - x ∈ Ioo 0 (2 * π) := ⟨sub_pos.mpr hxa, by linarith only [hab, hbx]⟩
  have hb : b - x ∈ Ioo 0 (2 * π) := ⟨sub_pos.mpr (hxa.trans hab), by linarith only [hbx]⟩
  have hg : b - a ∈ Ioo 0 (2 * π) := ⟨sub_pos.mpr hab, by linarith only [hxa, hbx]⟩
  apply injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨(half_pos hg.1).le, by linarith only [hg.2]⟩
  have h := law_cos (circleMap c ρ a) (circleMap c ρ x) (circleMap c ρ b)
  rw [dist_circleMap_eq_chord c hρ hg, _root_.dist_comm _ (circleMap c ρ x),
    dist_circleMap_eq_chord c hρ ha, _root_.dist_comm _ (circleMap c ρ x),
    dist_circleMap_eq_chord c hρ hb] at h
  have he := chord_law_cos ρ (a - x) (b - x)
  rw [sub_sub_sub_cancel_right] at he
  have hp := mul_pos (mul_pos two_pos (chord_pos hρ ha)) (chord_pos hρ hb)
  exact mul_left_cancel₀ hp.ne' (sub_right_inj.mp (h.symm.trans he))

theorem chord_lt_two_mul_half (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) :
    chord ρ g < 2 * chord ρ (g / 2) := by
  have hh : g / 2 ∈ Ioo 0 (2 * π) := ⟨half_pos hg.1, (half_lt_self hg.1).trans hg.2⟩
  have hc : cos (g / 2 / 2) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith only [hh.2]) (half_pos hh.1)
  calc
    chord ρ g = 2 * chord ρ (g / 2) * cos (g / 2 / 2) := by
      have hs := sin_two_mul (g / 2 / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at hs
      rw [chord, hs, chord]
      ring
    _ < _ := mul_lt_of_lt_one_right (mul_pos two_pos (chord_pos hρ hh)) hc

variable {n : ℕ}

def Ordered (θ : Fin (n + 1) → ℝ) : Prop :=
  StrictMono θ ∧ θ (Fin.last n) < θ 0 + 2 * π

def gap (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (if i = Fin.last n then θ 0 + 2 * π else θ (i + 1)) - θ i

def oppositeAngle (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ := gap θ i / 2

def SideBounds (ρ : ℝ) (θ h : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, |h (i + 1) - h i| ≤ chord ρ (gap θ i)

namespace Ordered

variable {θ : Fin (n + 1) → ℝ} (hθ : Ordered θ)
include hθ

theorem angle_mem (i : Fin (n + 1)) : θ i ∈ Ico (θ 0) (θ 0 + 2 * π) :=
  ⟨hθ.1.monotone (Fin.zero_le i), (hθ.1.monotone (Fin.le_last i)).trans_lt hθ.2⟩

theorem vertices_injective (c : ℂ) (hρ : 0 < ρ) :
    Function.Injective (fun i => circleMap c ρ (θ i)) := by
  have hinj := injOn_circleMap_of_abs_sub_le' (c := c) hρ.ne'
    (show θ 0 + 2 * π - θ 0 ≤ 2 * π by linarith)
  exact fun i j h => hθ.1.injective (hinj (hθ.angle_mem i) (hθ.angle_mem j) h)

theorem angle_eq_oppositeAngle (c : ℂ) (hρ : 0 < ρ) {i j : Fin (n + 1)}
    (hj : j ≠ i) (hj' : j ≠ i + 1) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) (circleMap c ρ (θ (i + 1))) =
      oppositeAngle θ i := by
  unfold oppositeAngle gap
  by_cases hi : i = Fin.last n
  · subst i
    rw [Fin.last_add_one] at hj' ⊢
    rw [if_pos rfl]
    have h₀ := hθ.1 ((Fin.zero_le j).lt_of_ne hj'.symm)
    have h₁ := hθ.1 (Fin.lt_last_iff_ne_last.mpr hj)
    simpa only [periodic_circleMap c ρ (θ 0)] using
      angle_circleMap c hρ h₁ hθ.2 (add_lt_add_left h₀ (2 * π))
  rw [if_neg hi]
  have hil := Fin.lt_last_iff_ne_last.mpr hi
  have hab := hθ.1 (Fin.lt_add_one_iff.mpr hil)
  rcases lt_or_gt_of_ne hj with hji | hij
  · exact angle_circleMap c hρ (hθ.1 hji) hab
      (by linarith only [(hθ.angle_mem (i + 1)).2, (hθ.angle_mem j).1])
  · have hnext : i + 1 < j := by
      apply lt_of_le_of_ne _ hj'.symm
      rw [Fin.le_def, Fin.val_add_one_of_lt hil]
      exact hij
    have h₀ : θ j - 2 * π < θ i := by
      linarith only [(hθ.angle_mem j).2, (hθ.angle_mem i).1]
    have h₁ : θ (i + 1) < θ j - 2 * π + 2 * π := by
      rw [sub_add_cancel]
      exact hθ.1 hnext
    simpa only [(periodic_circleMap c ρ).sub_eq (θ j)] using angle_circleMap c hρ h₀ hab h₁

variable [NeZero n]

theorem gap_mem (i : Fin (n + 1)) : gap θ i ∈ Ioo 0 (2 * π) := by
  unfold gap
  split
  next hi =>
    subst i
    exact ⟨sub_pos.mpr hθ.2, by linarith only [hθ.1 (Fin.last_pos' (n := n))]⟩
  next hi =>
    exact ⟨sub_pos.mpr (hθ.1 (Fin.lt_add_one_iff.mpr (Fin.lt_last_iff_ne_last.mpr hi))),
      by linarith only [(hθ.angle_mem i).1, (hθ.angle_mem (i + 1)).2]⟩

theorem oppositeAngle_mem (i : Fin (n + 1)) : oppositeAngle θ i ∈ Ioo 0 π :=
  ⟨half_pos (hθ.gap_mem i).1, by unfold oppositeAngle; linarith only [(hθ.gap_mem i).2]⟩

theorem dist_eq_chord (c : ℂ) (hρ : 0 < ρ) (i : Fin (n + 1)) :
    dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) = chord ρ (gap θ i) := by
  have hg := hθ.gap_mem i
  by_cases hi : i = Fin.last n
  · subst i
    rw [gap, if_pos rfl] at hg ⊢
    rw [Fin.last_add_one]
    simpa only [periodic_circleMap c ρ (θ 0)] using dist_circleMap_eq_chord c hρ hg
  · rw [gap, if_neg hi] at hg ⊢
    exact dist_circleMap_eq_chord c hρ hg

theorem sideBounds_iff (c : ℂ) (hρ : 0 < ρ) (h : Fin (n + 1) → ℝ) :
    SideBounds ρ θ h ↔ ∀ i, |h (i + 1) - h i| ≤
      dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) := by
  simp only [SideBounds, hθ.dist_eq_chord c hρ]

end Ordered

def refineAngles (θ : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![θ 0, (θ 0 + θ 1) / 2, θ 1, θ 2, (θ 2 + (θ 0 + 2 * π)) / 2]

variable {θ h : Fin 3 → ℝ}

theorem Ordered.refineAngles_ordered (hθ : Ordered θ) : Ordered (refineAngles θ) := by
  have h₀ : θ 0 < θ 1 := hθ.1 (by decide)
  have h₂ : θ 2 < θ 0 + 2 * π := hθ.2
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, add_div_two_lt_right.mpr h₂⟩
  intro i
  fin_cases i
  · exact left_lt_add_div_two.mpr h₀
  · exact add_div_two_lt_right.mpr h₀
  · exact hθ.1 (show (1 : Fin 3) < 2 by decide)
  · exact left_lt_add_div_two.mpr h₂

theorem gap_refineAngles (θ : Fin 3 → ℝ) :
    gap (refineAngles θ) =
      ![gap θ 0 / 2, gap θ 0 / 2, gap θ 1, gap θ 2 / 2, gap θ 2 / 2] := by
  funext i
  fin_cases i
  · change (θ 0 + θ 1) / 2 - θ 0 = (θ 1 - θ 0) / 2
    ring
  · change θ 1 - (θ 0 + θ 1) / 2 = (θ 1 - θ 0) / 2
    ring
  · rfl
  · change (θ 2 + (θ 0 + 2 * π)) / 2 - θ 2 = (θ 0 + 2 * π - θ 2) / 2
    ring
  · change θ 0 + 2 * π - (θ 2 + (θ 0 + 2 * π)) / 2 = (θ 0 + 2 * π - θ 2) / 2
    ring

def commonGain (ρ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  min (2 * chord ρ (gap θ 0 / 2) - chord ρ (gap θ 0))
      (2 * chord ρ (gap θ 2 / 2) - chord ρ (gap θ 2))

theorem commonGain_pos (hρ : 0 < ρ) (hθ : Ordered θ) : 0 < commonGain ρ θ :=
  lt_min (sub_pos.mpr (chord_lt_two_mul_half hρ (hθ.gap_mem 0)))
    (sub_pos.mpr (chord_lt_two_mul_half hρ (hθ.gap_mem 2)))

def refineLabels (h : Fin 3 → ℝ) (δ : ℝ) : Fin 5 → ℝ :=
  ![h 0 - δ, (h 0 - δ + h 1) / 2, h 1, h 2, (h 0 - δ + h 2) / 2]

variable {δ : ℝ}

theorem interpolate_lt {x y : ℝ} (hxy : |y - x| ≤ chord ρ g)
    (hδ : 0 ≤ δ) (hg : δ < 2 * chord ρ (g / 2) - chord ρ g) :
    |(x - δ + y) / 2 - (x - δ)| < chord ρ (g / 2) ∧
    |y - (x - δ + y) / 2| < chord ρ (g / 2) := by
  rw [abs_le] at hxy
  rw [abs_lt, abs_lt]
  constructor <;> constructor <;> linarith only [hxy.1, hxy.2, hδ, hg]

theorem refined_strict (hh : SideBounds ρ θ h) (hδ : δ ∈ Ioo 0 (commonGain ρ θ))
    (i : Fin 5) (hi : i ≠ 2) :
    |refineLabels h δ (i + 1) - refineLabels h δ i| < chord ρ (gap (refineAngles θ) i) := by
  obtain ⟨h₀, h₂⟩ := lt_min_iff.mp hδ.2
  have hleft := interpolate_lt (hh 0) hδ.1.le h₀
  have hright := interpolate_lt ((abs_sub_comm _ _).trans_le (hh 2)) hδ.1.le h₂
  rw [gap_refineAngles]
  fin_cases i
  · exact hleft.1
  · exact hleft.2
  · exact (hi rfl).elim
  · rw [abs_sub_comm]
    exact hright.2
  · rw [abs_sub_comm]
    exact hright.1

theorem SideBounds.refined (hh : SideBounds ρ θ h) (hδ : δ ∈ Ioo 0 (commonGain ρ θ)) :
    SideBounds ρ (refineAngles θ) (refineLabels h δ) := by
  intro i
  by_cases hi : i = 2
  · subst i
    exact hh 1
  · exact (refined_strict hh hδ i hi).le

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

abbrev SideReading := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

def EndpointExact (R : SideReading) : Prop :=
  ∀ ⦃L a b φ : ℝ⦄, 0 < L → |b - a| ≤ L → φ ∈ Ioo 0 π →
    R L a b φ 0 = a ∧ R L a b φ 1 = b

def ofNormalized (F : ℝ → ℝ → ℝ → ℝ) : SideReading :=
  fun L a b φ z => a + L * F φ ((b - a) / L) z

theorem endpointExact_ofNormalized {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ φ ∈ Ioo 0 π, ∀ k ∈ Icc (-1 : ℝ) 1, F φ k 0 = 0 ∧ F φ k 1 = k) :
    EndpointExact (ofNormalized F) := by
  intro L a b φ hL hab hφ
  have hk : (b - a) / L ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hL, div_le_one hL]
    exact hab
  obtain ⟨h₀, h₁⟩ := hF φ hφ _ hk
  simp [ofNormalized, h₀, h₁, mul_div_cancel₀ _ hL.ne']

def exitAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : SideReading) (X A B Y : E) (a b : ℝ) : ℝ :=
  R (dist A B) a b (π - ∠ A X B) (dist Y A / dist A B)

variable {R : SideReading} {P ρ z : ℝ}

section Polygon

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ}

def mark (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (z : ℝ) : ℂ :=
  lineMap (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) z

theorem mark_zero (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    mark c ρ θ i 0 = circleMap c ρ (θ i) :=
  lineMap_apply_zero _ _

theorem mark_image (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    mark c ρ θ i '' Icc 0 1 =
      segment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) :=
  (segment_eq_image_lineMap ℝ _ _).symm

def sideValue (R : SideReading) (ρ : ℝ) (θ h : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (φ z : ℝ) : ℝ :=
  R (chord ρ (gap θ i)) (h i) (h (i + 1)) φ z

variable [NeZero n]

theorem EndpointExact.side_endpoints (he : EndpointExact R) (hρ : 0 < ρ)
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) (i : Fin (n + 1)) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    sideValue R ρ θ h i φ 0 = h i ∧ sideValue R ρ θ h i φ 1 = h (i + 1) :=
  he (chord_pos hρ (hθ.gap_mem i)) (hh i) hφ

theorem Ordered.fraction_mark (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
    (i : Fin (n + 1)) (hz : z ∈ Icc 0 1) :
    dist (mark c ρ θ i z) (circleMap c ρ (θ i)) /
      dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) = z := by
  rw [mark, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hz.1,
    hθ.dist_eq_chord c hρ i, mul_div_cancel_right₀ _ (chord_pos hρ (hθ.gap_mem i)).ne']

theorem Ordered.exitAt_mark (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
    (R : SideReading) (h : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hj : j ≠ i) (hj' : j ≠ i + 1) (hz : z ∈ Icc 0 1) :
    exitAt R (circleMap c ρ (θ j)) (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1)))
      (mark c ρ θ i z) (h i) (h (i + 1)) =
        sideValue R ρ θ h i (π - oppositeAngle θ i) z := by
  rw [exitAt, hθ.fraction_mark c hρ i hz, hθ.angle_eq_oppositeAngle c hρ hj hj',
    hθ.dist_eq_chord c hρ i]
  rfl

end Polygon

def PentagonComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ → ∀ ⦃θ h : Fin 5 → ℝ⦄, Ordered θ → SideBounds ρ θ h →
    ∀ ⦃i j : Fin 5⦄, i ≠ j → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      sideValue R ρ θ h j (π - oppositeAngle θ j) y -
        sideValue R ρ θ h i (oppositeAngle θ i) x ≤
          P * dist (mark c ρ θ j y) (mark c ρ θ i x)

namespace PentagonComparison

variable (hc : PentagonComparison P R) (he : EndpointExact R)
include hc he

theorem from_vertex (c : ℂ) (hρ : 0 < ρ) {θ h : Fin 5 → ℝ}
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) {i j : Fin 5}
    (hij : i ≠ j) (hz : z ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) z - h i ≤
      P * dist (mark c ρ θ j z) (circleMap c ρ (θ i)) := by
  have hle := hc c hρ hθ hh hij 0 (left_mem_Icc.mpr zero_le_one) z hz
  rwa [(he.side_endpoints hρ hθ hh i (hθ.oppositeAngle_mem i)).1, mark_zero] at hle

variable {θ h : Fin 3 → ℝ}

theorem first_comparison_of_decrease (c : ℂ) (hρ : 0 < ρ)
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) {δ : ℝ} (hδ : δ ∈ Ioo 0 (commonGain ρ θ))
    (hz : z ∈ Icc 0 1) :
    sideValue R ρ θ h 1 (π - oppositeAngle θ 1) z - h 0 + δ ≤
      P * dist (mark c ρ θ 1 z) (circleMap c ρ (θ 0)) := by
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  exact hc.from_vertex he c hρ hθ.refineAngles_ordered (hh.refined hδ)
    (i := 0) (j := 2) (by decide) hz

theorem first_comparison_with_gain (c : ℂ) (hρ : 0 < ρ)
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) (hz : z ∈ Icc 0 1) :
    sideValue R ρ θ h 1 (π - oppositeAngle θ 1) z - h 0 + commonGain ρ θ ≤
      P * dist (mark c ρ θ 1 z) (circleMap c ρ (θ 0)) := by
  rw [← le_sub_iff_add_le']
  apply le_of_forall_lt
  intro d hd
  obtain ⟨δ, hlt, hδ⟩ := exists_between (max_lt hd (commonGain_pos hρ hθ))
  obtain ⟨hdδ, hpos⟩ := max_lt_iff.mp hlt
  exact hdδ.trans_le (le_sub_iff_add_le'.mpr
    (hc.first_comparison_of_decrease he c hρ hθ hh ⟨hpos, hδ⟩ hz))

theorem first_comparison_at (c : ℂ) (hρ : 0 < ρ) (hθ : Ordered θ) (hh : SideBounds ρ θ h)
    {Y : ℂ} (hY : Y ∈ segment ℝ (circleMap c ρ (θ 1)) (circleMap c ρ (θ 2))) :
    exitAt R (circleMap c ρ (θ 0)) (circleMap c ρ (θ 1)) (circleMap c ρ (θ 2)) Y
      (h 1) (h 2) - h 0 + commonGain ρ θ ≤ P * dist Y (circleMap c ρ (θ 0)) := by
  obtain ⟨z, hz, rfl⟩ := (mark_image c ρ θ 1).symm ▸ hY
  have hval := hθ.exitAt_mark c hρ R h (i := 1) (j := 0) (by decide) (by decide) hz
  exact (congrArg (fun v => v - h 0 + commonGain ρ θ) hval).trans_le
    (hc.first_comparison_with_gain he c hρ hθ hh hz)

end PentagonComparison

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

theorem dist_lineMap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X A B : E) (z : ℝ) :
    dist (lineMap A B z) X ^ 2 = (1 - z) * dist X A ^ 2 + z * dist X B ^ 2 -
      z * (1 - z) * dist A B ^ 2 := by
  rw [_root_.dist_comm _ X]
  simp only [dist_eq_norm, lineMap_apply_module, norm_sub_sq_real, norm_add_sq_real,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

theorem dist_lineMap_eq_of_sides {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X A B : E} {X' A' B' : F}
    (hXA : dist X' A' = dist X A) (hAB : dist A' B' = dist A B)
    (hXB : dist X' B' = dist X B) (z : ℝ) :
    dist (lineMap A' B' z) X' = dist (lineMap A B z) X := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_lineMap_sq, dist_lineMap_sq, hXA, hAB, hXB]

def triangleAngles (X A B : Point) : Fin 3 → ℝ :=
  ![0, 2 * ∠ X B A, 2 * ∠ X B A + 2 * ∠ A X B]

def triangleRadius (X A B : Point) : ℝ :=
  dist A B / sin (∠ A X B) / 2

def triangleVertex (X A B : Point) (i : Fin 3) : ℂ :=
  circleMap 0 (triangleRadius X A B) (triangleAngles X A B i)

def triangleGain (X A B : Point) : ℝ :=
  commonGain (triangleRadius X A B) (triangleAngles X A B)

variable {X A B : Point}

section Realization

variable (hn : ¬ Collinear ℝ ({X, A, B} : Set Point))
include hn

private theorem triangle_angle_sum : ∠ X B A + ∠ A X B + ∠ X A B = π := by
  rw [add_right_comm, ← angle_comm B A X]
  exact angle_add_angle_add_angle_eq_pi A (ne₁₃_of_not_collinear hn).symm

private theorem triangle_noncollinear_at_X : ¬ Collinear ℝ ({A, X, B} : Set Point) := by
  rwa [insert_comm A X]

theorem triangleAngles_ordered : Ordered (triangleAngles X A B) := by
  have hB : 0 < ∠ X B A := angle_pos_of_not_collinear (by rwa [pair_comm B A])
  have hX := angle_pos_of_not_collinear (triangle_noncollinear_at_X hn)
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mul_pos two_pos hB
    · exact lt_add_of_pos_right _ (mul_pos two_pos hX)
  · change 2 * ∠ X B A + 2 * ∠ A X B < 0 + 2 * π
    linarith only [triangle_angle_sum hn, angle_pos_of_not_collinear hn]

theorem triangleRadius_pos : 0 < triangleRadius X A B :=
  half_pos (div_pos (dist_pos.mpr (ne₂₃_of_not_collinear hn))
    (sin_pos_of_not_collinear (triangle_noncollinear_at_X hn)))

theorem oppositeAngle_triangle :
    oppositeAngle (triangleAngles X A B) = ![∠ X B A, ∠ A X B, ∠ X A B] := by
  funext i
  fin_cases i
  · change (2 * ∠ X B A - 0) / 2 = ∠ X B A
    ring
  · change (2 * ∠ X B A + 2 * ∠ A X B - 2 * ∠ X B A) / 2 = ∠ A X B
    ring
  · change (0 + 2 * π - (2 * ∠ X B A + 2 * ∠ A X B)) / 2 = ∠ X A B
    linarith only [triangle_angle_sum hn]

theorem triangle_chord (i : Fin 3) :
    chord (triangleRadius X A B) (gap (triangleAngles X A B) i) =
      ![dist X A, dist A B, dist X B] i := by
  have hs := sin_pos_of_not_collinear (triangle_noncollinear_at_X hn)
  have h₀ := law_sin X B A
  rw [_root_.dist_comm B A, _root_.dist_comm A X] at h₀
  have h₂ := law_sin A X B
  rw [_root_.dist_comm B A, angle_comm B A X] at h₂
  change 2 * (dist A B / sin (∠ A X B) / 2) * sin (oppositeAngle (triangleAngles X A B) i) = _
  rw [oppositeAngle_triangle hn, mul_div_cancel₀ _ two_ne_zero, div_mul_eq_mul_div,
    div_eq_iff hs.ne']
  fin_cases i
  · exact (mul_comm _ _).trans (h₀.trans (mul_comm _ _))
  · rfl
  · exact (mul_comm _ _).trans (h₂.symm.trans (mul_comm _ _))

theorem triangle_sides :
    dist (triangleVertex X A B 0) (triangleVertex X A B 1) = dist X A ∧
    dist (triangleVertex X A B 1) (triangleVertex X A B 2) = dist A B ∧
    dist (triangleVertex X A B 0) (triangleVertex X A B 2) = dist X B := by
  have hd (i : Fin 3) :
      dist (triangleVertex X A B i) (triangleVertex X A B (i + 1)) =
        ![dist X A, dist A B, dist X B] i :=
    ((triangleAngles_ordered hn).dist_eq_chord 0 (triangleRadius_pos hn) i).trans
      (triangle_chord hn i)
  exact ⟨hd 0, hd 1, (_root_.dist_comm _ _).trans (hd 2)⟩

theorem triangle_angle :
    ∠ (triangleVertex X A B 1) (triangleVertex X A B 0) (triangleVertex X A B 2) = ∠ A X B :=
  ((triangleAngles_ordered hn).angle_eq_oppositeAngle 0 (triangleRadius_pos hn)
    (i := 1) (j := 0) (by decide) (by decide)).trans (congrFun (oppositeAngle_triangle hn) 1)

theorem sideBounds_triangle_iff (x a b : ℝ) :
    SideBounds (triangleRadius X A B) (triangleAngles X A B) ![x, a, b] ↔
      |a - x| ≤ dist X A ∧ |b - a| ≤ dist A B ∧ |b - x| ≤ dist X B := by
  unfold SideBounds
  simp_rw [triangle_chord hn]
  constructor
  · intro hh
    exact ⟨hh 0, hh 1, (abs_sub_comm b x).trans_le (hh 2)⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact (abs_sub_comm x b).trans_le h₂

theorem dist_triangle_mark (z : ℝ) :
    dist (mark 0 (triangleRadius X A B) (triangleAngles X A B) 1 z) (triangleVertex X A B 0) =
      dist (lineMap A B z) X := by
  obtain ⟨hXA, hAB, hXB⟩ := triangle_sides hn
  exact dist_lineMap_eq_of_sides hXA hAB hXB z

theorem exitAt_triangle_mark (R : SideReading) (a b z : ℝ) :
    exitAt R (triangleVertex X A B 0) (triangleVertex X A B 1) (triangleVertex X A B 2)
      (mark 0 (triangleRadius X A B) (triangleAngles X A B) 1 z) a b =
        exitAt R X A B (lineMap A B z) a b := by
  change exitAt R _ _ _ (lineMap (triangleVertex X A B 1) (triangleVertex X A B 2) z) a b = _
  rw [exitAt, exitAt, triangle_angle hn, dist_lineMap_left, dist_lineMap_left,
    (triangle_sides hn).2.1]

theorem triangleGain_pos : 0 < triangleGain X A B :=
  commonGain_pos (triangleRadius_pos hn) (triangleAngles_ordered hn)

end Realization

namespace PentagonComparison

variable {P : ℝ} {R : SideReading} (hc : PentagonComparison P R) (he : EndpointExact R)
variable (hn : ¬ Collinear ℝ ({X, A, B} : Set Point))
include hc he hn

theorem triangle_comparison_with_gain {x a b : ℝ}
    (hXA : |a - x| ≤ dist X A) (hAB : |b - a| ≤ dist A B) (hXB : |b - x| ≤ dist X B)
    {Y : Point} (hY : Y ∈ segment ℝ A B) :
    exitAt R X A B Y a b - x + triangleGain X A B ≤ P * dist Y X := by
  rw [segment_eq_image_lineMap] at hY
  obtain ⟨z, hz, rfl⟩ := hY
  rw [← exitAt_triangle_mark hn, ← dist_triangle_mark hn]
  exact hc.first_comparison_at he 0 (triangleRadius_pos hn) (triangleAngles_ordered hn)
    ((sideBounds_triangle_iff hn x a b).mpr ⟨hXA, hAB, hXB⟩) (lineMap_mem_segment ℝ _ _ hz)

end PentagonComparison

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect

variable {S : Finset Point} {U : ℝ}

theorem Consecutive.induction {F : S → S → Prop}
    (base : ∀ x y, Consecutive x y → F x y)
    (split : ∀ x z y : S, Sbtw ℝ (x : Point) (z : Point) (y : Point) →
      F x z → F z y → F x y) {p q : S} (hpq : p ≠ q) : F p q := by
  have wf := Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) (fun t : S × S => dist t.1 t.2))
  refine wf.induction (C := fun t => t.1 ≠ t.2 → F t.1 t.2) (p, q) ?_ hpq
  rintro ⟨x, y⟩ ih hxy
  by_cases h : ∃ z : S, Sbtw ℝ (x : Point) (z : Point) (y : Point)
  · obtain ⟨z, hz⟩ := h
    have hxz : x ≠ z := Subtype.coe_ne_coe.mp hz.left_ne
    have hzy : z ≠ y := Subtype.coe_ne_coe.mp hz.ne_right
    have hd : dist x z + dist z y = dist x y := hz.wbtw.dist_add_dist
    have hl := (lt_add_of_pos_right _ (dist_pos.mpr hzy)).trans_eq hd
    have hr := (lt_add_of_pos_left _ (dist_pos.mpr hxz)).trans_eq hd
    exact split x z y hz (ih (x, z) hl hxz) (ih (z, y) hr hzy)
  · exact base x y ⟨hxy, not_exists.mp h⟩

namespace LegalDelaunay

variable (D : LegalDelaunay S)

theorem d_D_lt_of_consecutive
    (h : ∀ x y : S, Consecutive x y → d_D D x y < U * dist x y)
    {p q : S} (hpq : p ≠ q) : d_D D p q < U * dist p q := by
  refine Consecutive.induction (F := fun x y => d_D D x y < U * dist x y) h ?_ hpq
  intro x z y hz hl hr
  have hd : dist x z + dist z y = dist x y := hz.wbtw.dist_add_dist
  rw [← hd, mul_add]
  exact (d_D_triangle D x z y).trans_lt (add_lt_add hl hr)

theorem d_D_lt_iff_consecutive_nonedge (hU : 1 < U) :
    (∀ p q : S, p ≠ q → d_D D p q < U * dist p q) ↔
      ∀ x y : S, Consecutive x y → ¬ D.graph.Adj x y → d_D D x y < U * dist x y := by
  refine ⟨fun h x y hxy _ => h x y hxy.1, fun h _ _ hpq => D.d_D_lt_of_consecutive ?_ hpq⟩
  intro x y hxy
  by_cases e : D.graph.Adj x y
  · rw [d_D_eq_dist_of_adj e]
    exact lt_mul_of_one_lt_left (dist_pos.mpr hxy.1) hU
  · exact h x y hxy e

theorem d_D_le_of_consecutive
    (h : ∀ x y : S, Consecutive x y → d_D D x y ≤ U * dist x y)
    (p q : S) : d_D D p q ≤ U * dist p q := by
  by_cases hpq : p = q
  · simp [hpq]
  refine Consecutive.induction (F := fun x y => d_D D x y ≤ U * dist x y) h ?_ hpq
  intro x z y hz hl hr
  have hd : dist x z + dist z y = dist x y := hz.wbtw.dist_add_dist
  rw [← hd, mul_add]
  exact (d_D_triangle D x z y).trans (add_le_add hl hr)

theorem exists_max_stretch :
    ∃ x y : S, Consecutive x y ∧
      ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ d_D D x y / dist x y := by
  let T := {t : S × S // Consecutive t.1 t.2}
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card S by rw [Fintype.card_coe]; exact D.card_ge)
  have : Nonempty T := Consecutive.induction (F := fun _ _ => Nonempty T)
    (fun x y h => ⟨⟨(x, y), h⟩⟩) (fun _ _ _ _ hl _ => hl) hab
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hmax⟩ :=
    Finite.exists_max (fun t : T => d_D D t.val.1 t.val.2 / dist t.val.1 t.val.2)
  refine ⟨x, y, hxy, fun p q hpq => (div_le_iff₀ (dist_pos.mpr hpq)).mpr
    (D.d_D_le_of_consecutive ?_ p q)⟩
  exact fun u v huv => (div_le_iff₀ (dist_pos.mpr huv.1)).mp (hmax ⟨(u, v), huv⟩)

theorem exists_stretch_gap (hlt : ∀ p q : S, p ≠ q → d_D D p q < U * dist p q) :
    ∃ ε > 0, ∀ p q : S, p ≠ q → d_D D p q / dist p q ≤ U - ε := by
  obtain ⟨x, y, hxy, hmax⟩ := D.exists_max_stretch
  have hr := (div_lt_iff₀ (dist_pos.mpr hxy.1)).mpr (hlt x y hxy.1)
  exact ⟨_, sub_pos.mpr hr, by rw [sub_sub_cancel]; exact hmax⟩

theorem not_collinear_of_triangle {X A B : S}
    (eXA : D.graph.Adj X A) (eAB : D.graph.Adj A B) (eXB : D.graph.Adj X B) :
    ¬ Collinear ℝ ({↑X, ↑A, ↑B} : Set Point) := by
  have hXA := Subtype.coe_ne_coe.mpr eXA.ne
  have hAB := Subtype.coe_ne_coe.mpr eAB.ne
  have hXB := Subtype.coe_ne_coe.mpr eXB.ne
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact (D.clear eXB).2 A ⟨h, hXA.symm, hAB⟩
  · exact (D.clear eXA).2 B ⟨h.symm, hXB.symm, hAB.symm⟩
  · exact (D.clear eAB).2 X ⟨h.symm, hXA, hXB⟩

end LegalDelaunay

namespace TerminalRefinement

structure FirstExit (D : LegalDelaunay S) (X Q : S) where
  A : S
  B : S
  Y : Point
  edgeXA : D.graph.Adj X A
  edgeAB : D.graph.Adj A B
  edgeXB : D.graph.Adj X B
  onSide : Y ∈ segment ℝ (A : Point) (B : Point)
  between : Wbtw ℝ (X : Point) Y (Q : Point)

variable {D : LegalDelaunay S} {X Q : S} {P : ℝ} {R : SideReading}

theorem FirstExit.gain_pos (e : FirstExit D X Q) : 0 < triangleGain X e.A e.B :=
  triangleGain_pos (D.not_collinear_of_triangle e.edgeXA e.edgeAB e.edgeXB)

def FirstExit.RemainingEstimate (e : FirstExit D X Q) (P : ℝ) (R : SideReading)
    (h : S → ℝ) : Prop :=
  h Q - exitAt R (X : Point) e.A e.B e.Y (h e.A) (h e.B) ≤ P * dist (Q : Point) e.Y

def FirstExitEstimates (D : LegalDelaunay S) (P : ℝ) (R : SideReading) : Prop :=
  ∀ X Q : S, Consecutive X Q → ¬ D.graph.Adj X Q →
    ∃ e : FirstExit D X Q, e.RemainingEstimate P R (d_D D X)

namespace PentagonComparison

variable (hc : PentagonComparison P R) (he : EndpointExact R)
include hc he

theorem terminal_comparison_with_gain (e : FirstExit D X Q) {h : S → ℝ}
    (hh : Admissible D h) (hrest : e.RemainingEstimate P R h) :
    h Q - h X + triangleGain X e.A e.B ≤ P * dist X Q := by
  have hfirst := hc.triangle_comparison_with_gain he
    (D.not_collinear_of_triangle e.edgeXA e.edgeAB e.edgeXB)
    ((abs_sub_comm _ _).trans_le (hh e.edgeXA))
    ((abs_sub_comm _ _).trans_le (hh e.edgeAB))
    ((abs_sub_comm _ _).trans_le (hh e.edgeXB)) e.onSide
  unfold FirstExit.RemainingEstimate at hrest
  have hsum := add_le_add hrest hfirst
  rw [← add_assoc, sub_add_sub_cancel, ← mul_add, e.between.symm.dist_add_dist,
    _root_.dist_comm (Q : Point) (X : Point)] at hsum
  exact hsum

theorem d_D_add_triangleGain_le (e : FirstExit D X Q)
    (hrest : e.RemainingEstimate P R (d_D D X)) :
    d_D D X Q + triangleGain X e.A e.B ≤ P * dist X Q := by
  simpa only [d_D_self, sub_zero] using
    hc.terminal_comparison_with_gain he e (admissible_d_D D X) hrest

end PentagonComparison

end TerminalRefinement

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

def AngularMonotone (R : SideReading) : Prop :=
  ∀ ⦃L a b z : ℝ⦄, 0 < L → |b - a| ≤ L → z ∈ Icc 0 1 →
    MonotoneOn (fun φ => R L a b φ z) (Ioo 0 π)

def OrientationIndependent (R : SideReading) : Prop :=
  ∀ ⦃L a b φ z : ℝ⦄, 0 < L → |b - a| ≤ L → φ ∈ Ioo 0 π → z ∈ Icc 0 1 →
    R L b a φ (1 - z) = R L a b φ z

def TriangleComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ ⦃A B C : Point⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
    ∀ ⦃a b c : ℝ⦄, |b - a| ≤ dist A B → |c - b| ≤ dist B C → |c - a| ≤ dist A C →
    ∀ ⦃Y Z : Point⦄, Y ∈ segment ℝ A B → Z ∈ segment ℝ A C →
      exitAt R B A C Z a c - R (dist A B) a b (∠ A C B) (dist Y A / dist A B) ≤
        P * dist Z Y

variable {F : ℝ → ℝ → ℝ → ℝ}

private theorem slope_mem {L a b : ℝ} (hL : 0 < L) (hab : |b - a| ≤ L) :
    (b - a) / L ∈ Icc (-1 : ℝ) 1 := by
  rwa [mem_Icc, ← abs_le, abs_div, abs_of_pos hL, div_le_one hL]

theorem angularMonotone_ofNormalized
    (hF : ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      MonotoneOn (fun φ => F φ k z) (Ioo 0 π)) :
    AngularMonotone (ofNormalized F) := by
  intro L a b z hL hab hz φ hφ ψ hψ hle
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hF _ (slope_mem hL hab) z hz hφ hψ hle) hL.le) a

theorem orientationIndependent_ofNormalized
    (hF : ∀ φ ∈ Ioo 0 π, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      F φ k z = k + F φ (-k) (1 - z)) :
    OrientationIndependent (ofNormalized F) := by
  intro L a b φ z hL hab hφ hz
  unfold ofNormalized
  rw [hF φ hφ _ (slope_mem hL hab) z hz, ← neg_div, neg_sub, mul_add,
    mul_div_cancel₀ _ hL.ne']
  ring

variable {S : Finset Point} {D : LegalDelaunay S} {X Q : S}
variable {P : ℝ} {R : SideReading} {h : S → ℝ}

structure FaceExit (D : LegalDelaunay S) where
  X : S
  A : S
  B : S
  Y : Point
  edgeXA : D.graph.Adj X A
  edgeAB : D.graph.Adj A B
  edgeXB : D.graph.Adj X B
  onSide : Y ∈ segment ℝ (A : Point) (B : Point)

def FirstExit.toFaceExit (e : FirstExit D X Q) : FaceExit D :=
  ⟨X, e.A, e.B, e.Y, e.edgeXA, e.edgeAB, e.edgeXB, e.onSide⟩

namespace FaceExit

variable (u : FaceExit D)

def exitAngle : ℝ := ∠ (u.A : Point) (u.X : Point) (u.B : Point)

def entryAngle : ℝ := ∠ (u.A : Point) (u.B : Point) (u.X : Point)

def outgoing (R : SideReading) (h : S → ℝ) : ℝ :=
  exitAt R (u.X : Point) u.A u.B u.Y (h u.A) (h u.B)

def incoming (R : SideReading) (h : S → ℝ) (Y : Point) : ℝ :=
  R (dist u.A u.X) (h u.A) (h u.X) u.entryAngle (dist Y (u.A : Point) / dist u.A u.X)

theorem supplement_mem : π - u.exitAngle ∈ Ioo 0 π := by
  have hn := D.not_collinear_of_triangle u.edgeXA.symm u.edgeXB u.edgeAB
  exact ⟨sub_pos.mpr (angle_lt_pi_of_not_collinear hn),
    sub_lt_self _ (angle_pos_of_not_collinear hn)⟩

theorem entryAngle_mem : u.entryAngle ∈ Ioo 0 π := by
  have hn := D.not_collinear_of_triangle u.edgeAB u.edgeXB.symm u.edgeXA.symm
  exact ⟨angle_pos_of_not_collinear hn, angle_lt_pi_of_not_collinear hn⟩

theorem fraction_mem : dist u.Y (u.A : Point) / dist u.A u.B ∈ Icc (0 : ℝ) 1 := by
  have hd : dist u.A u.B = dist (u.A : Point) u.Y + dist u.Y (u.B : Point) :=
    (dist_add_dist_of_mem_segment u.onSide).symm
  refine ⟨div_nonneg dist_nonneg dist_nonneg, (div_le_one (dist_pos.mpr u.edgeAB.ne)).mpr ?_⟩
  rw [hd, _root_.dist_comm u.Y]
  exact le_add_of_nonneg_right dist_nonneg

theorem reverse_fraction :
    dist u.Y (u.B : Point) / dist u.B u.A = 1 - dist u.Y (u.A : Point) / dist u.A u.B := by
  rw [_root_.dist_comm u.B, one_sub_div (dist_pos.mpr u.edgeAB.ne).ne', _root_.dist_comm u.Y (u.A : Point)]
  exact congrArg (· / dist u.A u.B)
    (eq_sub_of_add_eq' (dist_add_dist_of_mem_segment u.onSide))

theorem outgoing_eq_label (he : EndpointExact R) (hh : Admissible D h) (hQ : u.Y = Q) :
    u.outgoing R h = h Q := by
  have hend := he (dist_pos.mpr u.edgeAB.ne)
    ((abs_sub_comm _ _).trans_le (hh u.edgeAB)) u.supplement_mem
  have hsite : Q = u.A ∨ Q = u.B := by
    by_contra! hne
    have hb := mem_segment_iff_wbtw.mp u.onSide
    rw [hQ] at hb
    exact (D.clear u.edgeAB).2 Q ⟨hb, Subtype.coe_ne_coe.mpr hne.1, Subtype.coe_ne_coe.mpr hne.2⟩
  unfold outgoing exitAt
  rw [hQ]
  rcases hsite with rfl | rfl
  · rw [_root_.dist_self, zero_div]
    exact hend.1
  · rw [_root_.dist_comm (u.B : Point), div_self (dist_pos.mpr (Subtype.coe_ne_coe.mpr u.edgeAB.ne)).ne']
    exact hend.2

theorem comparison (hc : TriangleComparison P R) (hh : Admissible D h)
    {Y : Point} (hY : Y ∈ segment ℝ (u.A : Point) (u.X : Point)) :
    u.outgoing R h - u.incoming R h Y ≤ P * dist u.Y Y :=
  hc (D.not_collinear_of_triangle u.edgeXA.symm u.edgeXB u.edgeAB)
    ((abs_sub_comm _ _).trans_le (hh u.edgeXA.symm))
    ((abs_sub_comm _ _).trans_le (hh u.edgeXB))
    ((abs_sub_comm _ _).trans_le (hh u.edgeAB)) hY u.onSide

theorem comparison_from_vertex (he : EndpointExact R) (hc : TriangleComparison P R)
    (hh : Admissible D h) : u.outgoing R h - h u.X ≤ P * dist u.Y (u.X : Point) := by
  have hend := he (dist_pos.mpr u.edgeXA.symm.ne)
    ((abs_sub_comm _ _).trans_le (hh u.edgeXA.symm)) u.entryAngle_mem
  have hfrac : dist (u.X : Point) (u.A : Point) / dist u.A u.X = 1 := by
    rw [_root_.dist_comm]
    exact div_self (dist_pos.mpr u.edgeXA.symm.ne).ne'
  have hle := u.comparison hc hh (right_mem_segment ℝ _ _)
  rwa [incoming, hfrac, hend.2] at hle

end FaceExit

structure Transit (u v : FaceExit D) : Prop where
  shared : s(u.A, u.B) = s(v.A, v.X)
  legal : u.exitAngle + v.entryAngle ≤ π

namespace Transit

variable {u v : FaceExit D} (t : Transit u v)
include t

theorem onEntry : u.Y ∈ segment ℝ (v.A : Point) (v.X : Point) := by
  rcases Sym2.eq_iff.mp t.shared with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]
    exact u.onSide
  · rw [← ha, ← hb, segment_symm]
    exact u.onSide

theorem incoming_eq (hr : OrientationIndependent R) (hh : Admissible D h) :
    v.incoming R h u.Y = R (dist u.A u.B) (h u.A) (h u.B) v.entryAngle
      (dist u.Y (u.A : Point) / dist u.A u.B) := by
  unfold FaceExit.incoming
  rcases Sym2.eq_iff.mp t.shared with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]
  · rw [← ha, ← hb, u.reverse_fraction, _root_.dist_comm u.B]
    exact hr (dist_pos.mpr u.edgeAB.ne) ((abs_sub_comm _ _).trans_le (hh u.edgeAB))
      v.entryAngle_mem u.fraction_mem

theorem hinge (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hh : Admissible D h) : v.incoming R h u.Y ≤ u.outgoing R h := by
  rw [t.incoming_eq hr hh]
  exact hm (dist_pos.mpr u.edgeAB.ne) ((abs_sub_comm _ _).trans_le (hh u.edgeAB))
    u.fraction_mem v.entryAngle_mem u.supplement_mem (le_sub_iff_add_le'.mpr t.legal)

end Transit

structure Subdivision (e : FirstExit D X Q) (n : ℕ) where
  cut : Fin (n + 1) → FaceExit D
  first : cut 0 = e.toFaceExit
  last : (cut (Fin.last n)).Y = Q
  transit : ∀ i : Fin n, Transit (cut i.castSucc) (cut i.succ)
  between : ∀ i : Fin n, Wbtw ℝ (cut i.castSucc).Y (cut i.succ).Y (Q : Point)

namespace Subdivision

variable {e : FirstExit D X Q} {n : ℕ} (s : Subdivision e n)

def increase (R : SideReading) (h : S → ℝ) (i : Fin n) : ℝ :=
  (s.cut i.succ).outgoing R h - (s.cut i.succ).incoming R h (s.cut i.castSucc).Y

def hingeDrop (R : SideReading) (h : S → ℝ) (i : Fin n) : ℝ :=
  (s.cut i.castSucc).outgoing R h - (s.cut i.succ).incoming R h (s.cut i.castSucc).Y

private theorem sum_differences (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

theorem sum_lengths :
    ∑ i : Fin n, dist (s.cut i.succ).Y (s.cut i.castSucc).Y = dist (Q : Point) e.Y := by
  let f (j : Fin (n + 1)) := -dist (Q : Point) (s.cut j).Y
  calc
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f
      rw [neg_sub_neg, ← (s.between i).symm.dist_add_dist, add_sub_cancel_left]
    _ = _ := by
      rw [sum_differences]
      unfold f
      rw [s.last, _root_.dist_self, s.first, neg_zero, zero_sub, neg_neg]
      rfl

theorem sum_increases (he : EndpointExact R) (hh : Admissible D h) :
    ∑ i, s.increase R h i =
      h Q - e.toFaceExit.outgoing R h + ∑ i, s.hingeDrop R h i := by
  let f (j : Fin (n + 1)) := (s.cut j).outgoing R h
  calc
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc + s.hingeDrop R h i) :=
      Finset.sum_congr rfl fun i _ => (sub_add_sub_cancel _ _ _).symm
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_differences]
      unfold f
      rw [(s.cut (Fin.last n)).outgoing_eq_label he hh s.last, s.first]

theorem hingeDrop_nonneg (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hh : Admissible D h) (i : Fin n) : 0 ≤ s.hingeDrop R h i :=
  sub_nonneg.mpr ((s.transit i).hinge hr hm hh)

theorem remaining_with_drops (he : EndpointExact R) (hc : TriangleComparison P R)
    (hh : Admissible D h) :
    h Q - e.toFaceExit.outgoing R h + ∑ i, s.hingeDrop R h i ≤ P * dist (Q : Point) e.Y := by
  rw [← s.sum_increases he hh, ← s.sum_lengths, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (s.cut i.succ).comparison hc hh (s.transit i).onEntry

include s in
theorem remainingEstimate (he : EndpointExact R) (hr : OrientationIndependent R)
    (hm : AngularMonotone R) (hc : TriangleComparison P R) (hh : Admissible D h) :
    e.RemainingEstimate P R h :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => s.hingeDrop_nonneg hr hm hh i)).trans
    (s.remaining_with_drops he hc hh)

end Subdivision

theorem FirstExit.RemainingEstimate.terminal_comparison {e : FirstExit D X Q}
    (hrest : e.RemainingEstimate P R h) (he : EndpointExact R)
    (hc : TriangleComparison P R) (hh : Admissible D h) : h Q - h X ≤ P * dist X Q := by
  calc
    _ = h Q - e.toFaceExit.outgoing R h + (e.toFaceExit.outgoing R h - h X) :=
      (sub_add_sub_cancel _ _ _).symm
    _ ≤ P * dist (Q : Point) e.Y + P * dist e.Y (X : Point) :=
      add_le_add hrest (e.toFaceExit.comparison_from_vertex he hc hh)
    _ = _ := by
      rw [← mul_add, e.between.symm.dist_add_dist, _root_.dist_comm (Q : Point)]
      rfl

def HasSubdivisions (D : LegalDelaunay S) : Prop :=
  ∀ X Q : S, Consecutive X Q → ¬ D.graph.Adj X Q →
    ∃ (e : FirstExit D X Q) (n : ℕ), Nonempty (Subdivision e n)

theorem HasSubdivisions.firstExitEstimates (hs : HasSubdivisions D)
    (he : EndpointExact R) (hr : OrientationIndependent R) (hm : AngularMonotone R)
    (hc : TriangleComparison P R) : FirstExitEstimates D P R := by
  intro X Q hXQ hne
  obtain ⟨e, n, ⟨s⟩⟩ := hs X Q hXQ hne
  exact ⟨e, s.remainingEstimate he hr hm hc (admissible_d_D D X)⟩

theorem HasSubdivisions.d_D_le (hs : HasSubdivisions D) (he : EndpointExact R)
    (hr : OrientationIndependent R) (hm : AngularMonotone R) (hc : TriangleComparison P R)
    (hP : 1 ≤ P) (p q : S) : d_D D p q ≤ P * dist p q := by
  refine D.d_D_le_of_consecutive ?_ p q
  intro X Q hXQ
  by_cases hadj : D.graph.Adj X Q
  · rw [d_D_eq_dist_of_adj hadj]
    exact le_mul_of_one_le_left dist_nonneg hP
  obtain ⟨e, hrest⟩ := hs.firstExitEstimates he hr hm hc X Q hXQ hadj
  simpa only [d_D_self, sub_zero] using
    hrest.terminal_comparison he hc (admissible_d_D D X)

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect

open Real Set EuclideanGeometry AffineMap
open scoped RealInnerProductSpace EuclideanSpace

namespace TerminalRefinement

variable {A B X Z : Point} {c : Sphere Point} {t : ℝ}

private theorem balance (hy : lineMap X Z t ∈ line[ℝ, A, B])
    (f : Point →ₗ[ℝ] ℝ) (hf : f (B - A) = 0) :
    (1 - t) * f (X - A) + t * f (Z - A) = 0 := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have he : lineMap (X -ᵥ A) (Z -ᵥ A) t = r • (B -ᵥ A) := by
    rw [← lineMap_vsub_lineMap, lineMap_same, const_apply, ← hr, lineMap_vsub_left]
  simpa only [vsub_eq_sub, lineMap_apply_module, map_add, map_smul, smul_eq_mul, hf, mul_zero]
    using congrArg f he

private theorem power_sub_cos (ha : A ∈ c) (B X : Point) :
    c.power X - cos (∠ A X B) * (dist A X * dist B X) =
      ⟪(A - c.center) + (B - c.center), X - A⟫ := by
  rw [Sphere.power, ← mem_sphere.mp ha, angle, vsub_eq_sub, vsub_eq_sub,
    dist_eq_norm A X, dist_eq_norm B X, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  ring

private theorem sin_mul_dist_eq_area (o : Orientation ℝ Point (Fin 2)) (A B X : Point) :
    sin (∠ A X B) * (dist A X * dist B X) = |o.areaForm (B - A) (X - A)| := by
  rw [angle, vsub_eq_sub, vsub_eq_sub, dist_eq_norm, dist_eq_norm,
    InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sq, ← o.inner_sq_add_areaForm_sq, add_sub_cancel_left,
    Real.sqrt_sq_eq_abs]
  rw [← sub_add_sub_cancel B A X, map_add, o.areaForm_apply_self, add_zero,
    o.areaForm_swap, ← neg_sub X A, map_neg, neg_neg]

private theorem area_balance (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : lineMap X Z t ∈ line[ℝ, A, B]) :
    (1 - t) * (sin (∠ A X B) * (dist A X * dist B X)) =
      t * (sin (∠ A Z B) * (dist A Z * dist B Z)) := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have h := balance hy (o.areaForm (B - A)) (o.areaForm_apply_self _)
  rw [sin_mul_dist_eq_area o, sin_mul_dist_eq_area o]
  simpa only [abs_neg, abs_mul, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2)] using
    congrArg abs (eq_neg_iff_add_eq_zero.mpr h)

theorem sin_angle_add_mul_eq_power (ha : A ∈ c) (hb : B ∈ c)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hy : lineMap X Z t ∈ line[ℝ, A, B]) :
    sin (∠ A X B + ∠ A Z B) * ((1 - t) * (dist A X * dist B X)) =
      sin (∠ A Z B) * ((1 - t) * c.power X + t * c.power Z) := by
  have hb₀ := (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)).mpr hb
  have hperp : innerₗ Point ((A - c.center) + (B - c.center)) (B - A) = 0 := by
    rw [innerₗ_apply_apply, ← power_sub_cos ha, hb₀, _root_.dist_self, mul_zero, mul_zero, sub_zero]
  have hp := balance hy _ hperp
  rw [innerₗ_apply_apply, innerₗ_apply_apply, ← power_sub_cos ha, ← power_sub_cos ha] at hp
  rw [Real.sin_add]
  linear_combination cos (∠ A Z B) * area_balance ht hy - sin (∠ A Z B) * hp

private theorem not_collinear_of_off_line (hab : A ≠ B) (hx : X ∉ line[ℝ, A, B]) :
    ¬ Collinear ℝ ({A, X, B} : Set Point) :=
  fun h => hx (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)

theorem hinge_angles_of_circle (hab : A ≠ B) (hop : line[ℝ, A, B].SOppSide X Z)
    (ha : A ∈ c) (hb : B ∈ c) (hx : c.radius ≤ dist X c.center) (hz : c.radius ≤ dist Z c.center) :
    ∠ A X B + ∠ A Z B ≤ π ∧ (∠ A X B + ∠ A Z B = π ↔ X ∈ c ∧ Z ∈ c) := by
  have hnX := not_collinear_of_off_line hab hop.left_notMem
  have hnZ := not_collinear_of_off_line hab hop.right_notMem
  obtain ⟨Y, hy, hY⟩ := hop.exists_sbtw
  obtain ⟨t, ht, rfl⟩ := hY.mem_image_Ioo
  have h₁ := sub_pos.mpr ht.2
  have hd := mul_pos h₁ (mul_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnX))
    (dist_pos.mpr (ne₂₃_of_not_collinear hnX).symm))
  have hs := sin_pos_of_not_collinear hnZ
  have hr := Sphere.radius_nonneg_of_mem ha
  have hX := mul_nonneg h₁.le ((Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr hx)
  have hZ := mul_nonneg ht.1.le ((Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr hz)
  have hp := sin_angle_add_mul_eq_power ha hb ht hy
  have hsin : 0 ≤ sin (∠ A X B + ∠ A Z B) := by
    rw [← mul_nonneg_iff_left_nonneg_of_pos hd, hp]
    exact mul_nonneg hs.le (add_nonneg hX hZ)
  have hle : ∠ A X B + ∠ A Z B ≤ π := by
    by_contra! hlt
    have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
      (by linarith only [angle_lt_pi_of_not_collinear hnX, angle_lt_pi_of_not_collinear hnZ])
    rw [sin_sub_pi] at hpos
    exact (neg_pos.mp hpos).not_ge hsin
  have heq : ∠ A X B + ∠ A Z B = π ↔ sin (∠ A X B + ∠ A Z B) = 0 := by
    refine ⟨fun h => h.symm ▸ sin_pi, fun h => hle.eq_or_lt.resolve_right fun hlt => ?_⟩
    exact (sin_pos_of_pos_of_lt_pi (add_pos (angle_pos_of_not_collinear hnX)
      (angle_pos_of_not_collinear hnZ)) hlt).ne' h
  refine ⟨hle, ?_⟩
  rw [heq, ← mul_eq_zero_iff_right hd.ne', hp, mul_eq_zero_iff_left hs.ne',
    add_eq_zero_iff_of_nonneg hX hZ, mul_eq_zero_iff_left h₁.ne', mul_eq_zero_iff_left ht.1.ne',
    Sphere.power_eq_zero_iff_mem_sphere hr, Sphere.power_eq_zero_iff_mem_sphere hr]

end TerminalRefinement

variable {S : Finset Point}

namespace LegalDelaunay

open TerminalRefinement

variable (D : LegalDelaunay S) {A B X Z : S}

theorem hinge_angle_le (e : D.graph.Adj A B)
    (hop : line[ℝ, (A : Point), (B : Point)].SOppSide (X : Point) (Z : Point)) :
    ∠ (A : Point) (X : Point) (B : Point) + ∠ (A : Point) (Z : Point) (B : Point) ≤ π := by
  obtain ⟨c, ha, hb, hc⟩ := D.empty_circle e
  exact (hinge_angles_of_circle (Subtype.coe_ne_coe.mpr e.ne) hop ha hb (hc X) (hc Z)).1

end LegalDelaunay

namespace TerminalRefinement

variable {D : LegalDelaunay S} {u v : FaceExit D}

theorem FaceExit.entryAngle_eq_of_shared (shared : s(u.A, u.B) = s(v.A, v.X)) :
    v.entryAngle = ∠ (u.A : Point) (v.B : Point) (u.B : Point) := by
  unfold FaceExit.entryAngle
  rcases Sym2.eq_iff.mp shared with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]
  · rw [← ha, ← hb, angle_comm]

namespace Transit

theorem of_sOppSide (shared : s(u.A, u.B) = s(v.A, v.X))
    (hop : line[ℝ, (u.A : Point), (u.B : Point)].SOppSide (u.X : Point) (v.B : Point)) :
    Transit u v := by
  refine ⟨shared, ?_⟩
  rw [FaceExit.entryAngle_eq_of_shared shared]
  exact D.hinge_angle_le u.edgeAB hop

theorem of_crossing {X Q : S} {t : ℝ} (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (c : Crossing D X Q u.A u.B t) (shared : s(u.A, u.B) = s(v.A, v.X))
    (hX : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point))
    (hQ : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (v.B : Point) (Q : Point)) :
    Transit u v :=
  of_sOppSide shared ((hX.trans_sOppSide (c.transverse h hne).1).trans_sSameSide hQ.symm)

end Transit

end TerminalRefinement

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open AffineMap EuclideanGeometry Set

private theorem exists_side_on_line {A B Y Z Q : Point} (hy : Sbtw ℝ A Y B)
    (hs : line[ℝ, A, B].SSameSide Z Q) :
    ∃ W ∈ line[ℝ, Y, Q], line[ℝ, A, B].SSameSide W Q ∧
      (W = Z ∨ Sbtw ℝ A W Z ∨ Sbtw ℝ B W Z) := by
  have hY := left_mem_affineSpan_pair ℝ Y Q
  have hA : A ∉ line[ℝ, Y, Q] := by
    intro ha
    have hb := AffineSubspace.right_mem_of_wbtw hy.wbtw ha hY hy.left_ne
    apply hs.right_notMem
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hy.left_ne_right]
    exact right_mem_affineSpan_pair _ _ _
  have hop := hy.sOppSide_of_notMem_of_mem hA hY
  have hyq : Y ≠ Q := fun he => hs.right_notMem (he ▸ hy.wbtw.mem_affineSpan)
  have hside {V W : Point} (hv : V ∈ line[ℝ, A, B]) (hw : Sbtw ℝ V W Z) :
      line[ℝ, A, B].SSameSide W Q := by
    obtain ⟨t, ht, rfl⟩ := hw.mem_image_Ioo
    exact (AffineSubspace.sSameSide_lineMap_left hv hs.left_notMem ht.1).trans hs
  by_cases hz : Z ∈ line[ℝ, Y, Q]
  · exact ⟨Z, hz, hs, Or.inl rfl⟩
  rcases sSameSide_or_sOppSide hyq hA hz with haz | haz
  · obtain ⟨W, hw, hbz⟩ := (hop.symm.trans_sSameSide haz).exists_sbtw
    exact ⟨W, hw, hside (right_mem_affineSpan_pair _ _ _) hbz, Or.inr (Or.inr hbz)⟩
  · obtain ⟨W, hw, haw⟩ := haz.exists_sbtw
    exact ⟨W, hw, hside (left_mem_affineSpan_pair _ _ _) haw, Or.inr (Or.inl haw)⟩

variable {S : Finset Point} {D : LegalDelaunay S} {X Q A B Z : S} {Y : Point}

namespace IncidentTriangle

theorem exists_exit (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point)) :
    ∃ W : Point, Wbtw ℝ Y W (Q : Point) ∧ W ≠ Y ∧
      (W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point)) := by
  obtain ⟨W, hw, hs, hmark⟩ := exists_side_on_line hy h.side
  have hY := hy.wbtw.mem_affineSpan
  refine ⟨W, ?_, fun he => hs.left_notMem (he.symm ▸ hY), hmark⟩
  rcases (collinear_insert_of_mem_affineSpan_pair hw).wbtw_or_wbtw_or_wbtw with hb | hb | hb
  · exact (hs.not_wOppSide (hb.wOppSide₁₃ hY)).elim
  · by_cases he : (Q : Point) = W
    · subst W
      exact wbtw_self_right _ _ _
    have hq : Sbtw ℝ Y (Q : Point) W :=
      ⟨hb, fun he => hs.right_notMem (he.symm ▸ hY), he⟩
    obtain ⟨c, hc, hz⟩ := h.onCircle
    have chord {U V P : Point} (hu : U ∈ c) (hv : V ∈ c) (hp : Sbtw ℝ U P V) :
        dist P c.center ≤ c.radius :=
      (hp.wbtw.dist_le_max_dist c.center).trans (max_le (mem_sphere.mp hu).le (mem_sphere.mp hv).le)
    have hdist : dist W c.center ≤ c.radius := by
      rcases hmark with rfl | ha | hb
      · exact (mem_sphere.mp hz).le
      · exact chord hc.left_mem hz ha
      · exact chord hc.right_mem hz hb
    have hdy := chord hc.left_mem hc.right_mem hy
    exact ((hq.dist_lt_max_dist c.center).not_ge
      ((max_le hdy hdist).trans (hc.empty Q))).elim
  · exact hb.symm

theorem eq_of_clear (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (ha : Disjoint (openSegment ℝ Y (Q : Point)) (segment ℝ (A : Point) (Z : Point)))
    (hb : Disjoint (openSegment ℝ Y (Q : Point)) (segment ℝ (B : Point) (Z : Point))) :
    Q = Z := by
  obtain ⟨W, hw, hwy, hmark⟩ := h.exists_exit hy
  have he : W = (Q : Point) := by
    by_contra hne
    have hm : W ∈ openSegment ℝ Y (Q : Point) := by
      rw [openSegment_eq_image_lineMap]
      exact (show Sbtw ℝ Y W (Q : Point) from ⟨hw, hwy, hne⟩).mem_image_Ioo
    rcases hmark with rfl | h₁ | h₂
    · exact disjoint_left.mp ha hm (right_mem_segment _ _ _)
    · exact disjoint_left.mp ha hm h₁.wbtw.mem_segment
    · exact disjoint_left.mp hb hm h₂.wbtw.mem_segment
  subst W
  rcases hmark with he | h₁ | h₂
  · exact Subtype.ext he
  · exact ((D.clear h.edgeAZ).2 Q h₁).elim
  · exact ((D.clear h.edgeBZ).2 Q h₂).elim

end IncidentTriangle

namespace Crossing

variable {t : ℝ} (cut : Crossing D X Q A B t)
include cut

theorem first_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hclear : ∀ ⦃C E : S⦄, D.graph.Adj C E →
      Disjoint (openSegment ℝ (X : Point) (lineMap (X : Point) (Q : Point) t))
        (segment ℝ (C : Point) (E : Point))) :
    IncidentTriangle D A B X X := by
  obtain ⟨Z, hz, _⟩ := (cut.incidentTriangles h hne).1
  have he := hz.eq_of_clear cut.onEdge
    (by rw [openSegment_symm]; exact hclear hz.edgeAZ)
    (by rw [openSegment_symm]; exact hclear hz.edgeBZ)
  subst Z
  exact hz

theorem last_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hclear : ∀ ⦃C E : S⦄, D.graph.Adj C E →
      Disjoint (openSegment ℝ (lineMap (X : Point) (Q : Point) t) (Q : Point))
        (segment ℝ (C : Point) (E : Point))) :
    IncidentTriangle D A B Q Q := by
  obtain ⟨Z, hz, _⟩ := (cut.incidentTriangles h hne).2
  have he := hz.eq_of_clear cut.onEdge (hclear hz.edgeAZ) (hclear hz.edgeBZ)
  subst Z
  exact hz

def firstExit (hx : IncidentTriangle D A B X X) : FirstExit D X Q :=
  ⟨A, B, lineMap (X : Point) (Q : Point) t, hx.edgeAZ.symm, cut.edge, hx.edgeBZ.symm,
    cut.onEdge.wbtw.mem_segment, cut.onQuery.wbtw⟩

end Crossing

namespace OrderedCuts

variable {n : ℕ} (s : OrderedCuts D X Q n)

theorem exists_firstExit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ e : FirstExit D X Q, e.Y = s.point 0 ∧ Crossing D X Q e.A e.B (s.fraction 0) ∧
      IncidentTriangle D e.A e.B X X := by
  obtain ⟨A, B, cut⟩ := (mem_crossingFractions_iff h).mp s.first.1
  have hx := cut.first_triangle h hne (fun _ _ e => s.first_clear e)
  exact ⟨cut.firstExit hx, rfl, cut, hx⟩

theorem last_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    {i : Fin n} (hi : i.succ = Fin.last n) (cut : Crossing D X Q A B (s.fraction i.castSucc)) :
    IncidentTriangle D A B Q Q := by
  apply cut.last_triangle h hne
  intro C E e
  have hd := s.clear i e
  rw [hi, s.point_last] at hd
  exact hd

theorem exists_last_transit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    {i : Fin n} (hi : i.succ = Fin.last n) {u : FaceExit D}
    (cut : Crossing D X Q u.A u.B (s.fraction i.castSucc))
    (hx : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point)) :
    ∃ v : FaceExit D, v.Y = s.point i.succ ∧ v.B = Q ∧ Transit u v := by
  have hq := s.last_triangle h hne hi cut
  let v : FaceExit D := ⟨u.B, u.A, Q, Q, cut.edge.symm, hq.edgeAZ, hq.edgeBZ,
    right_mem_segment _ _ _⟩
  refine ⟨v, ?_, rfl, Transit.of_crossing h hne cut rfl hx hq.side⟩
  rw [hi, s.point_last]

end OrderedCuts

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect

open AffineMap EuclideanGeometry Set
open scoped RealInnerProductSpace

variable {S : Finset Point} {c d : Sphere Point} {P : Point}

private theorem linear_eq_zero_of_interior {T : Set Point} (f : Point →ᵃ[ℝ] ℝ)
    (hn : ∀ X ∈ T, 0 ≤ f X) (hp : P ∈ interior T) (hz : f P ≤ 0) : f.linear = 0 := by
  by_contra hne
  have ho : IsOpenMap f := isOpenMap_linear_iff.mp
    (f.linear.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr hne))
  have h : f P ∈ interior (Ici 0) := ho.mapsTo_interior (show MapsTo f T (Ici 0) from hn) hp
  rw [interior_Ici] at h
  exact hz.not_gt h

open TerminalRefinement

namespace EmptyCircle

theorem power_le_on_cellHull (hd : EmptyCircle S d) (hr : 0 ≤ d.radius)
    (hp : P ∈ cellHull S c) : c.power P ≤ d.power P := by
  have h : cellHull S c ⊆ powerDifference d c ⁻¹' Ici 0 := by
    refine convexHull_min ?_ ((convex_Ici _).affine_preimage _)
    rintro X ⟨hx, hx'⟩
    change 0 ≤ d.power X - c.power X
    rw [(Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem hx')).mpr hx', sub_zero]
    exact (Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr (hd ⟨X, hx⟩)
  exact sub_nonneg.mp (h hp)

theorem eq_of_mem_interior_cellHull (hc : EmptyCircle S c) (hd : EmptyCircle S d)
    (hp : P ∈ interior (cellHull S c)) (hp' : P ∈ cellHull S d) : c = d := by
  have hr := dist_nonneg.trans (Metric.mem_closedBall.mp
    (cellHull_subset_closedBall S c (interior_subset hp)))
  have hr' := dist_nonneg.trans (Metric.mem_closedBall.mp (cellHull_subset_closedBall S d hp'))
  have he := le_antisymm (hd.power_le_on_cellHull hr' (interior_subset hp))
    (hc.power_le_on_cellHull hr hp')
  have hlin := linear_eq_zero_of_interior (powerDifference d c)
    (fun _ hx => sub_nonneg.mpr (hd.power_le_on_cellHull hr' hx)) hp (sub_nonpos.mpr he.ge)
  have hcenter : c.center = d.center := by
    have h := LinearMap.congr_fun hlin (c.center - d.center)
    change (2 : ℝ) * ⟪c.center - d.center, c.center - d.center⟫ = 0 at h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero))
  rw [Sphere.power, Sphere.power, hcenter, sub_right_inj] at he
  exact Sphere.ext hcenter ((sq_eq_sq₀ hr hr').mp he)

end EmptyCircle

variable {D : LegalDelaunay S} {A B Q Z U V : S}

theorem LegalDelaunay.mem_of_edge_inter_interior_cellHull (D : LegalDelaunay S)
    (hc : EmptyCircle S c) (e : D.graph.Adj U V) (hp : P ∈ interior (cellHull S c))
    (he : P ∈ segment ℝ (U : Point) (V : Point)) : (U : Point) ∈ c ∧ (V : Point) ∈ c := by
  obtain ⟨d, hu, hv, hd⟩ := D.empty_circle e
  have hp' : P ∈ cellHull S d := (convex_convexHull ℝ _).segment_subset
    ((hd.mem_cellHull_iff U).mpr hu) ((hd.mem_cellHull_iff V).mpr hv) he
  rw [hc.eq_of_mem_interior_cellHull hd hp hp']
  exact ⟨hu, hv⟩

namespace TerminalRefinement.IncidentTriangle

theorem convexHull_subset_cellHull (h : IncidentTriangle D A B Q Z)
    (hc : IncidentCircle A B Q c) :
    convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point) ⊆ cellHull S c := by
  apply convexHull_mono
  exact insert_subset ⟨A.property, hc.left_mem⟩ (insert_subset ⟨B.property, hc.right_mem⟩
    (singleton_subset_iff.mpr ⟨Z.property, h.mem hc⟩))

private theorem exists_normal (h : IncidentTriangle D A B Q Z)
    (hc : IncidentCircle A B Q c) (e : D.graph.Adj U V)
    (hu : (U : Point) ∈ c) (hv : (V : Point) ∈ c) :
    ∃ n : Point, n ≠ 0 ∧ ⟪n, (V : Point) - U⟫ = 0 ∧
      ∀ X ∈ ({↑A, ↑B, ↑Z} : Set Point), 0 ≤ ⟪n, X - U⟫ := by
  have hoff : ∃ C ∈ ({A, B, Z} : Set S), (C : Point) ∉ line[ℝ, (U : Point), (V : Point)] := by
    by_contra! hall
    simp only [forall_mem_insert, Set.mem_singleton_iff, forall_eq] at hall
    apply h.side.left_notMem
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hall.1 hall.2.1
      (Subtype.coe_ne_coe.mpr h.edgeAB.ne)]
    exact hall.2.2
  obtain ⟨C, hC, ho⟩ := hoff
  have huv := Subtype.coe_ne_coe.mpr e.ne
  obtain ⟨n, hn, hp⟩ := exists_normal_toward huv ho
  have hne : n ≠ 0 := fun he => by simp [he] at hp
  have hmem : ∀ X ∈ ({A, B, Z} : Set S), (X : Point) ∈ c := by
    simp [hc.left_mem, hc.right_mem, h.mem hc]
  have hedges : ({A, B, Z} : Set S).Pairwise D.graph.Adj := by
    have : Std.Symm D.graph.Adj := D.graph.symm
    simp [pairwise_insert_of_symm, h.edgeAB, h.edgeAZ, h.edgeBZ]
  have hheight (X : S) (hx : X ∈ ({A, B, Z} : Set S)) : 0 ≤ ⟪n, (X : Point) - U⟫ := by
    by_cases hx' : (X : Point) ∈ line[ℝ, (U : Point), (V : Point)]
    · exact ((inner_sub_eq_zero_iff_mem_line huv hne hn).mpr hx').ge
    rcases eq_or_ne X C with rfl | hxc
    · exact hp.le
    have hs := D.sSameSide_of_cell_edges e (hedges hx hC hxc) hc.empty hu hv
      (hmem X hx) (hmem C hC) hx' ho
    exact ((sSameSide_iff_inner_pos huv hn hp).mp hs).le
  refine ⟨n, hne, hn, ?_⟩
  simp only [forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  exact ⟨hheight A (by simp), hheight B (by simp), hheight Z (by simp)⟩

theorem notMem_line_of_cell_edge (h : IncidentTriangle D A B Q Z)
    (hc : IncidentCircle A B Q c) (e : D.graph.Adj U V)
    (hu : (U : Point) ∈ c) (hv : (V : Point) ∈ c)
    (hp : P ∈ interior (convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point))) :
    P ∉ line[ℝ, (U : Point), (V : Point)] := by
  obtain ⟨n, hne, hn, hheight⟩ := h.exists_normal hc e hu hv
  let f : Point →ᵃ[ℝ] ℝ := AffineMap.mk' (fun X => ⟪n, X - U⟫) (innerₗ Point n)
    (U : Point) (by intro X; simp)
  have hsub : convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point) ⊆ f ⁻¹' Ici 0 :=
    convexHull_min (fun X hx => hheight X hx) ((convex_Ici _).affine_preimage f)
  intro hline
  have hz := (inner_sub_eq_zero_iff_mem_line (Subtype.coe_ne_coe.mpr e.ne) hne hn).mpr hline
  have hlin := linear_eq_zero_of_interior f (fun _ hx => hsub hx) hp hz.le
  exact hne (inner_self_eq_zero.mp (show ⟪n, n⟫ = 0 from LinearMap.congr_fun hlin n))

theorem interior_disjoint_edge (h : IncidentTriangle D A B Q Z) (e : D.graph.Adj U V) :
    Disjoint (interior (convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point)))
      (segment ℝ (U : Point) (V : Point)) := by
  obtain ⟨c, hc, _⟩ := h.onCircle
  refine disjoint_left.mpr fun P hp he => ?_
  obtain ⟨hu, hv⟩ := D.mem_of_edge_inter_interior_cellHull hc.empty e
    (interior_mono (h.convexHull_subset_cellHull hc) hp) he
  exact h.notMem_line_of_cell_edge hc e hu hv hp (mem_segment_iff_wbtw.mp he).mem_affineSpan

variable {Y W : Point}

private theorem openSegment_subset_interior_basis (b : AffineBasis (Fin 3) ℝ Point)
    (hy : Sbtw ℝ (b 0) Y (b 1))
    (hw : W = b 2 ∨ Sbtw ℝ (b 0) W (b 2) ∨ Sbtw ℝ (b 1) W (b 2)) :
    openSegment ℝ Y W ⊆ interior (convexHull ℝ (range b)) := by
  have hY : 0 < b.coord 0 Y ∧ 0 < b.coord 1 Y ∧ b.coord 2 Y = 0 := by
    obtain ⟨r, hr, rfl⟩ := hy.mem_image_Ioo
    simp [apply_lineMap, lineMap_apply_ring, b.coord_apply, hr.1, hr.2]
  have hW : 0 ≤ b.coord 0 W ∧ 0 ≤ b.coord 1 W ∧ 0 < b.coord 2 W := by
    rcases hw with rfl | hw | hw
    · simp [b.coord_apply]
    all_goals
      obtain ⟨r, hr, rfl⟩ := hw.mem_image_Ioo
      simp [apply_lineMap, lineMap_apply_ring, b.coord_apply, hr.1, hr.2.le]
  rw [b.interior_convexHull, openSegment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩ i
  rw [apply_lineMap, lineMap_apply_ring]
  have ht' := sub_pos.mpr ht.2
  fin_cases i
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' hY.1) (mul_nonneg ht.1.le hW.1)
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' hY.2.1) (mul_nonneg ht.1.le hW.2.1)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht'.le hY.2.2.ge) (mul_pos ht.1 hW.2.2)

theorem openSegment_subset_interior (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (hw : W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point)) :
    openSegment ℝ Y W ⊆ interior (convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point)) := by
  have hi := affineIndependent_iff_not_collinear_set.mpr
    (D.not_collinear_of_triangle h.edgeAB h.edgeBZ h.edgeAZ)
  let b : AffineBasis (Fin 3) ℝ Point := ⟨![(A : Point), B, Z], hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Point])⟩
  have hb : range b = ({↑A, ↑B, ↑Z} : Set Point) := by
    change range ![(A : Point), B, Z] = _
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
  rw [← hb]
  exact openSegment_subset_interior_basis b hy hw

theorem exit_clear (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (hw : W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point))
    (e : D.graph.Adj U V) :
    Disjoint (openSegment ℝ Y W) (segment ℝ (U : Point) (V : Point)) :=
  (h.interior_disjoint_edge e).mono_left (h.openSegment_subset_interior hy hw)

end TerminalRefinement.IncidentTriangle

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open AffineMap Set

variable {S : Finset Point} {D : LegalDelaunay S} {X Q A B Z : S} {n : ℕ}

namespace OrderedCuts

variable (s : OrderedCuts D X Q n) {i j : Fin n}

theorem point_onQuery (h : Consecutive X Q) (i : Fin n) :
    Sbtw ℝ (X : Point) (s.point i.castSucc) (Q : Point) :=
  sbtw_lineMap_iff.mpr ⟨Subtype.coe_ne_coe.mpr h.1, (s.mem i).1⟩

theorem sbtw_before (h : Consecutive X Q) (i : Fin n) :
    Sbtw ℝ (X : Point) (s.point i.castSucc) (s.point i.succ) := by
  have hy := s.point_onQuery h i
  exact ⟨hy.wbtw.trans_right_left (s.between i), hy.ne_left,
    (s.point_injective h).ne Fin.castSucc_lt_succ.ne⟩

theorem exit_eq_point_succ (h : Consecutive X Q) (hij : i.succ = j.castSucc)
    (cut : Crossing D X Q A B (s.fraction i.castSucc)) (hz : IncidentTriangle D A B Q Z)
    {W : Point} (hw : Wbtw ℝ (s.point i.castSucc) W (Q : Point))
    (hwy : W ≠ s.point i.castSucc)
    (hm : W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point)) :
    W = s.point i.succ := by
  have hray := hw.sameRay_vsub_left.trans (s.between i).sameRay_vsub_left.symm
    (fun he => (cut.onQuery.right_ne (vsub_eq_zero_iff_eq.mp he)).elim)
  by_contra hne
  rcases wbtw_total_of_sameRay_vsub_left hray with hearly | hlate
  · have hw' : Sbtw ℝ (s.point i.castSucc) W (s.point i.succ) := ⟨hearly, hwy, hne⟩
    have hmem : W ∈ openSegment ℝ (s.point i.castSucc) (s.point i.succ) := by
      rw [openSegment_eq_image_lineMap]
      exact hw'.mem_image_Ioo
    rcases hm with rfl | ha | hb
    · exact disjoint_left.mp (s.clear i hz.edgeAZ) hmem (right_mem_segment _ _ _)
    · exact disjoint_left.mp (s.clear i hz.edgeAZ) hmem ha.wbtw.mem_segment
    · exact disjoint_left.mp (s.clear i hz.edgeBZ) hmem hb.wbtw.mem_segment
  · have hs : Sbtw ℝ (s.point i.castSucc) (s.point i.succ) W :=
      ⟨hlate, (s.sbtw_before h i).right_ne, Ne.symm hne⟩
    obtain ⟨C, E, e, he⟩ := (s.mem j).2
    have hd := hz.exit_clear cut.onEdge hm e
    rw [openSegment_eq_image_lineMap] at hd
    apply disjoint_left.mp hd hs.mem_image_Ioo
    rw [hij]
    exact he

theorem next_side (h : Consecutive X Q) (hij : i.succ = j.castSucc)
    (cut : Crossing D X Q A B (s.fraction i.castSucc)) (hz : IncidentTriangle D A B Q Z) :
    Sbtw ℝ (A : Point) (s.point i.succ) (Z : Point) ∨
      Sbtw ℝ (B : Point) (s.point i.succ) (Z : Point) := by
  obtain ⟨W, hw, hwy, hm⟩ := hz.exists_exit cut.onEdge
  have he := s.exit_eq_point_succ h hij cut hz hw hwy hm
  subst W
  refine hm.resolve_left fun he => h.2 Z ?_
  rw [← he, hij]
  exact s.point_onQuery h j

end OrderedCuts

theorem Crossing.source_side {t : ℝ} (d : Crossing D X Q A Z t)
    (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) {Y : Point}
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (hbefore : Sbtw ℝ (X : Point) Y (lineMap (X : Point) (Q : Point) t)) :
    line[ℝ, (A : Point), (Z : Point)].SSameSide (B : Point) (X : Point) := by
  have hx := (d.transverse h hne).1.left_notMem
  have he := affineSpan_pair_eq_of_right_mem_of_ne d.onEdge.wbtw.mem_affineSpan d.onEdge.ne_left
  rw [← he] at hx ⊢
  exact sSameSide_of_crossing hx hy hbefore.symm

theorem IncidentTriangle.at_exit (hz : IncidentTriangle D A B Q Z)
    (hs : line[ℝ, (A : Point), (Z : Point)].SSameSide (B : Point) (X : Point)) :
    IncidentTriangle D A Z X B := by
  obtain ⟨c, hc, hz'⟩ := hz.onCircle
  exact ⟨hz.edgeAZ, hz.edgeAB, hz.edgeBZ.symm, hs, c,
    ⟨hz.edgeAZ.ne, hc.left_mem, hz', hc.empty, B, hc.right_mem, hs⟩, hc.right_mem⟩

def Crossing.faceExit {t : ℝ} (d : Crossing D X Q A B t) (hz : IncidentTriangle D A B X Z) :
    FaceExit D :=
  ⟨Z, A, B, lineMap (X : Point) (Q : Point) t, hz.edgeAZ.symm, d.edge, hz.edgeBZ.symm,
    d.onEdge.wbtw.mem_segment⟩

namespace OrderedCuts

variable (s : OrderedCuts D X Q n) {i j : Fin n}

theorem next_crossing (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hij : i.succ = j.castSucc) (cut : Crossing D X Q A B (s.fraction i.castSucc))
    (hz : IncidentTriangle D A B Q Z) :
    (Crossing D X Q A Z (s.fraction j.castSucc) ∧ IncidentTriangle D A Z X B) ∨
      (Crossing D X Q B Z (s.fraction j.castSucc) ∧ IncidentTriangle D B Z X A) := by
  have hbefore := s.sbtw_before h i
  have hside := s.next_side h hij cut hz
  rw [hij] at hbefore hside
  rcases hside with ha | hb
  · have d : Crossing D X Q A Z (s.fraction j.castSucc) := ⟨hz.edgeAZ, s.point_onQuery h j, ha⟩
    exact Or.inl ⟨d, hz.at_exit (d.source_side h hne cut.onEdge hbefore)⟩
  · have d : Crossing D X Q B Z (s.fraction j.castSucc) := ⟨hz.edgeBZ, s.point_onQuery h j, hb⟩
    exact Or.inr ⟨d, hz.swap.at_exit (d.source_side h hne cut.onEdge.symm hbefore)⟩

theorem exists_next_transit_of_triangle (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hij : i.succ = j.castSucc) {u : FaceExit D}
    (cut : Crossing D X Q u.A u.B (s.fraction i.castSucc))
    (hx : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point))
    (hz : IncidentTriangle D u.A u.B Q Z) :
    ∃ v : FaceExit D, v.Y = s.point i.succ ∧ v.B = Z ∧ Transit u v ∧
      Crossing D X Q v.A v.B (s.fraction j.castSucc) ∧
      IncidentTriangle D v.A v.B X v.X := by
  rcases s.next_crossing h hne hij cut hz with ⟨d, hb⟩ | ⟨d, ha⟩
  · exact ⟨d.faceExit hb, congrArg s.point hij.symm, rfl,
      Transit.of_crossing h hne cut rfl hx hz.side, d, hb⟩
  · exact ⟨d.faceExit ha, congrArg s.point hij.symm, rfl,
      Transit.of_crossing h hne cut Sym2.eq_swap hx hz.side, d, ha⟩

theorem exists_next_transit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hij : i.succ = j.castSucc) {u : FaceExit D}
    (cut : Crossing D X Q u.A u.B (s.fraction i.castSucc))
    (hx : line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point)) :
    ∃ v : FaceExit D, v.Y = s.point i.succ ∧ Transit u v ∧
      Crossing D X Q v.A v.B (s.fraction j.castSucc) ∧
      line[ℝ, (v.A : Point), (v.B : Point)].SSameSide (v.X : Point) (X : Point) := by
  obtain ⟨Z, hz, _⟩ := (cut.incidentTriangles h hne).2
  obtain ⟨v, hv, _, tr, d, hvx⟩ := s.exists_next_transit_of_triangle h hne hij cut hx hz
  exact ⟨v, hv, tr, d, hvx.side⟩

end OrderedCuts

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect

variable {S : Finset Point}

namespace TerminalRefinement.OrderedCuts

variable {D : LegalDelaunay S} {X Q : S} {n : ℕ} (s : OrderedCuts D X Q n)

structure IsExit (k : Fin (n + 1)) (u : FaceExit D) : Prop where
  mark : u.Y = s.point k
  crossing : k ≠ Fin.last n → Crossing D X Q u.A u.B (s.fraction k) ∧
    line[ℝ, (u.A : Point), (u.B : Point)].SSameSide (u.X : Point) (X : Point)
  terminal : k = Fin.last n → u.B = Q

theorem exists_transit (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    {i : Fin n} {u : FaceExit D} (hu : s.IsExit i.castSucc u) :
    ∃ v : FaceExit D, s.IsExit i.succ v ∧ Transit u v := by
  obtain ⟨cut, hx⟩ := hu.crossing i.castSucc_ne_last
  rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hij⟩ | hi
  · obtain ⟨v, hv, tr, d, hx'⟩ := s.exists_next_transit h hne hij (u := u) cut hx
    rw [← hij] at d
    exact ⟨v, ⟨hv, fun _ => ⟨d, hx'⟩,
      fun he => (j.castSucc_ne_last (hij.symm.trans he)).elim⟩, tr⟩
  · obtain ⟨v, hv, hq, tr⟩ := s.exists_last_transit h hne hi (u := u) cut hx
    exact ⟨v, ⟨hv, fun hne => (hne hi).elim, fun _ => hq⟩, tr⟩

theorem exists_subdivision_with_crossings (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (e : FirstExit D X Q) (a : Subdivision e n), ∀ k, s.IsExit k (a.cut k) := by
  obtain ⟨e, he, cut, hx⟩ := s.exists_firstExit h hne
  let Exit (k : Fin (n + 1)) := {u : FaceExit D // s.IsExit k u}
  have hzero : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.castSucc_ne_last ⟨0, s.pos⟩
  let start : Exit 0 := ⟨e.toFaceExit, he, fun _ => ⟨cut, hx.side⟩, fun eq => (hzero eq).elim⟩
  have step (i : Fin n) (u : Exit i.castSucc) : ∃ v : Exit i.succ, Transit u.val v.val := by
    obtain ⟨v, hv, tr⟩ := s.exists_transit h hne u.property
    exact ⟨⟨v, hv⟩, tr⟩
  choose next hnext using step
  let f (k : Fin (n + 1)) : Exit k := Fin.induction (motive := Exit) start next k
  have tr (i : Fin n) : Transit (f i.castSucc).val (f i.succ).val := by
    unfold f
    rw [Fin.induction_succ]
    exact hnext i _
  have mark (k : Fin (n + 1)) := (f k).property.mark
  refine ⟨e, ⟨fun k => (f k).val, rfl, (mark _).trans s.point_last, tr, ?_⟩,
    fun k => (f k).property⟩
  intro i
  rw [mark, mark]
  exact s.between i

theorem exists_subdivision (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (e : FirstExit D X Q) (a : Subdivision e n), ∀ k, (a.cut k).Y = s.point k := by
  obtain ⟨e, a, ha⟩ := s.exists_subdivision_with_crossings h hne
  exact ⟨e, a, fun k => (ha k).mark⟩

end TerminalRefinement.OrderedCuts

namespace LegalDelaunay

open TerminalRefinement

variable (D : LegalDelaunay S) {P U : ℝ} {R : SideReading}

theorem hasSubdivisions : HasSubdivisions D := by
  intro X Q h hne
  obtain ⟨n, ⟨s⟩⟩ := exists_orderedCuts h hne
  obtain ⟨e, a, _⟩ := s.exists_subdivision h hne
  exact ⟨e, n, ⟨a⟩⟩

variable (he : EndpointExact R) (hr : OrientationIndependent R) (hm : AngularMonotone R)
  (hc : TriangleComparison P R)
include he hr hm hc

theorem d_D_le_of_reading (hP : 1 ≤ P) (p q : S) : d_D D p q ≤ P * dist p q :=
  D.hasSubdivisions.d_D_le he hr hm hc hP p q

end LegalDelaunay

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set

def readingAngle (t : ℝ) : ℝ :=
  if t = 1 then π else 2 * arctan (t / (1 - t))

def readingParam (φ : ℝ) : ℝ :=
  sin (φ / 2) / (sin (φ / 2) + cos (φ / 2))

@[simp] theorem readingAngle_zero : readingAngle 0 = 0 := by simp [readingAngle]

@[simp] theorem readingAngle_one : readingAngle 1 = π := by simp [readingAngle]

@[simp] theorem readingParam_zero : readingParam 0 = 0 := by simp [readingParam]

@[simp] theorem readingParam_pi : readingParam π = 1 := by simp [readingParam]

variable {t φ : ℝ}

theorem readingAngle_of_lt_one (ht : t < 1) :
    readingAngle t = 2 * arctan (t / (1 - t)) :=
  if_neg ht.ne

theorem strictMonoOn_readingAngle : StrictMonoOn readingAngle (Icc 0 1) := by
  intro s _ t ht h
  have hs := h.trans_le ht.2
  rw [readingAngle_of_lt_one hs]
  rcases ht.2.eq_or_lt with rfl | ht'
  · rw [readingAngle_one]
    linarith only [arctan_lt_pi_div_two (s / (1 - s))]
  rw [readingAngle_of_lt_one ht', mul_lt_mul_iff_right₀ two_pos, arctan_lt_arctan_iff,
    div_lt_div_iff₀ (sub_pos.mpr hs) (sub_pos.mpr ht')]
  linarith only [h]

private theorem half_mem (hφ : φ ∈ Ico 0 π) : φ / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le (div_nonneg hφ.1 zero_le_two),
    div_lt_div_of_pos_right hφ.2 two_pos⟩

private theorem one_le_half_sum (hφ : φ ∈ Icc 0 π) : 1 ≤ sin (φ / 2) + cos (φ / 2) := by
  have h := div_nonneg hφ.1 zero_le_two
  have hs := sin_nonneg_of_nonneg_of_le_pi h ((half_le_self hφ.1).trans hφ.2)
  have hc := cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h, div_le_div_of_nonneg_right hφ.2 zero_le_two⟩
  apply (one_le_sq_iff₀ (add_nonneg hs hc)).mp
  linarith only [sin_sq_add_cos_sq (φ / 2), mul_nonneg hs hc]

private theorem half_sum_pos (hφ : φ ∈ Icc 0 π) : 0 < sin (φ / 2) + cos (φ / 2) :=
  zero_lt_one.trans_le (one_le_half_sum hφ)

theorem readingParam_sub {ψ : ℝ} (hφ : φ ∈ Icc 0 π) (hψ : ψ ∈ Icc 0 π) :
    readingParam ψ - readingParam φ = sin ((ψ - φ) / 2) /
      ((sin (ψ / 2) + cos (ψ / 2)) * (sin (φ / 2) + cos (φ / 2))) := by
  rw [sub_div, sin_sub, readingParam, readingParam,
    div_sub_div _ _ (half_sum_pos hψ).ne' (half_sum_pos hφ).ne',
    mul_add, add_mul, add_sub_add_left_eq_sub]

theorem strictMonoOn_readingParam : StrictMonoOn readingParam (Icc 0 π) := by
  intro φ hφ ψ hψ h
  rw [← sub_pos, readingParam_sub hφ hψ]
  refine div_pos ?_ (mul_pos (half_sum_pos hψ) (half_sum_pos hφ))
  exact sin_pos_of_pos_of_lt_pi (half_pos (sub_pos.mpr h))
    (by linarith only [hφ.1, hψ.2, pi_pos])

theorem readingParam_sub_mem {ψ : ℝ} (hφ : φ ∈ Icc 0 π) (hψ : ψ ∈ Icc 0 π) (h : φ ≤ ψ) :
    readingParam ψ - readingParam φ ∈ Icc 0 ((ψ - φ) / 2) := by
  refine ⟨sub_nonneg.mpr (strictMonoOn_readingParam.monotoneOn hφ hψ h), ?_⟩
  have hd := one_le_mul_of_one_le_of_one_le (one_le_half_sum hψ) (one_le_half_sum hφ)
  have hn := div_nonneg (sub_nonneg.mpr h) zero_le_two
  rw [readingParam_sub hφ hψ]
  exact (div_le_div_of_nonneg_right (sin_le hn) (zero_le_one.trans hd)).trans (div_le_self hn hd)

theorem readingAngle_readingParam (hφ : φ ∈ Icc 0 π) : readingAngle (readingParam φ) = φ := by
  rcases hφ.2.eq_or_lt with rfl | h
  · simp
  have ht : readingParam φ < 1 := by
    rw [← readingParam_pi]
    exact strictMonoOn_readingParam hφ (right_mem_Icc.mpr pi_pos.le) h
  have hd := (half_sum_pos hφ).ne'
  have hh := half_mem ⟨hφ.1, h⟩
  rw [readingAngle_of_lt_one ht, readingParam, one_sub_div hd, add_sub_cancel_left,
    div_div_div_cancel_right₀ hd, ← tan_eq_sin_div_cos, arctan_tan hh.1 hh.2,
    mul_div_cancel₀ _ two_ne_zero]

theorem readingParam_readingAngle (ht : t ∈ Icc 0 1) : readingParam (readingAngle t) = t := by
  have hφ : readingAngle t ∈ Icc 0 π := by
    simpa using strictMonoOn_readingAngle.monotoneOn.mapsTo_Icc ht
  have hu : readingParam (readingAngle t) ∈ Icc 0 1 := by
    simpa using strictMonoOn_readingParam.monotoneOn.mapsTo_Icc hφ
  exact strictMonoOn_readingAngle.injOn hu ht (readingAngle_readingParam hφ)

theorem invOn_readingParam : InvOn readingParam readingAngle (Icc 0 1) (Icc 0 π) :=
  ⟨fun _ ht => readingParam_readingAngle ht, fun _ hφ => readingAngle_readingParam hφ⟩

theorem mapsTo_readingParam : MapsTo readingParam (Ioo 0 π) (Ioo 0 1) := by
  simpa using strictMonoOn_readingParam.mapsTo_Ioo

theorem bijOn_readingAngle : BijOn readingAngle (Ioo 0 1) (Ioo 0 π) :=
  (invOn_readingParam.mono Ioo_subset_Icc_self Ioo_subset_Icc_self).bijOn
    (by simpa using strictMonoOn_readingAngle.mapsTo_Ioo) mapsTo_readingParam

def readSide (f : ℝ → ℝ → ℝ → ℝ) : SideReading :=
  ofNormalized (fun φ => f (readingParam φ))

variable {f : ℝ → ℝ → ℝ → ℝ}

structure ReadingLaws (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  endpoints : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, f t k 0 = 0 ∧ f t k 1 = k
  reversal : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    f t k z = k + f t (-k) (1 - z)
  monotone : ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    MonotoneOn (fun t => f t k z) (Ioo 0 1)

namespace ReadingLaws

variable (hf : ReadingLaws f)
include hf

theorem endpointExact : EndpointExact (readSide f) :=
  endpointExact_ofNormalized fun _ hφ => hf.endpoints _ (mapsTo_readingParam hφ)

theorem orientationIndependent : OrientationIndependent (readSide f) :=
  orientationIndependent_ofNormalized fun _ hφ => hf.reversal _ (mapsTo_readingParam hφ)

theorem angularMonotone : AngularMonotone (readSide f) :=
  angularMonotone_ofNormalized fun k hk z hz =>
    (hf.monotone k hk z hz).comp (strictMonoOn_readingParam.monotoneOn.mono Ioo_subset_Icc_self)
      mapsTo_readingParam

variable {P U : ℝ} (hc : TriangleComparison P (readSide f)) {S : Finset Point}
include hc

theorem d_D_le (hP : 1 ≤ P) (D : LegalDelaunay S) (p q : S) :
    d_D D p q ≤ P * dist p q :=
  D.d_D_le_of_reading hf.endpointExact hf.orientationIndependent hf.angularMonotone hc hP p q

end ReadingLaws

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Set MeasureTheory

def ReadingLocallyLipschitz (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (fun p => f p.1 p.2.1 p.2.2)

def AngularDerivNonnegAE (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ p : ℝ × ℝ × ℝ ∂volume.restrict (Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1),
    0 ≤ deriv (fun t => f t p.2.1 p.2.2) p.1

variable {f : ℝ → ℝ → ℝ → ℝ}

theorem AngularDerivNonnegAE.slices (hd : AngularDerivNonnegAE f) :
    ∀ᵐ q : ℝ × ℝ ∂volume.restrict (Ioo (-1) 1 ×ˢ Ioo 0 1),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ deriv (fun u => f u q.1 q.2) t := by
  rw [AngularDerivNonnegAE, Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict] at hd
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd)

namespace ReadingLocallyLipschitz

variable (hf : ReadingLocallyLipschitz f) {a b k z : ℝ}
include hf

theorem lipschitzOn_strip (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ∃ K, LipschitzOnWith K (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (uIcc a b ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.prod (isCompact_Icc.prod isCompact_Icc))
    (LocallyLipschitzOn.mono hf (prod_mono_left (ordConnected_Ioo.uIcc_subset ha hb)))

theorem absolutelyContinuousOnInterval (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    AbsolutelyContinuousOnInterval (fun t => f t k z) a b := by
  obtain ⟨K, hK⟩ := hf.lipschitzOn_strip ha hb
  have hm : MapsTo (fun t => (t, k, z)) (uIcc a b) (uIcc a b ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) :=
    fun _ ht => ⟨ht, hk, hz⟩
  have h := hK.comp (LipschitzWith.prodMk_right (k, z)).lipschitzOnWith hm
  exact h.absolutelyContinuousOnInterval

theorem integral_angularDeriv_eq_sub (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    ∫ t in a..b, deriv (fun u => f u k z) t = f b k z - f a k z :=
  (hf.absolutelyContinuousOnInterval ha hb hk hz).integral_deriv_eq_sub

theorem monotoneOn_of_slice (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ deriv (fun u => f u k z) t) :
    MonotoneOn (fun t => f t k z) (Ioo 0 1) := by
  intro a ha b hb hab
  rw [← sub_nonneg, ← hf.integral_angularDeriv_eq_sub ha hb hk hz]
  exact intervalIntegral.integral_nonneg_of_ae_restrict hab
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ioo ha.1 hb.2) hd)

theorem monotoneOn_ae (hd : AngularDerivNonnegAE f) :
    ∀ᵐ q : ℝ × ℝ ∂volume.restrict (Ioo (-1) 1 ×ˢ Ioo 0 1),
      MonotoneOn (fun t => f t q.1 q.2) (Ioo 0 1) := by
  filter_upwards [hd.slices, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
    with q hq hmem
  exact hf.monotoneOn_of_slice (Ioo_subset_Icc_self hmem.1) (Ioo_subset_Icc_self hmem.2) hq

theorem continuousOn_transverse (ha : a ∈ Ioo 0 1) :
    ContinuousOn (fun q : ℝ × ℝ => f a q.1 q.2) (Icc (-1) 1 ×ˢ Icc 0 1) :=
  (LocallyLipschitzOn.continuousOn hf).comp (Continuous.prodMk_right a).continuousOn
    (fun _ hq => ⟨ha, hq⟩)

theorem monotoneOn (hd : AngularDerivNonnegAE f) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    MonotoneOn (fun t => f t k z) (Ioo 0 1) := by
  intro a ha b hb hab
  have hc := hf.continuousOn_transverse hb
  have hm := (hf.continuousOn_transverse ha).sup hc
  have hs : Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc (-1) 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have he : (fun q : ℝ × ℝ => f a q.1 q.2 ⊔ f b q.1 q.2)
      =ᵐ[volume.restrict (Ioo (-1) 1 ×ˢ Ioo 0 1)] fun q => f b q.1 q.2 :=
    (hf.monotoneOn_ae hd).mono fun _ hq => sup_eq_right.mpr (hq ha hb hab)
  have ho := Measure.eqOn_open_of_ae_eq he (isOpen_Ioo.prod isOpen_Ioo) (hm.mono hs) (hc.mono hs)
  have hcl : closure (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = Icc (-1) 1 ×ˢ Icc 0 1 := by
    rw [closure_prod_eq, closure_Ioo (neg_one_lt_zero.trans zero_lt_one).ne,
      closure_Ioo zero_ne_one]
  exact sup_eq_right.mp (ho.of_subset_closure hm hc hs hcl.ge (x := (k, z)) ⟨hk, hz⟩)

end ReadingLocallyLipschitz

theorem ReadingLaws.of_angularDeriv_nonneg_ae (hf : ReadingLocallyLipschitz f)
    (hd : AngularDerivNonnegAE f)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, f t k 0 = 0 ∧ f t k 1 = k)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      f t k z = k + f t (-k) (1 - z)) :
    ReadingLaws f :=
  ⟨he, hr, fun _ hk _ hz => hf.monotoneOn hd hk hz⟩

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

variable {P : ℝ} {R : SideReading} {f : ℝ → ℝ → ℝ → ℝ}
variable {A B C : Point} {b c γ x y : ℝ}

theorem fraction_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : E} (hne : U ≠ V) {z : ℝ} (hz : z ∈ Icc 0 1) :
    dist (lineMap U V z) U / dist U V = z := by
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hz.1,
    mul_div_cancel_right₀ _ (dist_pos.mpr hne).ne']

theorem triangleComparison_iff_fractions :
    TriangleComparison P R ↔
      ∀ ⦃A B C : Point⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
        ∀ ⦃a b c : ℝ⦄, |b - a| ≤ dist A B → |c - b| ≤ dist B C → |c - a| ≤ dist A C →
        ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 1 → y ∈ Icc 0 1 →
          R (dist A C) a c (π - ∠ A B C) y - R (dist A B) a b (∠ A C B) x ≤
            P * dist (lineMap A C y) (lineMap A B x) := by
  constructor
  · intro hc A B C hn a b c hab hbc hac x y hx hy
    have h := hc hn hab hbc hac (lineMap_mem_segment ℝ A B hx) (lineMap_mem_segment ℝ A C hy)
    rwa [exitAt, fraction_lineMap (ne₁₃_of_not_collinear hn) hy,
      fraction_lineMap (ne₁₂_of_not_collinear hn) hx] at h
  · intro hc A B C hn a b c hab hbc hac Y Z hY hZ
    rw [segment_eq_image_lineMap] at hY hZ
    obtain ⟨x, hx, rfl⟩ := hY
    obtain ⟨y, hy, rfl⟩ := hZ
    rw [exitAt, fraction_lineMap (ne₁₃_of_not_collinear hn) hy,
      fraction_lineMap (ne₁₂_of_not_collinear hn) hx]
    exact hc hn hab hbc hac hx hy

def InteriorTriangleComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ ⦃A B C : Point⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
    ∀ ⦃b c : ℝ⦄, |b| < dist A B → |c - b| < dist B C → |c| < dist A C →
    ∀ ⦃x y : ℝ⦄, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      R (dist A C) 0 c (π - ∠ A B C) y - R (dist A B) 0 b (∠ A C B) x ≤
        P * dist (lineMap A C y) (lineMap A B x)

theorem TriangleComparison.interior (hc : TriangleComparison P R) :
    InteriorTriangleComparison P R := by
  intro A B C hn b c hab hbc hac x y hx hy
  refine triangleComparison_iff_fractions.mp hc hn ?_ hbc.le ?_
    (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  · simpa only [sub_zero] using hab.le
  · simpa only [sub_zero] using hac.le

theorem readSide_sub_readSide (L M a b c φ ψ x y : ℝ) :
    readSide f M a c ψ y - readSide f L a b φ x =
      readSide f M 0 (c - a) ψ y - readSide f L 0 (b - a) φ x := by
  simp only [readSide, ofNormalized, sub_zero, zero_add, add_sub_add_left_eq_sub]

theorem abs_scaled_label_lt {L : ℝ} (hL : 0 < L) (hb : |b| ≤ L) (hγ : γ ∈ Ioo 0 1) :
    |γ * b| < L := by
  rw [abs_mul, abs_of_pos hγ.1]
  exact (mul_le_mul_of_nonneg_left hb hγ.1.le).trans_lt (mul_lt_of_lt_one_left hL hγ.2)

theorem InteriorTriangleComparison.scaled (hc : InteriorTriangleComparison P R)
    (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (hab : |b| ≤ dist A B) (hbc : |c - b| ≤ dist B C) (hac : |c| ≤ dist A C)
    (hγ : γ ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    R (dist A C) 0 (γ * c) (π - ∠ A B C) y - R (dist A B) 0 (γ * b) (∠ A C B) x ≤
      P * dist (lineMap A C y) (lineMap A B x) := by
  refine hc hn (abs_scaled_label_lt (dist_pos.mpr (ne₁₂_of_not_collinear hn)) hab hγ) ?_
    (abs_scaled_label_lt (dist_pos.mpr (ne₁₃_of_not_collinear hn)) hac hγ) hx hy
  rw [← mul_sub]
  exact abs_scaled_label_lt (dist_pos.mpr (ne₂₃_of_not_collinear hn)) hbc hγ

theorem ReadingLocallyLipschitz.continuousOn_scaled_readSide (hf : ReadingLocallyLipschitz f)
    {L φ : ℝ} (hL : 0 < L) (hb : |b| ≤ L) (hφ : φ ∈ Ioo 0 π) :
    ContinuousOn (fun p : ℝ × ℝ => readSide f L 0 (p.1 * b) φ p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1 * b / L, p.2))
      (Icc 0 1 ×ˢ Icc 0 1) (Icc (-1) 1 ×ˢ Icc 0 1) := by
    rintro ⟨γ, z⟩ ⟨hγ, hz⟩
    refine ⟨?_, hz⟩
    change γ * b / L ∈ Icc (-1) 1
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hL, div_le_one hL, abs_mul, abs_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (abs_nonneg b) hγ.2).trans hb
  simp only [readSide, ofNormalized, sub_zero, zero_add]
  exact ((hf.continuousOn_transverse (mapsTo_readingParam hφ)).comp
    (((continuous_fst.mul_const b).div_const L).prodMk continuous_snd).continuousOn hm).const_mul L

namespace InteriorTriangleComparison

variable (hc : InteriorTriangleComparison P (readSide f)) (hf : ReadingLocallyLipschitz f)
include hc hf

theorem scaled_closed (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (hab : |b| ≤ dist A B) (hbc : |c - b| ≤ dist B C) (hac : |c| ≤ dist A C)
    (hγ : γ ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    readSide f (dist A C) 0 (γ * c) (π - ∠ A B C) y -
      readSide f (dist A B) 0 (γ * b) (∠ A C B) x ≤
        P * dist (lineMap A C y) (lineMap A B x) := by
  have hn' : ¬ Collinear ℝ ({A, C, B} : Set Point) := by rwa [pair_comm C B]
  have hin := hf.continuousOn_scaled_readSide (dist_pos.mpr (ne₁₂_of_not_collinear hn)) hab
    ⟨angle_pos_of_not_collinear hn', angle_lt_pi_of_not_collinear hn'⟩
  have hout := hf.continuousOn_scaled_readSide (dist_pos.mpr (ne₁₃_of_not_collinear hn)) hac
    ⟨sub_pos.mpr (angle_lt_pi_of_not_collinear hn), sub_lt_self _ (angle_pos_of_not_collinear hn)⟩
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hcl : closure U = Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 := by
    unfold U
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo zero_ne_one]
  let F := fun p : ℝ × ℝ × ℝ =>
    readSide f (dist A C) 0 (p.1 * c) (π - ∠ A B C) p.2.2 -
      readSide f (dist A B) 0 (p.1 * b) (∠ A C B) p.2.1
  let G := fun p : ℝ × ℝ × ℝ => P * dist (lineMap A C p.2.2) (lineMap A B p.2.1)
  have hF : ContinuousOn F (closure U) := by
    rw [hcl]
    refine (hout.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn ?_).sub
      (hin.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn ?_)
    · exact fun _ hp => ⟨hp.1, hp.2.2⟩
    · exact fun _ hp => ⟨hp.1, hp.2.1⟩
  have hG : Continuous G := continuous_const.mul
    ((lineMap_continuous.comp continuous_snd.snd).dist (lineMap_continuous.comp continuous_snd.fst))
  have h : ∀ p ∈ U, F p ≤ G p := fun _ hp => hc.scaled hn hab hbc hac hp.1 hp.2.1 hp.2.2
  exact le_on_closure h hF hG.continuousOn (x := (γ, x, y)) (by rw [hcl]; exact ⟨hγ, hx, hy⟩)

theorem triangleComparison : TriangleComparison P (readSide f) := by
  refine triangleComparison_iff_fractions.mpr ?_
  intro A B C hn a b c hab hbc hac x y hx hy
  rw [readSide_sub_readSide]
  have hbc' : |(c - a) - (b - a)| ≤ dist B C := by rwa [sub_sub_sub_cancel_right]
  simpa only [one_mul] using hc.scaled_closed hf hn hab hbc' hac
    (right_mem_Icc.mpr zero_le_one) hx hy

end InteriorTriangleComparison

theorem ReadingLocallyLipschitz.triangleComparison_iff_interior (hf : ReadingLocallyLipschitz f) :
    TriangleComparison P (readSide f) ↔ InteriorTriangleComparison P (readSide f) :=
  ⟨TriangleComparison.interior, fun hc => hc.triangleComparison hf⟩

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

variable {α ψ b c x y P : ℝ} {A B C : Point} {f : ℝ → ℝ → ℝ → ℝ}

def unitVertex (φ : ℝ) : ℂ := circleMap 0 (sin φ) φ

@[simp] theorem unitVertex_zero : unitVertex 0 = 0 := by
  simp [unitVertex, circleMap]

theorem dist_zero_unitVertex {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    dist 0 (unitVertex φ) = sin φ := by
  rw [dist_zero_left, unitVertex, norm_circleMap_zero,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)]

theorem unitVertex_eq_circleMap (φ : ℝ) :
    unitVertex φ = circleMap (Complex.I / 2) (1 / 2) (2 * φ - π / 2) := by
  rw [← sub_left_inj (a := Complex.I / 2), circleMap_sub_center, unitVertex]
  apply Complex.ext
  · simp [circleMap_zero_re, cos_sub_pi_div_two, sin_two_mul]
    ring
  · simp [circleMap_zero_im, sin_sub_pi_div_two, cos_two_mul_eq_one_sub]
    ring

theorem dist_unitVertex (α ψ : ℝ) :
    dist (unitVertex α) (unitVertex ψ) = |sin (ψ - α)| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [_root_.dist_comm, dist_eq_norm, unitVertex_eq_circleMap, unitVertex_eq_circleMap,
    norm_circleMap_sub_circleMap_sq, sub_sub_sub_cancel_right, ← mul_sub,
    cos_two_mul_eq_one_sub, sq_abs]
  ring

theorem unitTriangle_sides (ha : 0 < α) (h : α < ψ) (hp : ψ < π) :
    dist 0 (unitVertex α) = sin α ∧
    dist (unitVertex α) (unitVertex ψ) = sin (ψ - α) ∧
    dist 0 (unitVertex ψ) = sin ψ := by
  refine ⟨dist_zero_unitVertex ⟨ha.le, (h.trans hp).le⟩, ?_,
    dist_zero_unitVertex ⟨(ha.trans h).le, hp.le⟩⟩
  rw [dist_unitVertex, abs_of_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
    ((sub_lt_self _ ha).trans hp))]

theorem unitTriangle_angles (ha : 0 < α) (h : α < ψ) (hp : ψ < π) :
    ∠ 0 (unitVertex ψ) (unitVertex α) = α ∧
    π - ∠ 0 (unitVertex α) (unitVertex ψ) = ψ ∧
    ∠ (unitVertex α) 0 (unitVertex ψ) = ψ - α := by
  let φ : Fin 3 → ℝ := ![0, α, ψ]
  let θ := fun i => 2 * φ i - π / 2
  have hθ : Ordered θ := by
    refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      apply sub_lt_sub_right
      apply mul_lt_mul_of_pos_left _ two_pos
      fin_cases i
      · exact ha
      · exact h
    · change 2 * ψ - π / 2 < 2 * 0 - π / 2 + 2 * π
      linarith only [hp]
  have hang (i j : Fin 3) (hji : j ≠ i) (hji' : j ≠ i + 1) :
      ∠ (unitVertex (φ i)) (unitVertex (φ j)) (unitVertex (φ (i + 1))) =
        oppositeAngle θ i := by
    simp only [unitVertex_eq_circleMap]
    exact hθ.angle_eq_oppositeAngle _ (half_pos zero_lt_one) hji hji'
  have h₀ : ∠ (unitVertex 0) (unitVertex ψ) (unitVertex α) =
      (2 * α - π / 2 - (2 * 0 - π / 2)) / 2 := hang 0 2 (by decide) (by decide)
  have h₁ : ∠ (unitVertex α) (unitVertex 0) (unitVertex ψ) =
      (2 * ψ - π / 2 - (2 * α - π / 2)) / 2 := hang 1 0 (by decide) (by decide)
  have h₂ : ∠ (unitVertex ψ) (unitVertex α) (unitVertex 0) =
      (2 * 0 - π / 2 + 2 * π - (2 * ψ - π / 2)) / 2 := hang 2 1 (by decide) (by decide)
  rw [unitVertex_zero] at h₀ h₁ h₂
  rw [h₀, angle_comm 0 (unitVertex α), h₂, h₁]
  exact ⟨by ring, by ring, by ring⟩

theorem unitTriangle_not_collinear (ha : 0 < α) (h : α < ψ) (hp : ψ < π) :
    ¬ Collinear ℝ ({0, unitVertex α, unitVertex ψ} : Set ℂ) := by
  have hne {φ : ℝ} (hφ : φ ∈ Ioo 0 π) : unitVertex φ ≠ 0 :=
    circleMap_ne_center (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  rw [insert_comm, collinear_iff_eq_or_eq_or_sin_eq_zero, (unitTriangle_angles ha h hp).2.2]
  exact not_or.mpr ⟨hne ⟨ha, h.trans hp⟩, not_or.mpr ⟨hne ⟨ha.trans h, hp⟩,
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) ((sub_lt_self _ ha).trans hp)).ne'⟩⟩

theorem dist_affine_marks_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C : E) (x y : ℝ) :
    dist (lineMap A C y) (lineMap A B x) ^ 2 =
      x * (x - y) * dist A B ^ 2 + x * y * dist B C ^ 2 + y * (y - x) * dist A C ^ 2 := by
  rw [dist_lineMap_sq, dist_lineMap_sq, dist_lineMap_sq, _root_.dist_self, _root_.dist_comm C A, _root_.dist_comm C B]
  ring

def triangleDiameter (A B C : Point) : ℝ := 2 * triangleRadius A B C

section Normalization

variable (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
include hn

theorem triangleDiameter_pos : 0 < triangleDiameter A B C :=
  mul_pos two_pos (triangleRadius_pos hn)

theorem triangle_angle_gap : π - ∠ A B C - ∠ A C B = ∠ B A C := by
  have hs := angle_add_angle_add_angle_eq_pi B (ne₁₃_of_not_collinear hn).symm
  rw [angle_comm C B A] at hs
  linarith only [hs]

theorem triangle_reading_angles :
    0 < ∠ A C B ∧ ∠ A C B < π - ∠ A B C ∧ π - ∠ A B C < π := by
  refine ⟨angle_pos_of_not_collinear (by rwa [pair_comm C B]), sub_pos.mp ?_,
    sub_lt_self _ (angle_pos_of_not_collinear hn)⟩
  rw [triangle_angle_gap hn]
  exact angle_pos_of_not_collinear (by rwa [insert_comm B A])

theorem triangle_lengths :
    dist A B = triangleDiameter A B C * sin (∠ A C B) ∧
    dist B C = triangleDiameter A B C * sin (π - ∠ A B C - ∠ A C B) ∧
    dist A C = triangleDiameter A B C * sin (π - ∠ A B C) := by
  have hs (i : Fin 3) : ![dist A B, dist B C, dist A C] i =
      triangleDiameter A B C * sin (![∠ A C B, ∠ B A C, ∠ A B C] i) := by
    rw [← oppositeAngle_triangle hn]
    exact (triangle_chord hn i).symm
  rw [triangle_angle_gap hn, sin_pi_sub]
  exact ⟨hs 0, hs 1, hs 2⟩

theorem dist_triangle_marks (x y : ℝ) :
    dist (lineMap A C y) (lineMap A B x) = triangleDiameter A B C *
      dist (y • unitVertex (π - ∠ A B C)) (x • unitVertex (∠ A C B)) := by
  obtain ⟨ha, h, hp⟩ := triangle_reading_angles hn
  obtain ⟨hu, huv, hv⟩ := unitTriangle_sides ha h hp
  obtain ⟨hab, hbc, hac⟩ := triangle_lengths hn
  have hm (t : ℝ) (z : ℂ) : t • z = lineMap 0 z t := by simp [lineMap_apply_module]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (triangleDiameter_pos hn).le dist_nonneg)).mp
  rw [hm, hm, dist_affine_marks_sq, mul_pow, dist_affine_marks_sq, hu, huv, hv, hab, hbc, hac]
  ring

theorem triangle_strict_labels_iff (b c : ℝ) :
    (|b| < dist A B ∧ |c - b| < dist B C ∧ |c| < dist A C) ↔
      |b / triangleDiameter A B C| < sin (∠ A C B) ∧
      |c / triangleDiameter A B C - b / triangleDiameter A B C| <
        sin (π - ∠ A B C - ∠ A C B) ∧
      |c / triangleDiameter A B C| < sin (π - ∠ A B C) := by
  obtain ⟨hab, hbc, hac⟩ := triangle_lengths hn
  have hd := triangleDiameter_pos hn
  rw [← sub_div]
  simp only [abs_div, abs_of_pos hd, div_lt_iff₀' hd, hab, hbc, hac]

end Normalization

theorem readSide_div_of_length {D L φ : ℝ} (hd : 0 < D) (hl : L = D * sin φ) (b z : ℝ) :
    readSide f L 0 b φ z / D = sin φ * f (readingParam φ) (b / D / sin φ) z := by
  rw [readSide, ofNormalized, sub_zero, zero_add, hl, ← div_div, mul_assoc,
    mul_div_cancel_left₀ _ hd.ne']

def UnitTriangleComparison (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃α ψ : ℝ⦄, 0 < α → α < ψ → ψ < π →
    ∀ ⦃b c : ℝ⦄, |b| < sin α → |c - b| < sin (ψ - α) → |c| < sin ψ →
    ∀ ⦃x y : ℝ⦄, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      sin ψ * f (readingParam ψ) (c / sin ψ) y -
        sin α * f (readingParam α) (b / sin α) x ≤
          P * dist (y • unitVertex ψ) (x • unitVertex α)

theorem UnitTriangleComparison.interior (hc : UnitTriangleComparison P f) :
    InteriorTriangleComparison P (readSide f) := by
  intro A B C hn b c hab hbc hac x y hx hy
  obtain ⟨ha, h, hp⟩ := triangle_reading_angles hn
  obtain ⟨hb, hcb, hc'⟩ := (triangle_strict_labels_iff hn b c).mp ⟨hab, hbc, hac⟩
  obtain ⟨hAB, _, hAC⟩ := triangle_lengths hn
  have hd := triangleDiameter_pos hn
  rw [← div_le_div_iff_of_pos_right hd, sub_div, readSide_div_of_length hd hAC,
    readSide_div_of_length hd hAB, dist_triangle_marks hn, mul_left_comm P,
    mul_div_cancel_left₀ _ hd.ne']
  exact hc ha h hp hb hcb hc' hx hy

theorem InteriorTriangleComparison.complex {R : SideReading} (hc : InteriorTriangleComparison P R)
    {A B C : ℂ} (hn : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    (hab : |b| < dist A B) (hbc : |c - b| < dist B C) (hac : |c| < dist A C)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    R (dist A C) 0 c (π - ∠ A B C) y - R (dist A B) 0 b (∠ A C B) x ≤
      P * dist (lineMap A C y) (lineMap A B x) := by
  let e : ℂ →ᵃⁱ[ℝ] Point := Complex.orthonormalBasisOneI.repr.toLinearIsometry.toAffineIsometry
  have hn' : ¬ Collinear ℝ ({e A, e B, e C} : Set Point) := by
    simpa only [collinear_iff_eq_or_eq_or_sin_eq_zero, e.map_eq_iff, e.angle_map] using hn
  have hm (U V : ℂ) (t : ℝ) : lineMap (e U) (e V) t = e (lineMap U V t) :=
    (e.toAffineMap.apply_lineMap U V t).symm
  have h := hc hn' (hab.trans_eq (e.dist_map A B).symm) (hbc.trans_eq (e.dist_map B C).symm)
    (hac.trans_eq (e.dist_map A C).symm) hx hy
  simpa only [hm, e.dist_map, e.angle_map] using h

theorem InteriorTriangleComparison.unitTriangle (hc : InteriorTriangleComparison P (readSide f)) :
    UnitTriangleComparison P f := by
  intro α ψ ha h hp b c hab hbc hac x y hx hy
  obtain ⟨hu, huv, hv⟩ := unitTriangle_sides ha h hp
  obtain ⟨hin, hout, _⟩ := unitTriangle_angles ha h hp
  have H := hc.complex (unitTriangle_not_collinear ha h hp) (hab.trans_eq hu.symm)
    (hbc.trans_eq huv.symm) (hac.trans_eq hv.symm) hx hy
  simpa only [hu, hv, hin, hout, readSide, ofNormalized, sub_zero, zero_add,
    lineMap_apply_module, smul_zero] using H

theorem interiorTriangleComparison_iff_unit :
    InteriorTriangleComparison P (readSide f) ↔ UnitTriangleComparison P f :=
  ⟨InteriorTriangleComparison.unitTriangle, UnitTriangleComparison.interior⟩

theorem ReadingLocallyLipschitz.triangleComparison_iff_unit (hf : ReadingLocallyLipschitz f) :
    TriangleComparison P (readSide f) ↔ UnitTriangleComparison P f :=
  hf.triangleComparison_iff_interior.trans interiorTriangleComparison_iff_unit

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set MeasureTheory

variable {α ψ b c γ φ x y P : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}

structure UnitLabelBounds (α ψ b c : ℝ) : Prop where
  pos : 0 < α
  lt : α < ψ
  lt_pi : ψ < π
  ab : |b| ≤ sin α
  bc : |c - b| ≤ sin (ψ - α)
  ac : |c| ≤ sin ψ

def unitLabelExtension (α ψ b c : ℝ) (Z : ℂ) : ℝ :=
  min (dist Z 0) (min (b + dist Z (unitVertex α)) (c + dist Z (unitVertex ψ)))

def unitLabel (α ψ b c φ : ℝ) : ℝ := unitLabelExtension α ψ b c (unitVertex φ)

theorem lipschitzWith_unitLabelExtension (α ψ b c : ℝ) :
    LipschitzWith 1 (unitLabelExtension α ψ b c) := by
  have h (a : ℝ) (V : ℂ) : LipschitzWith 1 (fun Z => a + dist Z V) := by
    simpa only [zero_add] using (LipschitzWith.const a).add (LipschitzWith.dist_left V)
  simpa only [max_self] using!
    (LipschitzWith.dist_left (0 : ℂ)).min ((h b (unitVertex α)).min (h c (unitVertex ψ)))

theorem lipschitzWith_unitVertex : LipschitzWith 1 unitVertex := by
  refine LipschitzWith.mk_one fun u v => ?_
  rw [dist_unitVertex, Real.dist_eq, abs_sub_comm]
  exact abs_sin_le_abs

theorem abs_unitLabel_sub_le (α ψ b c u v : ℝ) :
    |unitLabel α ψ b c u - unitLabel α ψ b c v| ≤ |sin (v - u)| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_unitVertex, unitLabel] using
    (lipschitzWith_unitLabelExtension α ψ b c).dist_le_mul (unitVertex u) (unitVertex v)

theorem lipschitzWith_unitLabel (α ψ b c : ℝ) :
    LipschitzWith 1 (unitLabel α ψ b c) := by
  simpa only [one_mul] using!
    (lipschitzWith_unitLabelExtension α ψ b c).comp lipschitzWith_unitVertex

theorem ae_hasDerivAt_unitLabel (α ψ b c : ℝ) :
    ∀ᵐ φ, HasDerivAt (unitLabel α ψ b c) (deriv (unitLabel α ψ b c) φ) φ ∧
      |deriv (unitLabel α ψ b c) φ| ≤ 1 := by
  have h := lipschitzWith_unitLabel α ψ b c
  filter_upwards [h.ae_differentiableAt_real] with φ hd
  exact ⟨hd.hasDerivAt, by simpa only [Real.norm_eq_abs, NNReal.coe_one] using
    hd.hasDerivAt.le_of_lipschitz h⟩

namespace UnitLabelBounds

variable (hl : UnitLabelBounds α ψ b c)
include hl

theorem vertices :
    unitLabel α ψ b c 0 = 0 ∧ unitLabel α ψ b c α = b ∧ unitLabel α ψ b c ψ = c := by
  obtain ⟨hab, hbc, hac⟩ := unitTriangle_sides hl.pos hl.lt hl.lt_pi
  have hb := abs_le.mp hl.ab
  have hc := abs_le.mp hl.ac
  have hcb := abs_sub_le_iff.mp hl.bc
  simp only [unitLabel, unitLabelExtension, unitVertex_zero, _root_.dist_self, add_zero,
    _root_.dist_comm (unitVertex α) 0, _root_.dist_comm (unitVertex ψ) 0,
    _root_.dist_comm (unitVertex ψ) (unitVertex α), hab, hbc, hac]
  refine ⟨min_eq_left (le_min (neg_le_iff_add_nonneg.mp hb.1)
    (neg_le_iff_add_nonneg.mp hc.1)), ?_, ?_⟩
  · rw [min_eq_left (sub_le_iff_le_add'.mp hcb.2), min_eq_right hb.2]
  · rw [min_eq_right (sub_le_iff_le_add'.mp hcb.1), min_eq_right hc.2]

theorem abs_unitLabel_le (hφ : φ ∈ Icc 0 π) : |unitLabel α ψ b c φ| ≤ sin φ := by
  simpa only [hl.vertices.1, zero_sub, abs_neg, sub_zero,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)] using
    abs_unitLabel_sub_le α ψ b c 0 φ

end UnitLabelBounds

def unitSlope (g : ℝ → ℝ) (γ φ : ℝ) : ℝ := γ * g φ / sin φ

theorem UnitLabelBounds.abs_unitSlope_le (hl : UnitLabelBounds α ψ b c)
    (hγ : 0 ≤ γ) (hφ : φ ∈ Icc α ψ) :
    |unitSlope (unitLabel α ψ b c) γ φ| ≤ γ := by
  have hi := Icc_subset_Ioo hl.pos hl.lt_pi hφ
  have hs := sin_pos_of_pos_of_lt_pi hi.1 hi.2
  rw [unitSlope, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (hl.abs_unitLabel_le (Ioo_subset_Icc_self hi)) hγ

theorem UnitLabelBounds.mapsTo_unitSlope (hl : UnitLabelBounds α ψ b c)
    (hγ : γ ∈ Ioo 0 1) :
    MapsTo (unitSlope (unitLabel α ψ b c) γ) (Icc α ψ) (Ioo (-1) 1) :=
  fun _ hφ => abs_lt.mp ((hl.abs_unitSlope_le hγ.1.le hφ).trans_lt hγ.2)

theorem UnitLabelBounds.lipschitzOnWith_unitSlope (hl : UnitLabelBounds α ψ b c)
    (hγ : 0 ≤ γ) :
    LipschitzOnWith (Real.toNNReal (2 * γ / min (sin α) (sin ψ)))
      (unitSlope (unitLabel α ψ b c) γ) (Icc α ψ) := by
  let k := unitSlope (unitLabel α ψ b c) γ
  have hm := lt_min (sin_pos_of_pos_of_lt_pi hl.pos (hl.lt.trans hl.lt_pi))
    (sin_pos_of_pos_of_lt_pi (hl.pos.trans hl.lt) hl.lt_pi)
  have hs {u : ℝ} (hu : u ∈ Icc α ψ) : min (sin α) (sin ψ) ≤ sin u :=
    strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
      ⟨hl.pos.le, (hl.lt.trans hl.lt_pi).le⟩ ⟨(hl.pos.trans hl.lt).le, hl.lt_pi.le⟩ hu
  have he {u : ℝ} (hu : u ∈ Icc α ψ) : k u * sin u = γ * unitLabel α ψ b c u :=
    div_mul_cancel₀ _ (hm.trans_le (hs hu)).ne'
  refine LipschitzOnWith.of_dist_le' fun u hu v hv => ?_
  have hg : |unitLabel α ψ b c u - unitLabel α ψ b c v| ≤ |u - v| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_unitLabel α ψ b c).dist_le_mul u v
  rw [Real.dist_eq, Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ hm]
  calc
    _ ≤ |k u - k v| * sin u := mul_le_mul_of_nonneg_left (hs hu) (abs_nonneg _)
    _ = |γ * (unitLabel α ψ b c u - unitLabel α ψ b c v) + k v * (sin v - sin u)| := by
      rw [mul_sub γ, ← he hu, ← he hv, mul_sub, sub_add_sub_cancel, ← sub_mul,
        abs_mul, abs_of_pos (hm.trans_le (hs hu))]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hγ, two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hg hγ)
        (mul_le_mul (hl.abs_unitSlope_le hγ hv)
          ((abs_sin_sub_sin_le v u).trans_eq (abs_sub_comm v u)) (abs_nonneg _) hγ)

theorem hasDerivAt_unitSlope {d : ℝ} (hg : HasDerivAt g d φ) (hφ : φ ∈ Ioo 0 π) (γ : ℝ) :
    HasDerivAt (unitSlope g γ) ((γ * d - cos φ * unitSlope g γ φ) / sin φ) φ := by
  have hs := (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  refine ((hg.const_mul γ).fun_div (hasDerivAt_sin φ) hs).congr_deriv ?_
  unfold unitSlope
  field_simp

def unitField (f : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (γ φ ρ : ℝ) : ℝ :=
  sin φ * f (readingParam φ) (unitSlope g γ φ) (ρ / sin φ)

theorem norm_smul_unitVertex (hφ : φ ∈ Icc 0 π) (hx : 0 ≤ x) :
    ‖x • unitVertex φ‖ = x * sin φ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx, ← dist_zero_left, dist_zero_unitVertex hφ]

theorem unitField_mark (hφ : φ ∈ Ioo 0 π) (hg : g φ = b) (hx : 0 ≤ x) (γ : ℝ) :
    unitField f g γ φ ‖x • unitVertex φ‖ = readSide f (sin φ) 0 (γ * b) φ x := by
  rw [unitField, norm_smul_unitVertex (Ioo_subset_Icc_self hφ) hx,
    mul_div_cancel_right₀ _ (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne', unitSlope, hg,
    readSide, ofNormalized, sub_zero, zero_add]

theorem UnitLabelBounds.unitField_marks (hl : UnitLabelBounds α ψ b c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (γ : ℝ) :
    unitField f (unitLabel α ψ b c) γ α ‖x • unitVertex α‖ =
        readSide f (sin α) 0 (γ * b) α x ∧
      unitField f (unitLabel α ψ b c) γ ψ ‖y • unitVertex ψ‖ =
        readSide f (sin ψ) 0 (γ * c) ψ y :=
  ⟨unitField_mark ⟨hl.pos, hl.lt.trans hl.lt_pi⟩ hl.vertices.2.1 hx γ,
    unitField_mark ⟨hl.pos.trans hl.lt, hl.lt_pi⟩ hl.vertices.2.2 hy γ⟩

def UnitTransitComparison (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃α ψ b c : ℝ⦄, UnitLabelBounds α ψ b c →
    ∀ ⦃γ x y : ℝ⦄, γ ∈ Ioo 0 1 → x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      unitField f (unitLabel α ψ b c) γ ψ ‖y • unitVertex ψ‖ -
        unitField f (unitLabel α ψ b c) γ α ‖x • unitVertex α‖ ≤
          P * dist (y • unitVertex ψ) (x • unitVertex α)

theorem UnitTriangleComparison.transit (hc : UnitTriangleComparison P f) :
    UnitTransitComparison P f := by
  intro α ψ b c hl γ x y hγ hx hy
  obtain ⟨hin, hout⟩ := hl.unitField_marks (f := f) hx.1.le hy.1.le γ
  have hab := sin_pos_of_pos_of_lt_pi hl.pos (hl.lt.trans hl.lt_pi)
  have hbc := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl.lt) ((sub_lt_self _ hl.pos).trans hl.lt_pi)
  have hac := sin_pos_of_pos_of_lt_pi (hl.pos.trans hl.lt) hl.lt_pi
  rw [hout, hin]
  simp only [readSide, ofNormalized, sub_zero, zero_add]
  refine hc hl.pos hl.lt hl.lt_pi (abs_scaled_label_lt hab hl.ab hγ) ?_
    (abs_scaled_label_lt hac hl.ac hγ) hx hy
  rw [← mul_sub]
  exact abs_scaled_label_lt hbc hl.bc hγ

theorem UnitTransitComparison.unitTriangle (ht : UnitTransitComparison P f)
    (hf : ReadingLocallyLipschitz f) : UnitTriangleComparison P f := by
  intro α ψ ha h hp b c hb hbc hc x y hx hy
  have hl : UnitLabelBounds α ψ b c := ⟨ha, h, hp, hb.le, hbc.le, hc.le⟩
  have cont {φ a z : ℝ} (hφ : φ ∈ Ioo 0 π) (ha : |a| ≤ sin φ) (hz : z ∈ Ioo 0 1) :
      ContinuousOn (fun γ => readSide f (sin φ) 0 (γ * a) φ z) (Icc 0 1) :=
    (hf.continuousOn_scaled_readSide (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) ha hφ).comp
      (Continuous.prodMk_left z).continuousOn (fun _ hγ => ⟨hγ, Ioo_subset_Icc_self hz⟩)
  let F := fun γ => readSide f (sin ψ) 0 (γ * c) ψ y - readSide f (sin α) 0 (γ * b) α x
  have hF : ContinuousOn F (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]
    exact (cont ⟨ha.trans h, hp⟩ hc.le hy).sub (cont ⟨ha, h.trans hp⟩ hb.le hx)
  have hle : ∀ γ ∈ Ioo 0 1, F γ ≤ P * dist (y • unitVertex ψ) (x • unitVertex α) := by
    intro γ hγ
    obtain ⟨hin, hout⟩ := hl.unitField_marks (f := f) hx.1.le hy.1.le γ
    simpa only [hin, hout, F] using ht hl hγ hx hy
  have h₁ : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  simpa only [F, one_mul, readSide, ofNormalized, sub_zero, zero_add] using
    le_on_closure hle hF continuousOn_const h₁

theorem ReadingLocallyLipschitz.triangleComparison_iff_unitTransit (hf : ReadingLocallyLipschitz f) :
    TriangleComparison P (readSide f) ↔ UnitTransitComparison P f :=
  hf.triangleComparison_iff_unit.trans
    ⟨UnitTriangleComparison.transit, fun ht => ht.unitTriangle hf⟩

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap
open scoped ComplexConjugate

variable {α ψ φ x y b c γ t : ℝ}

def transitDet (X Y : ℂ) : ℝ := X.re * Y.im - X.im * Y.re

theorem transitDet_eq_im (X Y : ℂ) : transitDet X Y = (conj X * Y).im := by
  rw [transitDet, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, sub_eq_add_neg]

theorem transitDet_eq_sin (X Y : ℂ) :
    transitDet X Y = ‖X‖ * ‖Y‖ * sin (Y.arg - X.arg) := by
  rw [transitDet,sin_sub,← Complex.norm_mul_cos_arg X,← Complex.norm_mul_cos_arg Y,
    ← Complex.norm_mul_sin_arg X,← Complex.norm_mul_sin_arg Y]
  ring

theorem transitDet_lineMap (X Y : ℂ) (s t : ℝ) :
    transitDet (lineMap X Y s) (lineMap X Y t) = (t - s) * transitDet X Y := by
  simp only [transitDet, lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem arg_lt_of_transitDet_pos {X Y : ℂ} (hy : 0 ≤ Y.im) (hd : 0 < transitDet X Y) :
    X.arg < Y.arg := by
  by_contra! h
  have hπ : -π ≤ Y.arg - X.arg := by
    linarith only [Complex.arg_nonneg_iff.mpr hy, X.arg_le_pi]
  rw [transitDet_eq_sin] at hd
  exact hd.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr h) hπ))

theorem arg_smul_unitVertex (hφ : φ ∈ Ioo 0 π) (hx : 0 < x) :
    (x • unitVertex φ).arg = φ := by
  rw [Complex.real_smul, unitVertex, circleMap_zero, Complex.exp_mul_I, ← mul_assoc, ← Complex.ofReal_mul]
  exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos hx (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2))
    ⟨(neg_lt_zero.mpr pi_pos).trans hφ.1, hφ.2.le⟩

theorem mem_unitDisk_iff (Z : ℂ) :
    Z ∈ Metric.ball (Complex.I / 2) (1 / 2) ↔ ‖Z‖ ^ 2 < Z.im := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (half_pos zero_lt_one).le, dist_eq_norm]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> linarith only [h]

theorem smul_unitVertex_mem_ball (hφ : φ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 1) :
    x • unitVertex φ ∈ Metric.ball (Complex.I / 2) (1 / 2) := by
  have hs := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [mem_unitDisk_iff, ← Complex.norm_mul_sin_arg, arg_smul_unitVertex hφ hx.1,
    norm_smul_unitVertex (Ioo_subset_Icc_self hφ) hx.1.le, sq]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hs hx.2) (mul_pos hx.1 hs)

theorem lipschitzOnWith_readingParam :
    LipschitzOnWith (Real.toNNReal (1 / 2)) readingParam (Icc 0 π) := by
  refine LipschitzOnWith.of_le_add_mul' _ fun u hu v hv => ?_
  rcases le_total u v with h | h
  · exact (strictMonoOn_readingParam.monotoneOn hu hv h).trans
      (le_add_of_nonneg_right (mul_nonneg (half_pos zero_lt_one).le dist_nonneg))
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [(readingParam_sub_mem hv hu h).2]

structure UnitTransit (α ψ : ℝ) where
  x : ℝ
  y : ℝ
  pos : 0 < α
  lt : α < ψ
  lt_pi : ψ < π
  left : x ∈ Ioo 0 1
  right : y ∈ Ioo 0 1

def UnitLabelBounds.transit (hl : UnitLabelBounds α ψ b c) (hx : x ∈ Ioo 0 1)
    (hy : y ∈ Ioo 0 1) : UnitTransit α ψ :=
  ⟨x, y, hl.pos, hl.lt, hl.lt_pi, hx, hy⟩

namespace UnitTransit

variable (p : UnitTransit α ψ)

def X : ℂ := p.x • unitVertex α
def Y : ℂ := p.y • unitVertex ψ
def point (t : ℝ) : ℂ := lineMap p.X p.Y t
def angle (t : ℝ) : ℝ := (p.point t).arg
def radius (t : ℝ) : ℝ := ‖p.point t‖
def fraction (t : ℝ) : ℝ := p.radius t / sin (p.angle t)

@[simp] theorem point_zero : p.point 0 = p.X := lineMap_apply_zero _ _
@[simp] theorem point_one : p.point 1 = p.Y := lineMap_apply_one _ _

@[simp] theorem angle_zero : p.angle 0 = α := by
  rw [angle, point_zero]
  exact arg_smul_unitVertex ⟨p.pos, p.lt.trans p.lt_pi⟩ p.left.1

@[simp] theorem angle_one : p.angle 1 = ψ := by
  rw [angle, point_one]
  exact arg_smul_unitVertex ⟨p.pos.trans p.lt, p.lt_pi⟩ p.right.1

theorem point_mem_ball (ht : t ∈ Icc 0 1) :
    p.point t ∈ Metric.ball (Complex.I / 2) (1 / 2) :=
  (convex_ball _ _).lineMap_mem
    (smul_unitVertex_mem_ball ⟨p.pos, p.lt.trans p.lt_pi⟩ p.left)
    (smul_unitVertex_mem_ball ⟨p.pos.trans p.lt, p.lt_pi⟩ p.right) ht

theorem norm_sq_lt_im (ht : t ∈ Icc 0 1) : ‖p.point t‖ ^ 2 < (p.point t).im :=
  (mem_unitDisk_iff _).mp (p.point_mem_ball ht)

theorem im_pos (ht : t ∈ Icc 0 1) : 0 < (p.point t).im :=
  (sq_nonneg _).trans_lt (p.norm_sq_lt_im ht)

theorem radius_pos (ht : t ∈ Icc 0 1) : 0 < p.radius t :=
  (p.im_pos ht).trans_le (Complex.im_le_norm _)

theorem det_pos : 0 < transitDet p.X p.Y := by
  rw [← p.point_zero, ← p.point_one, transitDet_eq_sin]
  change 0 < p.radius 0 * p.radius 1 * sin (p.angle 1 - p.angle 0)
  rw [angle_one, angle_zero]
  exact mul_pos (mul_pos (p.radius_pos (left_mem_Icc.mpr zero_le_one))
    (p.radius_pos (right_mem_Icc.mpr zero_le_one)))
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr p.lt) ((sub_lt_self _ p.pos).trans p.lt_pi))

theorem dist_pos : 0 < dist p.Y p.X := by
  refine _root_.dist_pos.mpr fun h => p.det_pos.ne' ?_
  rw [h, transitDet, mul_comm, sub_self]

theorem strictMonoOn_angle : StrictMonoOn p.angle (Icc 0 1) := by
  intro s _ t ht h
  apply arg_lt_of_transitDet_pos (p.im_pos ht).le
  rw [point, point, transitDet_lineMap]
  exact mul_pos (sub_pos.mpr h) p.det_pos

theorem continuous_point : Continuous p.point := lineMap_continuous

theorem continuousOn_angle : ContinuousOn p.angle (Icc 0 1) :=
  Complex.continuousOn_arg.comp p.continuous_point.continuousOn
    (fun _ ht => Or.inr (p.im_pos ht).ne')

theorem angle_image : p.angle '' Icc 0 1 = Icc α ψ := by
  rw [p.continuousOn_angle.image_Icc_of_monotoneOn zero_le_one p.strictMonoOn_angle.monotoneOn,
    angle_zero, angle_one]

theorem mapsTo_angle : MapsTo p.angle (Icc 0 1) (Icc α ψ) :=
  mapsTo_iff_image_subset.mpr p.angle_image.le

theorem angle_mem (ht : t ∈ Icc 0 1) : p.angle t ∈ Ioo 0 π :=
  Icc_subset_Ioo p.pos p.lt_pi (p.mapsTo_angle ht)

theorem sin_angle_pos (ht : t ∈ Icc 0 1) : 0 < sin (p.angle t) :=
  sin_pos_of_pos_of_lt_pi (p.angle_mem ht).1 (p.angle_mem ht).2

theorem radius_lt_sin (ht : t ∈ Icc 0 1) : p.radius t < sin (p.angle t) := by
  have h := p.norm_sq_lt_im ht
  rw [sq, ← Complex.norm_mul_sin_arg] at h
  exact lt_of_mul_lt_mul_left h (norm_nonneg _)

theorem mapsTo_fraction : MapsTo p.fraction (Icc 0 1) (Ioo 0 1) :=
  fun _ ht => ⟨div_pos (p.radius_pos ht) (p.sin_angle_pos ht),
    (div_lt_one (p.sin_angle_pos ht)).mpr (p.radius_lt_sin ht)⟩

theorem continuous_radius : Continuous p.radius := p.continuous_point.norm

theorem continuousOn_fraction : ContinuousOn p.fraction (Icc 0 1) :=
  p.continuous_radius.continuousOn.div (continuous_sin.comp_continuousOn p.continuousOn_angle)
    (fun _ ht => (p.sin_angle_pos ht).ne')

theorem exists_pos_le_radius : ∃ m > 0, ∀ t ∈ Icc 0 1, m ≤ p.radius t :=
  isCompact_Icc.exists_forall_le' p.continuous_radius.continuousOn (fun _ ht => p.radius_pos ht)

def arguments (b c γ t : ℝ) : ℝ × ℝ × ℝ :=
  (readingParam (p.angle t), unitSlope (unitLabel α ψ b c) γ (p.angle t), p.fraction t)

theorem continuousOn_arguments (hl : UnitLabelBounds α ψ b c) (hγ : 0 ≤ γ) :
    ContinuousOn (p.arguments b c γ) (Icc 0 1) :=
  (lipschitzOnWith_readingParam.continuousOn.comp p.continuousOn_angle
    (fun _ ht => Ioo_subset_Icc_self (p.angle_mem ht))).prodMk
    (((hl.lipschitzOnWith_unitSlope hγ).continuousOn.comp
      p.continuousOn_angle p.mapsTo_angle).prodMk p.continuousOn_fraction)

theorem compact_arguments (hl : UnitLabelBounds α ψ b c) (hγ : γ ∈ Ioo 0 1) :
    IsCompact (p.arguments b c γ '' Icc 0 1) ∧
      p.arguments b c γ '' Icc 0 1 ⊆ Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 := by
  refine ⟨isCompact_Icc.image_of_continuousOn (p.continuousOn_arguments hl hγ.1.le),
    mapsTo_iff_image_subset.mp ?_⟩
  exact fun _ ht => ⟨mapsTo_readingParam (p.angle_mem ht),
    hl.mapsTo_unitSlope hγ (p.mapsTo_angle ht), p.mapsTo_fraction ht⟩

end UnitTransit

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect

open Real Set AffineMap

namespace TerminalRefinement

def sideDet (A B X : ℂ) : ℝ := transitDet (B - A) (X - A)

theorem sideDet_cycle (A B X : ℂ) : sideDet A B X = sideDet B X A := by
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
  ring

theorem sideDet_swap (A B X : ℂ) : sideDet B A X = -sideDet A B X := by
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
  ring

theorem sideDet_lineMap (A B X Y : ℂ) (t : ℝ) :
    sideDet A B (lineMap X Y t) = (1 - t) * sideDet A B X + t * sideDet A B Y := by
  simp only [sideDet, transitDet, lineMap_apply_module, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem sideDet_eq_zero_of_mem_line {A B X : ℂ} (hx : X ∈ line[ℝ, A, B]) :
    sideDet A B X = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  simp only [sideDet, transitDet, lineMap_apply_module', add_sub_cancel_right,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem sideDet_circleMap (c : ℂ) (ρ a b t : ℝ) :
    sideDet (circleMap c ρ a) (circleMap c ρ b) (circleMap c ρ t) =
      chord ρ (b - a) * chord ρ (t - a) * sin ((t - b) / 2) := by
  have sub (x : ℝ) : circleMap c ρ x - circleMap c ρ a =
      circleMap 0 ρ x - circleMap 0 ρ a := by
    rw [← circleMap_sub_center c, ← circleMap_sub_center c, sub_sub_sub_cancel_right]
  rw [sideDet, sub, sub t, transitDet]
  simp only [Complex.sub_re, Complex.sub_im, circleMap_zero_re, circleMap_zero_im,
    ← mul_sub, cos_sub_cos, sin_sub_sin]
  rw [show (t - b) / 2 = (t + a) / 2 - (b + a) / 2 by ring, sin_sub, chord, chord]
  ring

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ} {i j k : Fin (n + 1)}

def polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) : Set ℂ :=
  convexHull ℝ (range fun j => circleMap c ρ (θ j))

theorem vertex_mem_polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    circleMap c ρ (θ j) ∈ polygonHull c ρ θ :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem sideDet_pos_of_lt (hij : i < j) (hjk : j < k) :
    0 < sideDet (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) (circleMap c ρ (θ k)) := by
  have hg {a b} (h : a < b) : θ b - θ a ∈ Ioo 0 (2 * π) :=
    ⟨sub_pos.mpr (hθ.1 h), by linarith only [(hθ.angle_mem a).1, (hθ.angle_mem b).2]⟩
  rw [sideDet_circleMap]
  exact mul_pos (mul_pos (chord_pos hρ (hg hij)) (chord_pos hρ (hg (hij.trans hjk))))
    (sin_pos_of_pos_of_lt_pi (half_pos (hg hjk).1) (by linarith only [(hg hjk).2]))

theorem sideDet_pos (hj : j ≠ i) (hj' : j ≠ i + 1) :
    0 < sideDet (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) (circleMap c ρ (θ j)) := by
  by_cases hi : i = Fin.last n
  · subst i
    rw [Fin.last_add_one] at hj' ⊢
    rw [sideDet_cycle]
    exact hθ.sideDet_pos_of_lt c hρ ((Fin.zero_le j).lt_of_ne hj'.symm)
      (Fin.lt_last_iff_ne_last.mpr hj)
  have hil := Fin.lt_last_iff_ne_last.mpr hi
  have hnext := Fin.lt_add_one_iff.mpr hil
  rcases lt_or_gt_of_ne hj with hji | hij
  · rw [← sideDet_cycle]
    exact hθ.sideDet_pos_of_lt c hρ hji hnext
  · apply hθ.sideDet_pos_of_lt c hρ hnext
    apply lt_of_le_of_ne _ hj'.symm
    rw [Fin.le_def, Fin.val_add_one_of_lt hil]
    exact hij

theorem sideDet_nonneg (i : Fin (n + 1)) {X : ℂ} (hx : X ∈ polygonHull c ρ θ) :
    0 ≤ sideDet (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) X := by
  let v j := circleMap c ρ (θ j)
  apply mem_convexHull_iff.mp hx {Y | 0 ≤ sideDet (v i) (v (i + 1)) Y}
  · rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      exact (sideDet_eq_zero_of_mem_line (left_mem_affineSpan_pair _ _ _)).ge
    by_cases hj' : j = i + 1
    · subst j
      exact (sideDet_eq_zero_of_mem_line (right_mem_affineSpan_pair _ _ _)).ge
    exact (hθ.sideDet_pos c hρ hj hj').le
  · apply convex_iff_segment_subset.mpr
    intro Y hy Z hz
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ofPred_eq, sideDet_lineMap]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hy) (mul_nonneg ht.1 hz)

end Ordered

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

structure Separator where
  L : ℂ
  U : ℂ
  u : ℝ
  lower : L.im < 0
  upper : 0 < U.im
  interior : u ∈ Ioo 0 1
  onSide : (u : ℂ) ∈ openSegment ℝ L U

theorem Separator.ext {a b : Separator} (h₁ : a.L = b.L) (h₂ : a.U = b.U) (h₃ : a.u = b.u) : a = b := by
  cases a; cases b
  simp_all

namespace Separator

variable (d : Separator)

theorem height_pos : 0 < d.U.im - d.L.im := sub_pos.mpr (d.lower.trans d.upper)

theorem ne : d.L ≠ d.U := fun h => (d.lower.trans d.upper).ne (congrArg Complex.im h)

def fraction : ℝ := -d.L.im / (d.U.im - d.L.im)

private theorem height_eq_zero {A B : ℂ} {t u : ℝ} (he : lineMap A B t = (u : ℂ)) :
    t * (B.im - A.im) + A.im = 0 := by
  simpa only [lineMap_apply_module', Complex.add_im, Complex.smul_im, Complex.sub_im,
    smul_eq_mul, Complex.ofReal_im] using congrArg Complex.im he

private theorem fraction_spec :
    d.fraction ∈ Ioo 0 1 ∧ lineMap d.L d.U d.fraction = (d.u : ℂ) := by
  have hm := d.onSide
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t, ht, he⟩ := hm
  have h : t = d.fraction :=
    (eq_div_iff d.height_pos.ne').mpr (eq_neg_of_add_eq_zero_left (height_eq_zero he))
  rw [← h]
  exact ⟨ht, he⟩

theorem fraction_mem : d.fraction ∈ Ioo 0 1 := d.fraction_spec.1

theorem lineMap_fraction : lineMap d.L d.U d.fraction = (d.u : ℂ) := d.fraction_spec.2

theorem lineMap_one_sub_fraction : lineMap d.U d.L (1 - d.fraction) = (d.u : ℂ) := by
  rw [lineMap_apply_one_sub, d.lineMap_fraction]

theorem mem_line : (d.u : ℂ) ∈ line[ℝ, d.L, d.U] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, d.lineMap_fraction⟩

theorem sideDet_axis (x : ℝ) :
    sideDet d.L d.U x = (d.U.im - d.L.im) * (d.u - x) := by
  have h := sideDet_eq_zero_of_mem_line d.mem_line
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at h ⊢
  linarith only [h]

theorem real_mem_line_iff {x : ℝ} : (x : ℂ) ∈ line[ℝ, d.L, d.U] ↔ x = d.u := by
  constructor
  · intro hx
    have h := sideDet_eq_zero_of_mem_line hx
    rw [d.sideDet_axis] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left d.height_pos.ne')).symm
  · rintro rfl
    exact d.mem_line

theorem terminals_notMem :
    (0 : ℂ) ∉ line[ℝ, d.L, d.U] ∧ (1 : ℂ) ∉ line[ℝ, d.L, d.U] := by
  simpa only [Complex.ofReal_zero, Complex.ofReal_one] using
    And.intro (d.real_mem_line_iff.not.mpr d.interior.1.ne)
      (d.real_mem_line_iff.not.mpr d.interior.2.ne')

theorem eq_of_pair {p q : Separator} (h : s(p.L, p.U) = s(q.L, q.U)) : p = q := by
  rcases Sym2.eq_iff.mp h with ⟨hl, hu⟩ | ⟨hl, _⟩
  · refine Separator.ext hl hu (q.real_mem_line_iff.mp ?_)
    rw [← hl, ← hu]
    exact p.mem_line
  · exact ((p.lower.trans q.upper).ne (congrArg Complex.im hl)).elim

private theorem heights {A B : ℂ} {u : ℝ} (hm : (u : ℂ) ∈ openSegment ℝ A B)
    (hab : A.im < B.im) : A.im < 0 ∧ 0 < B.im := by
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t, ht, he⟩ := hm
  have hi := height_eq_zero he
  have hp := sub_pos.mpr hab
  constructor
  · linarith only [hi, mul_pos ht.1 hp]
  · linarith only [hi, mul_lt_of_lt_one_left hp ht.2]

theorem existsUnique_of_crossing {A B : ℂ} {u : ℝ} (hu : u ∈ Ioo 0 1)
    (hm : (u : ℂ) ∈ openSegment ℝ A B) (ht : A.im ≠ B.im) :
    ∃! d : Separator, s(d.L, d.U) = s(A, B) ∧ d.u = u := by
  suffices h : ∃ d : Separator, s(d.L, d.U) = s(A, B) ∧ d.u = u by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp, fun _ hq => eq_of_pair (hq.1.trans hp.1.symm)⟩
  rcases lt_or_gt_of_ne ht with h | h
  · obtain ⟨hl, ha⟩ := heights hm h
    exact ⟨⟨A, B, u, hl, ha, hu, hm⟩, rfl, rfl⟩
  · rw [openSegment_symm] at hm
    obtain ⟨hl, ha⟩ := heights hm h
    exact ⟨⟨B, A, u, hl, ha, hu, hm⟩, Sym2.eq_swap, rfl⟩

variable {n : ℕ}

def IsSide (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Prop :=
  s(circleMap c ρ (θ i), circleMap c ρ (θ (i + 1))) = s(d.L, d.U)

namespace IsSide

variable {d e : Separator} {c : ℂ} {ρ x : ℝ} {θ : Fin (n + 1) → ℝ}
  {i j : Fin (n + 1)} (hi : d.IsSide c ρ θ i)
include hi

theorem mem_polygonHull : (d.u : ℂ) ∈ polygonHull c ρ θ := by
  apply (convex_convexHull ℝ _).openSegment_subset (vertex_mem_polygonHull c ρ θ i)
    (vertex_mem_polygonHull c ρ θ (i + 1))
  rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    exact d.onSide
  · rw [ha, hb, openSegment_symm]
    exact d.onSide

variable (hθ : Ordered θ) (hρ : 0 < ρ)
include hθ hρ

theorem exit_order (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : x < d.u) :
    circleMap c ρ (θ i) = d.L ∧ circleMap c ρ (θ (i + 1)) = d.U := by
  rcases Sym2.eq_iff.mp hi with h | ⟨ha, hb⟩
  · exact h
  · have h := hθ.sideDet_nonneg c hρ i hx
    rw [ha, hb, sideDet_swap, d.sideDet_axis, neg_nonneg] at h
    exact ((mul_pos d.height_pos (sub_pos.mpr hlt)).not_ge h).elim

theorem entry_order (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : d.u < x) :
    circleMap c ρ (θ i) = d.U ∧ circleMap c ρ (θ (i + 1)) = d.L := by
  rcases Sym2.eq_iff.mp hi with ⟨ha, hb⟩ | h
  · have h := hθ.sideDet_nonneg c hρ i hx
    rw [ha, hb, d.sideDet_axis] at h
    exact ((mul_neg_of_pos_of_neg d.height_pos (sub_neg.mpr hlt)).not_ge h).elim
  · exact h

theorem exit_mark (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : x < d.u) :
    mark c ρ θ i d.fraction = (d.u : ℂ) := by
  obtain ⟨ha, hb⟩ := hi.exit_order hθ hρ hx hlt
  rw [mark, ha, hb, d.lineMap_fraction]

theorem entry_mark (hx : (x : ℂ) ∈ polygonHull c ρ θ) (hlt : d.u < x) :
    mark c ρ θ i (1 - d.fraction) = (d.u : ℂ) := by
  obtain ⟨ha, hb⟩ := hi.entry_order hθ hρ hx hlt
  rw [mark, ha, hb, d.lineMap_one_sub_fraction]

theorem entry_exit_order (hj : e.IsSide c ρ θ j) (hlt : d.u < e.u) :
    let v k := circleMap c ρ (θ k)
    i ≠ j ∧ (v i = d.U ∧ v (i + 1) = d.L) ∧ (v j = e.L ∧ v (j + 1) = e.U) := by
  refine ⟨?_, hi.entry_order hθ hρ hj.mem_polygonHull hlt,
    hj.exit_order hθ hρ hi.mem_polygonHull hlt⟩
  rintro rfl
  exact hlt.ne (congrArg Separator.u (eq_of_pair (Eq.trans (Eq.symm hi) hj)))

end IsSide

end Separator

end SaturatedPrice

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set AffineMap TerminalRefinement

namespace SegmentNormalization

def toUnit (S T : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (T - S)⁻¹ • (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ S)

variable {S T A B X : ℂ}

theorem toUnit_apply (S T z : ℂ) : toUnit S T z = (z - S) / (T - S) := by
  change (T - S)⁻¹ * (z - S) = _
  rw [div_eq_mul_inv, mul_comm]

@[simp] theorem toUnit_source (S T : ℂ) : toUnit S T S = 0 := by
  rw [toUnit_apply, sub_self, zero_div]

theorem toUnit_target (hST : S ≠ T) : toUnit S T T = 1 := by
  rw [toUnit_apply, div_self (sub_ne_zero.mpr hST.symm)]

theorem toUnit_sub (S T A B : ℂ) : toUnit S T A - toUnit S T B = (A - B) / (T - S) := by
  rw [toUnit_apply, toUnit_apply, ← sub_div, sub_sub_sub_cancel_right]

theorem toUnit_injective (hST : S ≠ T) : Function.Injective (toUnit S T) := by
  intro A B h
  rw [toUnit_apply, toUnit_apply, div_eq_mul_inv, div_eq_mul_inv] at h
  exact sub_left_inj.mp (mul_right_cancel₀ (inv_ne_zero (sub_ne_zero.mpr hST.symm)) h)

theorem dist_toUnit (S T A B : ℂ) :
    dist (toUnit S T A) (toUnit S T B) = dist A B / dist S T := by
  rw [dist_eq_norm, toUnit_sub, norm_div, ← dist_eq_norm, ← dist_eq_norm, _root_.dist_comm T S]

theorem toUnit_lineMap (hST : S ≠ T) (x : ℝ) : toUnit S T (lineMap S T x) = x := by
  rw [apply_lineMap, toUnit_source, toUnit_target hST, lineMap_apply_module',
    sub_zero, add_zero, Complex.real_smul, mul_one]

theorem toUnit_mem_openSegment_iff (hST : S ≠ T) :
    toUnit S T X ∈ openSegment ℝ (toUnit S T A) (toUnit S T B) ↔ X ∈ openSegment ℝ A B := by
  rw [← image_openSegment, (toUnit_injective hST).mem_set_image]

theorem im_sub_im (S T A B : ℂ) :
    (toUnit S T B).im - (toUnit S T A).im = transitDet (T - S) (B - A) / dist S T ^ 2 := by
  rw [← Complex.sub_im, toUnit_sub, Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq,
    ← dist_eq_norm, _root_.dist_comm T S, transitDet, mul_comm (B - A).im, mul_comm (B - A).re]

variable {n : ℕ} {ρ : ℝ}

def lifts (S T : ℂ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  θ i - (T - S).arg

theorem radius_pos (hST : S ≠ T) (hρ : 0 < ρ) : 0 < ρ / dist S T :=
  div_pos hρ (dist_pos.mpr hST)

theorem toUnit_circleMap (S T c : ℂ) (ρ a : ℝ) :
    toUnit S T (circleMap c ρ a) =
      circleMap (toUnit S T c) (ρ / dist S T) (a - (T - S).arg) := by
  rw [← sub_left_inj (a := toUnit S T c), toUnit_sub, circleMap_sub_center,
    circleMap_sub_center, _root_.dist_comm S T, dist_eq_norm, ← circleMap_zero_div,
    circleMap_zero_norm_arg]

theorem ordered_lifts (S T : ℂ) {θ : Fin (n + 1) → ℝ} (hθ : Ordered θ) :
    Ordered (lifts S T θ) := by
  refine ⟨fun _ _ hij => sub_lt_sub_right (hθ.1 hij) _, ?_⟩
  unfold lifts
  linarith only [hθ.2]

theorem gap_lifts (S T : ℂ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    gap (lifts S T θ) i = gap θ i := by
  unfold gap lifts
  split <;> ring

theorem oppositeAngle_lifts (S T : ℂ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    oppositeAngle (lifts S T θ) i = oppositeAngle θ i := by
  rw [oppositeAngle, gap_lifts, oppositeAngle]

theorem chord_lifts (S T : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    chord (ρ / dist S T) (gap (lifts S T θ) i) = chord ρ (gap θ i) / dist S T := by
  rw [gap_lifts, chord, chord]
  ring

theorem sideBounds_lifts_iff (hST : S ≠ T) (ρ : ℝ) (θ h : Fin (n + 1) → ℝ) :
    SideBounds (ρ / dist S T) (lifts S T θ) (fun i => h i / dist S T) ↔ SideBounds ρ θ h := by
  simp only [SideBounds, chord_lifts, ← sub_div, abs_div, abs_of_nonneg dist_nonneg,
    div_le_div_iff_of_pos_right (dist_pos.mpr hST)]

end SegmentNormalization

structure TransverseCrossing (S T A B : ℂ) (u : ℝ) : Prop where
  interior : u ∈ Ioo 0 1
  onSide : lineMap S T u ∈ openSegment ℝ A B
  transverse : transitDet (T - S) (B - A) ≠ 0

namespace TransverseCrossing

open SegmentNormalization

variable {S T A B : ℂ} {u : ℝ} (p : TransverseCrossing S T A B u)
include p

theorem terminals_ne : S ≠ T := by
  intro h
  exact p.transverse (by simp [h, transitDet])

theorem heights_ne : (toUnit S T A).im ≠ (toUnit S T B).im := by
  apply Ne.symm
  rw [← sub_ne_zero, im_sub_im]
  exact div_ne_zero p.transverse (pow_ne_zero _ (dist_pos.mpr p.terminals_ne).ne')

theorem normalized_mark : (u : ℂ) ∈ openSegment ℝ (toUnit S T A) (toUnit S T B) := by
  rw [← toUnit_lineMap p.terminals_ne, toUnit_mem_openSegment_iff p.terminals_ne]
  exact p.onSide

theorem existsUnique_separator :
    ∃! d : Separator, s(d.L, d.U) = s(toUnit S T A, toUnit S T B) ∧ d.u = u :=
  Separator.existsUnique_of_crossing p.interior p.normalized_mark p.heights_ne

def separator : Separator := p.existsUnique_separator.exists.choose

theorem separator_pair :
    s(p.separator.L, p.separator.U) = s(toUnit S T A, toUnit S T B) :=
  p.existsUnique_separator.exists.choose_spec.1

@[simp] theorem separator_u : p.separator.u = u :=
  p.existsUnique_separator.exists.choose_spec.2

theorem separator_isSide_iff {n : ℕ} (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    p.separator.IsSide (toUnit S T c) (ρ / dist S T) (lifts S T θ) i ↔
      s(circleMap c ρ (θ i), circleMap c ρ (θ (i + 1))) = s(A, B) := by
  simp only [Separator.IsSide, lifts, ← toUnit_circleMap, p.separator_pair]
  rw [← Sym2.map_mk (toUnit S T), ← Sym2.map_mk (toUnit S T),
    (Sym2.map.injective (toUnit_injective p.terminals_ne)).eq_iff]

end TransverseCrossing

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Set

variable {n : ℕ}

namespace BoundaryRun

variable (a b : Fin (n + 1))

def steps : ℕ := (b - a).val

theorem steps_le : steps a b ≤ n := Nat.le_of_lt_succ (b - a).isLt

@[simp] theorem steps_eq_zero_iff : steps a b = 0 ↔ a = b := by
  rw [steps, Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]

theorem steps_skip_first {a b : Fin (n + 1)} (h : a ≠ b) :
    steps (a + 1) b + 1 = steps a b := by
  have hne := sub_ne_zero.mpr h.symm
  rw [steps, sub_add_eq_sub_sub, Fin.val_sub_one_of_ne_zero hne]
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hne))

theorem steps_complement : steps (a + 1) b + steps b a = n := by
  have h : b - (a + 1) = (a - b).rev := by
    rw [← Fin.last_sub, eq_neg_of_add_eq_zero_left (Fin.last_add_one n)]
    abel
  rw [steps, h, steps, Fin.rev_add_cast]

theorem steps_add_of_ne {a b : Fin (n + 1)} (h : a ≠ b) :
    steps a b + steps b a = n + 1 := by
  have := steps_complement a b
  rw [← steps_skip_first h]
  omega

open scoped Fin.NatCast

def forward (t : Fin (steps a b + 1)) : Fin (n + 1) := a + (t.val : Fin (n + 1))

def backward (t : Fin (steps b a + 1)) : Fin (n + 1) := a - (t.val : Fin (n + 1))

@[simp] theorem forward_zero : forward a b 0 = a := by simp [forward]

@[simp] theorem backward_zero : backward a b 0 = a := by simp [backward]

@[simp] theorem forward_last : forward a b (Fin.last _) = b := by
  simp [forward, steps]

@[simp] theorem backward_last : backward a b (Fin.last _) = b := by
  simp [backward, steps]

theorem forward_step (t : Fin (steps a b)) :
    forward a b t.succ = forward a b t.castSucc + 1 := by
  simp [forward, add_assoc]

theorem backward_step (t : Fin (steps b a)) :
    backward a b t.succ + 1 = backward a b t.castSucc := by
  simp [backward, sub_add_eq_sub_sub]

@[simp] theorem steps_forward (t : Fin (steps a b + 1)) :
    steps a (forward a b t) = t.val := by
  rw [steps, forward, add_sub_cancel_left]
  exact Fin.val_cast_of_lt (t.isLt.trans_le (Nat.succ_le_succ (steps_le a b)))

@[simp] theorem steps_backward (t : Fin (steps b a + 1)) :
    steps (backward a b t) a = t.val := by
  rw [steps, backward, sub_sub_cancel]
  exact Fin.val_cast_of_lt (t.isLt.trans_le (Nat.succ_le_succ (steps_le b a)))

theorem forward_injective : Function.Injective (forward a b) := by
  intro s t h
  exact Fin.ext (by simpa only [steps_forward] using congrArg (steps a) h)

theorem backward_injective : Function.Injective (backward a b) := by
  intro s t h
  exact Fin.ext (by simpa only [steps_backward] using congrArg (fun k => steps k a) h)

theorem mem_range_forward (k : Fin (n + 1)) :
    k ∈ range (forward a b) ↔ steps a k ≤ steps a b := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [steps_forward]
    exact Nat.le_of_lt_succ t.isLt
  · intro h
    exact ⟨⟨steps a k, Nat.lt_succ_of_le h⟩, by simp [forward, steps]⟩

theorem mem_range_backward (k : Fin (n + 1)) :
    k ∈ range (backward a b) ↔ steps k a ≤ steps b a := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [steps_backward]
    exact Nat.le_of_lt_succ t.isLt
  · intro h
    exact ⟨⟨steps k a, Nat.lt_succ_of_le h⟩, by simp [backward, steps]⟩

def forwardSide (t : Fin (steps a b)) : Fin (n + 1) := forward a b t.castSucc

def backwardSide (t : Fin (steps b a)) : Fin (n + 1) := backward a b t.succ

theorem mem_range_forwardSide (k : Fin (n + 1)) :
    k ∈ range (forwardSide a b) ↔ k ∈ range (forward a b) ∧ k ≠ b := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t.castSucc, rfl⟩, ?_⟩
    exact fun h => t.castSucc_ne_last
      (forward_injective a b (h.trans (forward_last a b).symm))
  · rintro ⟨⟨s, rfl⟩, h⟩
    rcases Fin.eq_castSucc_or_eq_last s with ⟨t, rfl⟩ | rfl
    · exact ⟨t, rfl⟩
    · exact (h (forward_last a b)).elim

theorem mem_range_backwardSide (k : Fin (n + 1)) :
    k ∈ range (backwardSide a b) ↔ k ∈ range (backward a b) ∧ k ≠ a := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t.succ, rfl⟩, ?_⟩
    exact fun h => t.succ_ne_zero
      (backward_injective a b (h.trans (backward_zero a b).symm))
  · rintro ⟨⟨s, rfl⟩, h⟩
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
    · exact (h (backward_zero a b)).elim
    · exact ⟨t, rfl⟩

end BoundaryRun

namespace InternalRuns

open BoundaryRun

variable (i j : Fin (n + 1))

abbrev lowerSteps := steps (i + 1) j

abbrev upperSteps := steps (j + 1) i

abbrev lower := forward (i + 1) j

abbrev upper := backward i (j + 1)

abbrev lowerSide := forwardSide (i + 1) j

abbrev upperSide := backwardSide i (j + 1)

@[simp] theorem lower_zero : lower i j 0 = i + 1 := forward_zero _ _

@[simp] theorem lower_last : lower i j (Fin.last _) = j := forward_last _ _

@[simp] theorem upper_zero : upper i j 0 = i := backward_zero _ _

@[simp] theorem upper_last : upper i j (Fin.last _) = j + 1 := backward_last _ _

theorem lower_step (t : Fin (lowerSteps i j)) :
    lower i j t.castSucc = lowerSide i j t ∧ lower i j t.succ = lowerSide i j t + 1 :=
  ⟨rfl, forward_step _ _ t⟩

variable {i j}

theorem step_counts (hij : i ≠ j) :
    lowerSteps i j + 1 = (j - i).val ∧ upperSteps i j + 1 = (i - j).val :=
  ⟨steps_skip_first hij, steps_skip_first hij.symm⟩

theorem steps_total (hij : i ≠ j) : lowerSteps i j + upperSteps i j + 2 = n + 1 := by
  rw [show lowerSteps i j + upperSteps i j + 2 =
      (lowerSteps i j + 1) + (upperSteps i j + 1) by omega,
    (step_counts hij).1, (step_counts hij).2]
  exact steps_add_of_ne hij

variable (hij : i ≠ j)
include hij

theorem vertex_partition (k : Fin (n + 1)) :
    k ∈ range (upper i j) ↔ k ∉ range (lower i j) := by
  rw [upper, lower, mem_range_backward, mem_range_forward]
  have h := steps_total hij
  unfold lowerSteps upperSteps at h
  have := steps_complement i k
  omega

theorem side_partition (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (lowerSide i j) (upperSide i j)) ↔ k ≠ i ∧ k ≠ j := by
  rw [Set.Sum.elim_range, mem_union, lowerSide, upperSide, mem_range_forwardSide,
    mem_range_backwardSide]
  have hi : i ∉ range (lower i j) := (vertex_partition hij i).mp ⟨0, upper_zero i j⟩
  have hj : j ∈ range (lower i j) := ⟨_, lower_last i j⟩
  constructor
  · rintro (⟨hl, hkj⟩ | ⟨hu, hki⟩)
    · exact ⟨fun h => hi (h ▸ hl), hkj⟩
    · exact ⟨hki, fun h => (vertex_partition hij k).mp hu (h.symm ▸ hj)⟩
  · rintro ⟨hki, hkj⟩
    by_cases h : k ∈ range (lower i j)
    · exact Or.inl ⟨h, hkj⟩
    · exact Or.inr ⟨(vertex_partition hij k).mpr h, hki⟩

end InternalRuns

namespace Separator.IsSide

open TerminalRefinement InternalRuns

variable {d e : Separator} {c : ℂ} {ρ : ℝ} {θ : Fin (n + 1) → ℝ} {i j : Fin (n + 1)}
  (hi : d.IsSide c ρ θ i) (hθ : Ordered θ) (hρ : 0 < ρ)
  (hj : e.IsSide c ρ θ j) (hlt : d.u < e.u)
include hi hθ hρ hj hlt

theorem run_endpoints :
    let v k := circleMap c ρ (θ k)
    (v (InternalRuns.lower i j 0) = d.L ∧ v (InternalRuns.lower i j (Fin.last _)) = e.L) ∧
    (v (InternalRuns.upper i j 0) = d.U ∧ v (InternalRuns.upper i j (Fin.last _)) = e.U) := by
  obtain ⟨_, ⟨hu, hl⟩, hl', hu'⟩ := hi.entry_exit_order hθ hρ hj hlt
  simp only [lower_zero, lower_last, upper_zero, upper_last]
  exact ⟨⟨hl, hl'⟩, hu, hu'⟩

end Separator.IsSide

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Set

variable {n : ℕ} {s t i j : Fin (n + 1)}

namespace BoundaryRun

theorem steps_pos_iff (a b : Fin (n + 1)) : 0 < steps a b ↔ a ≠ b := by
  rw [Nat.pos_iff_ne_zero, ne_eq, steps_eq_zero_iff]

theorem steps_eq_steps_iff (a b c : Fin (n + 1)) : steps a b = steps a c ↔ b = c := by
  rw [steps, steps, ← Fin.ext_iff, sub_left_inj]

theorem first_step_counts (hs : s ≠ j) (hs' : s ≠ j + 1) :
    0 < steps s j ∧ 0 < steps (j + 1) s ∧ steps s j + steps (j + 1) s = n :=
  ⟨(steps_pos_iff _ _).mpr hs, (steps_pos_iff _ _).mpr hs'.symm,
    (Nat.add_comm _ _).trans (steps_complement j s)⟩

theorem last_step_counts (ht : t ≠ i) (ht' : t ≠ i + 1) :
    0 < steps (i + 1) t ∧ 0 < steps t i ∧ steps (i + 1) t + steps t i = n :=
  ⟨(steps_pos_iff _ _).mpr ht'.symm, (steps_pos_iff _ _).mpr ht, steps_complement i t⟩

theorem first_vertices (s j k : Fin (n + 1)) :
    (k ∈ range (forward s j) ∨ k ∈ range (backward s (j + 1))) ∧
    (k ∈ range (forward s j) ∧ k ∈ range (backward s (j + 1)) ↔ k = s) := by
  simp only [mem_range_forward, mem_range_backward]
  by_cases hk : k = s
  · subst k
    simp [steps]
  have := steps_complement j s
  have := steps_add_of_ne hk
  omega

theorem last_vertices (i t k : Fin (n + 1)) :
    (k ∈ range (forward (i + 1) t) ∨ k ∈ range (backward i t)) ∧
    (k ∈ range (forward (i + 1) t) ∧ k ∈ range (backward i t) ↔ k = t) := by
  simp only [mem_range_forward, mem_range_backward]
  rw [← steps_eq_steps_iff (i + 1) k t]
  have := steps_complement i k
  have := steps_complement i t
  omega

theorem singleton_vertices (hst : s ≠ t) (k : Fin (n + 1)) :
    (k ∈ range (forward s t) ∨ k ∈ range (backward s t)) ∧
    (k ∈ range (forward s t) ∧ k ∈ range (backward s t) ↔ k = s ∨ k = t) := by
  simp only [mem_range_forward, mem_range_backward]
  by_cases hk : k = s
  · subst k
    simp [steps]
  rw [or_iff_right hk, ← steps_eq_steps_iff s k t]
  have := steps_add_of_ne hk
  have := steps_add_of_ne hst
  omega

theorem first_meet_iff (u : Fin (steps s j + 1)) (v : Fin (steps (j + 1) s + 1)) :
    forward s j u = backward s (j + 1) v ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have e := (first_vertices s j _).2.mp ⟨⟨u, h⟩, ⟨v, rfl⟩⟩
    exact ⟨forward_injective _ _ ((h.trans e).trans (forward_zero _ _).symm),
      backward_injective _ _ (e.trans (backward_zero _ _).symm)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem last_meet_iff (u : Fin (steps (i + 1) t + 1)) (v : Fin (steps t i + 1)) :
    forward (i + 1) t u = backward i t v ↔ u = Fin.last _ ∧ v = Fin.last _ := by
  constructor
  · intro h
    have e := (last_vertices i t _).2.mp ⟨⟨u, h⟩, ⟨v, rfl⟩⟩
    exact ⟨forward_injective _ _ ((h.trans e).trans (forward_last _ _).symm),
      backward_injective _ _ (e.trans (backward_last _ _).symm)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem singleton_meet_iff (hst : s ≠ t) (u : Fin (steps s t + 1)) (v : Fin (steps t s + 1)) :
    forward s t u = backward s t v ↔
      (u = 0 ∧ v = 0) ∨ (u = Fin.last _ ∧ v = Fin.last _) := by
  constructor
  · intro h
    rcases (singleton_vertices hst _).2.mp ⟨⟨u, h⟩, ⟨v, rfl⟩⟩ with e | e
    · exact Or.inl ⟨forward_injective _ _ ((h.trans e).trans (forward_zero _ _).symm),
        backward_injective _ _ (e.trans (backward_zero _ _).symm)⟩
    · exact Or.inr ⟨forward_injective _ _ ((h.trans e).trans (forward_last _ _).symm),
        backward_injective _ _ (e.trans (backward_last _ _).symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem sides_injective_of_meet {a b c d : Fin (n + 1)}
    (hm : ∀ k, k ∈ range (forward a b) ∧ k ∈ range (backward c d) → k = b ∨ k = c) :
    Function.Injective (Sum.elim (forwardSide a b) (backwardSide c d)) := by
  have hl : Function.Injective (forwardSide a b) :=
    (forward_injective a b).comp (Fin.castSucc_injective _)
  have hu : Function.Injective (backwardSide c d) :=
    (backward_injective c d).comp (Fin.succ_injective _)
  apply hl.sumElim hu
  intro x y h
  have hx := (mem_range_forwardSide a b _).mp ⟨x, h⟩
  have hy := (mem_range_backwardSide c d _).mp ⟨y, rfl⟩
  exact (hm _ ⟨hx.1, hy.1⟩).elim hx.2 hy.2

private theorem mem_sides_iff {a b c d : Fin (n + 1)} (hbc : b ≠ c)
    {tip : Fin (n + 1) → Prop}
    (hv : ∀ k, (k ∈ range (forward a b) ∨ k ∈ range (backward c d)) ∧
      (k ∈ range (forward a b) ∧ k ∈ range (backward c d) ↔ tip k))
    (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (forwardSide a b) (backwardSide c d)) ↔ (k ≠ b ∧ k ≠ c) ∨ tip k := by
  rw [Set.Sum.elim_range, mem_union, mem_range_forwardSide, mem_range_backwardSide, ← (hv k).2]
  have hb : b ∈ range (forward a b) := ⟨_, forward_last a b⟩
  have hc : c ∈ range (backward c d) := ⟨0, backward_zero c d⟩
  have := (hv k).1
  grind only

theorem first_side_partition (hs : s ≠ j) (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (forwardSide s j) (backwardSide s (j + 1))) ↔ k ≠ j := by
  rw [mem_sides_iff hs.symm (first_vertices s j)]
  grind only

theorem last_side_partition (ht : t ≠ i) (k : Fin (n + 1)) :
    k ∈ range (Sum.elim (forwardSide (i + 1) t) (backwardSide i t)) ↔ k ≠ i := by
  rw [mem_sides_iff ht (last_vertices i t)]
  grind only

theorem singleton_sides_bijective (hst : s ≠ t) :
    Function.Bijective (Sum.elim (forwardSide s t) (backwardSide s t)) := by
  refine ⟨sides_injective_of_meet (fun k hk => ((singleton_vertices hst k).2.mp hk).symm), ?_⟩
  rw [← range_eq_univ]
  apply eq_univ_of_forall
  intro k
  rw [mem_sides_iff hst.symm (singleton_vertices hst)]
  grind only

end BoundaryRun

open TerminalRefinement BoundaryRun

variable {c : ℂ} {ρ : ℝ} {θ : Fin (n + 1) → ℝ}

namespace Separator.IsSide

variable {d : Separator}

theorem terminal_off_side (hi : d.IsSide c ρ θ i) (hs : (circleMap c ρ (θ s)).im = 0) :
    s ≠ i ∧ s ≠ i + 1 := by
  have hl : circleMap c ρ (θ s) ≠ d.L :=
    fun h => d.lower.ne ((congrArg Complex.im h.symm).trans hs)
  have hu : circleMap c ρ (θ s) ≠ d.U :=
    fun h => d.upper.ne (hs.symm.trans (congrArg Complex.im h))
  rcases Sym2.eq_iff.mp hi with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨fun e => hl (e.symm ▸ h), fun e => hu (e.symm ▸ h')⟩
  · exact ⟨fun e => hu (e.symm ▸ h), fun e => hl (e.symm ▸ h')⟩

theorem first_run_counts (hj : d.IsSide c ρ θ j) (hs : circleMap c ρ (θ s) = 0) :
    0 < steps s j ∧ 0 < steps (j + 1) s ∧ steps s j + steps (j + 1) s = n := by
  obtain ⟨h, h'⟩ := hj.terminal_off_side (s := s) (by rw [hs, Complex.zero_im])
  exact first_step_counts h h'

theorem last_run_counts (hi : d.IsSide c ρ θ i) (ht : circleMap c ρ (θ t) = 1) :
    0 < steps (i + 1) t ∧ 0 < steps t i ∧ steps (i + 1) t + steps t i = n := by
  obtain ⟨h, h'⟩ := hi.terminal_off_side (s := t) (by rw [ht, Complex.one_im])
  exact last_step_counts h h'

theorem first_run_endpoints (hj : d.IsSide c ρ θ j) (hθ : Ordered θ) (hρ : 0 < ρ)
    (hs : circleMap c ρ (θ s) = 0) :
    let v k := circleMap c ρ (θ k)
    (v (forward s j 0) = 0 ∧ v (forward s j (Fin.last _)) = d.L) ∧
    (v (backward s (j + 1) 0) = 0 ∧ v (backward s (j + 1) (Fin.last _)) = d.U) := by
  have hx : ((0 : ℝ) : ℂ) ∈ polygonHull c ρ θ := by
    rw [Complex.ofReal_zero, ← hs]
    exact vertex_mem_polygonHull c ρ θ s
  obtain ⟨hl, hu⟩ := hj.exit_order hθ hρ hx d.interior.1
  simp only [forward_zero, forward_last, backward_zero, backward_last]
  exact ⟨⟨hs, hl⟩, hs, hu⟩

theorem last_run_endpoints (hi : d.IsSide c ρ θ i) (hθ : Ordered θ) (hρ : 0 < ρ)
    (ht : circleMap c ρ (θ t) = 1) :
    let v k := circleMap c ρ (θ k)
    (v (forward (i + 1) t 0) = d.L ∧ v (forward (i + 1) t (Fin.last _)) = 1) ∧
    (v (backward i t 0) = d.U ∧ v (backward i t (Fin.last _)) = 1) := by
  have hx : ((1 : ℝ) : ℂ) ∈ polygonHull c ρ θ := by
    rw [Complex.ofReal_one, ← ht]
    exact vertex_mem_polygonHull c ρ θ t
  obtain ⟨hu, hl⟩ := hi.entry_order hθ hρ hx d.interior.2
  simp only [forward_zero, forward_last, backward_zero, backward_last]
  exact ⟨⟨hl, ht⟩, hu, ht⟩

end Separator.IsSide

theorem singleton_terminals_ne (hs : circleMap c ρ (θ s) = 0) (ht : circleMap c ρ (θ t) = 1) :
    s ≠ t := by
  rintro rfl
  exact zero_ne_one (hs.symm.trans ht)

theorem singleton_run_endpoints (hs : circleMap c ρ (θ s) = 0) (ht : circleMap c ρ (θ t) = 1) :
    let v k := circleMap c ρ (θ k)
    (v (forward s t 0) = 0 ∧ v (forward s t (Fin.last _)) = 1) ∧
    (v (backward s t 0) = 0 ∧ v (backward s t (Fin.last _)) = 1) := by
  simp only [forward_zero, forward_last, backward_zero, backward_last]
  exact ⟨⟨hs, ht⟩, hs, ht⟩

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect

open Set AffineMap

namespace TerminalRefinement

variable {n : ℕ} {θ : Fin (n + 1) → ℝ}

theorem convex_polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) :
    Convex ℝ (polygonHull c ρ θ) :=
  convex_convexHull ℝ _

theorem chord_subset_polygonHull (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    segment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) ⊆ polygonHull c ρ θ :=
  (convex_polygonHull c ρ θ).segment_subset (vertex_mem_polygonHull c ρ θ i)
    (vertex_mem_polygonHull c ρ θ j)

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

theorem ofReal_image_Icc_eq_segment {u v : ℝ} (h : u ≤ v) :
    Complex.ofReal '' Icc u v = segment ℝ (u : ℂ) (v : ℂ) := by
  rw [← segment_eq_Icc h]
  exact image_segment ℝ Complex.ofRealLI.toLinearMap.toAffineMap u v

theorem ofReal_image_Ioo_eq_openSegment {u v : ℝ} (h : u < v) :
    Complex.ofReal '' Ioo u v = openSegment ℝ (u : ℂ) (v : ℂ) := by
  rw [← openSegment_eq_Ioo h]
  exact image_openSegment ℝ Complex.ofRealLI.toLinearMap.toAffineMap u v

end SaturatedPrice

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set TerminalRefinement

structure AuxiliaryCell (a b : Option Separator) where
  n : ℕ
  size : 3 ≤ n + 1
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  θ : Fin (n + 1) → ℝ
  ordered : Ordered θ
  entry : Fin (n + 1)
  exit : Fin (n + 1)
  entryAt : a.elim (circleMap center radius (θ entry) = 0)
    (fun d => d.IsSide center radius θ entry)
  exitAt : b.elim (circleMap center radius (θ exit) = 1)
    (fun d => d.IsSide center radius θ exit)
  lt : a.elim 0 Separator.u < b.elim 1 Separator.u

namespace AuxiliaryCell

open BoundaryRun

variable {a b : Option Separator} {d : Separator} (C : AuxiliaryCell a b)

abbrev Vertex := Fin (C.n + 1)

instance instNeZero : NeZero C.n := by
  have := C.size
  exact NeZero.of_pos (by omega)

def vertex (k : C.Vertex) : ℂ := circleMap C.center C.radius (C.θ k)

def hull : Set ℂ := polygonHull C.center C.radius C.θ

theorem vertex_injective : Function.Injective C.vertex :=
  C.ordered.vertices_injective C.center C.radius_pos

theorem vertex_mem (k : C.Vertex) : C.vertex k ∈ C.hull :=
  vertex_mem_polygonHull _ _ _ k

theorem entrySide (D : AuxiliaryCell (some d) b) :
    d.IsSide D.center D.radius D.θ D.entry := D.entryAt

theorem exitSide (D : AuxiliaryCell a (some d)) :
    d.IsSide D.center D.radius D.θ D.exit := D.exitAt

theorem source_eq (D : AuxiliaryCell none b) : D.vertex D.entry = 0 := D.entryAt

theorem target_eq (D : AuxiliaryCell a none) : D.vertex D.exit = 1 := D.exitAt

theorem entry_mem : Complex.ofReal (a.elim 0 Separator.u) ∈ C.hull := by
  cases a with
  | none =>
    simpa only [Option.elim_none, Complex.ofReal_zero, C.source_eq] using C.vertex_mem C.entry
  | some d => exact C.entrySide.mem_polygonHull

theorem exit_mem : Complex.ofReal (b.elim 1 Separator.u) ∈ C.hull := by
  cases b with
  | none =>
    simpa only [Option.elim_none, Complex.ofReal_one, C.target_eq] using C.vertex_mem C.exit
  | some d => exact C.exitSide.mem_polygonHull

theorem segment_subset :
    segment ℝ (Complex.ofReal (a.elim 0 Separator.u)) (Complex.ofReal (b.elim 1 Separator.u)) ⊆
      C.hull :=
  (convex_polygonHull _ _ _).segment_subset C.entry_mem C.exit_mem

theorem source_off_exit (D : AuxiliaryCell none (some d)) :
    D.entry ≠ D.exit ∧ D.entry ≠ D.exit + 1 :=
  D.exitSide.terminal_off_side (s := D.entry) (by rw [D.entryAt, Complex.zero_im])

theorem target_off_entry (D : AuxiliaryCell (some d) none) :
    D.exit ≠ D.entry ∧ D.exit ≠ D.entry + 1 :=
  D.entrySide.terminal_off_side (s := D.exit) (by rw [D.exitAt, Complex.one_im])

theorem entry_ne_exit : C.entry ≠ C.exit := by
  cases a <;> cases b
  · exact singleton_terminals_ne C.source_eq C.target_eq
  · exact C.source_off_exit.1
  · exact C.target_off_entry.1.symm
  · exact (C.entrySide.entry_exit_order C.ordered C.radius_pos C.exitSide C.lt).1

abbrev lowerStart := a.elim C.entry (fun _ => C.entry + 1)

abbrev upperEnd := b.elim C.exit (fun _ => C.exit + 1)

abbrev lowerSteps := steps C.lowerStart C.exit
abbrev upperSteps := steps C.upperEnd C.entry

abbrev lower := forward C.lowerStart C.exit
abbrev upper := backward C.entry C.upperEnd

def lowerPoint (x : Fin (C.lowerSteps + 1)) : ℂ := C.vertex (C.lower x)
def upperPoint (y : Fin (C.upperSteps + 1)) : ℂ := C.vertex (C.upper y)

theorem lower_injective : Function.Injective C.lower := forward_injective _ _

theorem upper_injective : Function.Injective C.upper := backward_injective _ _

@[simp] theorem lower_zero : C.lower 0 = C.lowerStart := forward_zero _ _

@[simp] theorem lower_last : C.lower (Fin.last _) = C.exit := forward_last _ _

@[simp] theorem upper_zero : C.upper 0 = C.entry := backward_zero _ _

@[simp] theorem upper_last : C.upper (Fin.last _) = C.upperEnd := backward_last _ _

theorem lower_step (x : Fin C.lowerSteps) : C.lower x.succ = C.lower x.castSucc + 1 :=
  forward_step _ _ x

theorem upper_step (y : Fin C.upperSteps) : C.upper y.succ + 1 = C.upper y.castSucc :=
  backward_step _ _ y

theorem run_endpoints :
    (C.lowerPoint 0 = a.elim 0 Separator.L ∧ C.lowerPoint (Fin.last _) = b.elim 1 Separator.L) ∧
    (C.upperPoint 0 = a.elim 0 Separator.U ∧ C.upperPoint (Fin.last _) = b.elim 1 Separator.U) := by
  cases a <;> cases b
  · exact singleton_run_endpoints C.source_eq C.target_eq
  · exact C.exitSide.first_run_endpoints C.ordered C.radius_pos C.source_eq
  · exact C.entrySide.last_run_endpoints C.ordered C.radius_pos C.target_eq
  · exact C.entrySide.run_endpoints C.ordered C.radius_pos C.exitSide C.lt

@[simp] theorem lowerPoint_zero : C.lowerPoint 0 = a.elim 0 Separator.L :=
  C.run_endpoints.1.1

@[simp] theorem lowerPoint_last : C.lowerPoint (Fin.last _) = b.elim 1 Separator.L :=
  C.run_endpoints.1.2

@[simp] theorem upperPoint_zero : C.upperPoint 0 = a.elim 0 Separator.U :=
  C.run_endpoints.2.1

@[simp] theorem upperPoint_last : C.upperPoint (Fin.last _) = b.elim 1 Separator.U :=
  C.run_endpoints.2.2

theorem lowerSteps_eq_zero_iff : C.lowerSteps = 0 ↔ a.elim 0 Separator.L = b.elim 1 Separator.L := by
  rw [← C.lowerPoint_zero, ← C.lowerPoint_last, lowerPoint, lowerPoint,
    C.vertex_injective.eq_iff, C.lower_zero, C.lower_last]
  exact steps_eq_zero_iff _ _

theorem upperSteps_eq_zero_iff : C.upperSteps = 0 ↔ a.elim 0 Separator.U = b.elim 1 Separator.U := by
  rw [← C.upperPoint_zero, ← C.upperPoint_last, upperPoint, upperPoint,
    C.vertex_injective.eq_iff, C.upper_zero, C.upper_last]
  exact (steps_eq_zero_iff _ _).trans eq_comm

def separatorCount (a b : Option Separator) : ℕ := a.isSome.toNat + b.isSome.toNat

theorem steps_total : C.lowerSteps + C.upperSteps + separatorCount a b = C.n + 1 := by
  cases a <;> cases b
  · exact steps_add_of_ne C.entry_ne_exit
  · exact congrArg Nat.succ (C.exitSide.first_run_counts C.source_eq).2.2
  · exact congrArg Nat.succ (C.entrySide.last_run_counts C.target_eq).2.2
  · exact InternalRuns.steps_total C.entry_ne_exit

theorem advance : 0 < C.lowerSteps ∨ 0 < C.upperSteps := by
  have hs : separatorCount a b ≤ 2 := by cases a <;> cases b <;> simp [separatorCount]
  have := C.steps_total
  have := C.size
  omega

theorem terminal_steps_pos (h : a = none ∨ b = none) :
    0 < C.lowerSteps ∧ 0 < C.upperSteps := by
  cases a <;> cases b
  · exact ⟨(steps_pos_iff _ _).mpr C.entry_ne_exit, (steps_pos_iff _ _).mpr C.entry_ne_exit.symm⟩
  · obtain ⟨hl, hu, _⟩ := C.exitSide.first_run_counts C.source_eq
    exact ⟨hl, hu⟩
  · obtain ⟨hl, hu, _⟩ := C.entrySide.last_run_counts C.target_eq
    exact ⟨hl, hu⟩
  · simp at h

theorem vertices (k : C.Vertex) : k ∈ range C.lower ∨ k ∈ range C.upper := by
  cases a <;> cases b
  · exact (singleton_vertices C.entry_ne_exit k).1
  · exact (first_vertices C.entry C.exit k).1
  · exact (last_vertices C.entry C.exit k).1
  · exact or_iff_not_imp_left.mpr (InternalRuns.vertex_partition C.entry_ne_exit k).mpr

theorem meet_iff (x : Fin (C.lowerSteps + 1)) (y : Fin (C.upperSteps + 1)) :
    C.lower x = C.upper y ↔
      (a = none ∧ x = 0 ∧ y = 0) ∨ (b = none ∧ x = Fin.last _ ∧ y = Fin.last _) := by
  cases a <;> cases b <;>
    simp only [reduceCtorEq, true_and, false_and, false_or, or_false, iff_false]
  · exact singleton_meet_iff C.entry_ne_exit x y
  · exact first_meet_iff (s := C.entry) (j := C.exit) x y
  · exact last_meet_iff (i := C.entry) (t := C.exit) x y
  · exact fun h => (InternalRuns.vertex_partition C.entry_ne_exit _).mp ⟨y, rfl⟩ ⟨x, h⟩

abbrev Step := Fin C.lowerSteps ⊕ Fin C.upperSteps

def sideStart : C.Step → C.Vertex :=
  Sum.elim (forwardSide C.lowerStart C.exit) (backwardSide C.entry C.upperEnd)

@[simp] theorem sideStart_lower (x : Fin C.lowerSteps) :
    C.sideStart (.inl x) = C.lower x.castSucc := rfl

@[simp] theorem sideStart_upper (y : Fin C.upperSteps) :
    C.sideStart (.inr y) = C.upper y.succ := rfl

theorem sideStart_injective : Function.Injective C.sideStart := by
  apply sides_injective_of_meet
  rintro _ ⟨⟨x, rfl⟩, ⟨y, h⟩⟩
  rcases (C.meet_iff x y).mp h.symm with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact Or.inr (h.symm.trans C.upper_zero)
  · exact Or.inl C.lower_last

theorem mem_range_sideStart (k : C.Vertex) :
    k ∈ range C.sideStart ↔ (a = none ∨ k ≠ C.entry) ∧ (b = none ∨ k ≠ C.exit) := by
  cases a <;> cases b <;>
    simp only [reduceCtorEq, true_or, false_or, true_and, and_true, iff_true]
  · exact (singleton_sides_bijective C.entry_ne_exit).2 k
  · exact first_side_partition C.entry_ne_exit k
  · exact last_side_partition C.entry_ne_exit.symm k
  · exact InternalRuns.side_partition C.entry_ne_exit k

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

variable {R : SideReading} {P : ℝ}

def entryAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : SideReading) (X A B Y : E) (a b : ℝ) : ℝ :=
  R (dist A B) a b (∠ A X B) (dist Y A / dist A B)

theorem TriangleComparison.complex (hc : TriangleComparison P R)
    {A B C : ℂ} (hn : ¬ Collinear ℝ ({A, B, C} : Set ℂ))
    {a b c : ℝ} (hAB : |b - a| ≤ dist A B) (hBC : |c - b| ≤ dist B C)
    (hAC : |c - a| ≤ dist A C) {Y Z : ℂ} (hy : Y ∈ segment ℝ A B)
    (hz : Z ∈ segment ℝ A C) :
    exitAt R B A C Z a c - entryAt R C A B Y a b ≤ P * dist Z Y := by
  let e : ℂ →ᵃⁱ[ℝ] Point := Complex.orthonormalBasisOneI.repr.toLinearIsometry.toAffineIsometry
  have hn' : ¬ Collinear ℝ ({e A, e B, e C} : Set Point) := by
    simpa only [collinear_iff_eq_or_eq_or_sin_eq_zero, e.map_eq_iff, e.angle_map] using hn
  have hseg {U V W : ℂ} (hw : W ∈ segment ℝ U V) : e W ∈ segment ℝ (e U) (e V) :=
    ((mem_segment_iff_wbtw.mp hw).map e.toAffineMap).mem_segment
  have h := hc hn' (hAB.trans_eq (e.dist_map A B).symm) (hBC.trans_eq (e.dist_map B C).symm)
    (hAC.trans_eq (e.dist_map A C).symm) (hseg hy) (hseg hz)
  simpa only [exitAt, entryAt, e.dist_map, e.angle_map] using h

section Reversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B Y : E}

theorem chord_fractions (hne : A ≠ B) (hy : Y ∈ segment ℝ A B) :
    dist Y A / dist A B ∈ Icc (0 : ℝ) 1 ∧
    dist Y B / dist B A = 1 - dist Y A / dist A B := by
  have hd := dist_pos.mpr hne
  have he := dist_add_dist_of_mem_segment hy
  refine ⟨⟨div_nonneg dist_nonneg dist_nonneg, (div_le_one hd).mpr ?_⟩, ?_⟩
  · rw [_root_.dist_comm Y, ← he]
    exact le_add_of_nonneg_right dist_nonneg
  · rw [_root_.dist_comm B, one_sub_div hd.ne', _root_.dist_comm Y A, eq_sub_of_add_eq' he]

theorem OrientationIndependent.reverse_at (hr : OrientationIndependent R)
    (hne : A ≠ B) {a b φ : ℝ} (hab : |b - a| ≤ dist A B) (hφ : φ ∈ Ioo 0 π)
    (hy : Y ∈ segment ℝ A B) :
    R (dist B A) b a φ (dist Y B / dist B A) =
      R (dist A B) a b φ (dist Y A / dist A B) := by
  obtain ⟨hf, hrev⟩ := chord_fractions hne hy
  rw [hrev, _root_.dist_comm B]
  exact hr (dist_pos.mpr hne) hab hφ hf

end Reversal

section Diagonal

variable {ι : Type*} {v : ι → ℂ} {h : ι → ℝ} {A B C D E F : ι} {Y Z W : ℂ}

structure TriangleBounds (v : ι → ℂ) (h : ι → ℝ) (A B C : ι) : Prop where
  noncollinear : ¬ Collinear ℝ ({v A, v B, v C} : Set ℂ)
  ab : |h B - h A| ≤ dist (v A) (v B)
  bc : |h C - h B| ≤ dist (v B) (v C)
  ac : |h C - h A| ≤ dist (v A) (v C)

theorem segment_eq_of_pair (v : ι → ℂ) (hs : s(A, C) = s(D, E)) :
    segment ℝ (v A) (v C) = segment ℝ (v D) (v E) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

theorem TriangleBounds.distinct (hu : TriangleBounds v h A B C) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C :=
  ⟨fun e => ne₁₂_of_not_collinear hu.noncollinear (congrArg v e),
   fun e => ne₁₃_of_not_collinear hu.noncollinear (congrArg v e),
   fun e => ne₂₃_of_not_collinear hu.noncollinear (congrArg v e)⟩

theorem TriangleBounds.comparison (hu : TriangleBounds v h A B C)
    (hc : TriangleComparison P R) (hy : Y ∈ segment ℝ (v A) (v B))
    (hz : Z ∈ segment ℝ (v A) (v C)) :
    exitAt R (v B) (v A) (v C) Z (h A) (h C) -
      entryAt R (v C) (v A) (v B) Y (h A) (h B) ≤ P * dist Z Y :=
  hc.complex hu.noncollinear hu.ab hu.bc hu.ac hy hz

theorem OrientationIndependent.diagonal_eq (hr : OrientationIndependent R)
    (hn : ¬ Collinear ℝ ({v A, v B, v C} : Set ℂ)) (hac : |h C - h A| ≤ dist (v A) (v C))
    (hs : s(A, C) = s(D, E))
    (ht : ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hz : Z ∈ segment ℝ (v A) (v C)) :
    exitAt R (v B) (v A) (v C) Z (h A) (h C) =
      entryAt R (v F) (v D) (v E) Z (h D) (h E) := by
  rw [exitAt, entryAt, eq_sub_of_add_eq' ht]
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hr.reverse_at (ne₁₃_of_not_collinear hn) hac
      ⟨sub_pos.mpr (angle_lt_pi_of_not_collinear hn),
        sub_lt_self _ (angle_pos_of_not_collinear hn)⟩ hz).symm

theorem comparison_trans {a b c : ℝ} (hb : Wbtw ℝ Y Z W)
    (h₁ : b - a ≤ P * dist Z Y) (h₂ : c - b ≤ P * dist W Z) :
    c - a ≤ P * dist W Y := by
  simpa only [sub_add_sub_cancel, ← mul_add, hb.symm.dist_add_dist] using add_le_add h₂ h₁

theorem TriangleComparison.across_diagonal (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) (hu : TriangleBounds v h A B C)
    (hv : TriangleBounds v h D E F) (hs : s(A, C) = s(D, E))
    (ht : ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hy : Y ∈ segment ℝ (v A) (v B)) (hz : Z ∈ segment ℝ (v A) (v C))
    (hw : W ∈ segment ℝ (v D) (v F)) (hb : Wbtw ℝ Y Z W) :
    exitAt R (v E) (v D) (v F) W (h D) (h F) -
      entryAt R (v C) (v A) (v B) Y (h A) (h B) ≤ P * dist W Y := by
  have h₁ := hu.comparison hc hy hz
  rw [hr.diagonal_eq hu.noncollinear hu.ac hs ht hz] at h₁
  exact comparison_trans hb h₁ (hv.comparison hc ((segment_eq_of_pair v hs) ▸ hz) hw)

end Diagonal

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {i j A B C D E F : Fin (n + 1)}
  {ρ x y : ℝ}

theorem mark_mem_of_pair (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ)
    (hs : s(A, B) = s(i, i + 1)) (hx : x ∈ Icc 0 1) :
    mark c ρ θ i x ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)) := by
  rw [segment_eq_of_pair (fun k => circleMap c ρ (θ k)) hs]
  exact lineMap_mem_segment ℝ _ _ hx

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem angle_eq_oppositeAngle_of_pair (hs : s(A, B) = s(i, i + 1))
    (hCA : C ≠ A) (hCB : C ≠ B) :
    ∠ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)) (circleMap c ρ (θ B)) =
      oppositeAngle θ i := by
  rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst A B
  · exact hθ.angle_eq_oppositeAngle c hρ hCA hCB
  · rw [angle_comm]
    exact hθ.angle_eq_oppositeAngle c hρ hCB hCA

variable [NeZero n]

variable (hh : SideBounds ρ θ h) (hr : OrientationIndependent R)
include hh hr

theorem reading_at_mark (hs : s(A, B) = s(i, i + 1)) (hx : x ∈ Icc 0 1)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    let v k := circleMap c ρ (θ k)
    R (dist (v A) (v B)) (h A) (h B) φ (dist (mark c ρ θ i x) (v A) / dist (v A) (v B)) =
      sideValue R ρ θ h i φ x := by
  dsimp only
  have hd := hθ.dist_eq_chord c hρ i
  have hne := dist_pos.mp ((chord_pos hρ (hθ.gap_mem i)).trans_eq hd.symm)
  have hrev := hr.reverse_at hne ((hθ.sideBounds_iff c hρ h).mp hh i) hφ
    (mark_mem_of_pair c ρ θ rfl hx)
  rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst A B
  · rw [hθ.fraction_mark c hρ i hx, hd]
    rfl
  · rw [hrev, hθ.fraction_mark c hρ i hx, hd]
    rfl

theorem readings_mark (hs : s(A, B) = s(i, i + 1))
    (hCA : C ≠ A) (hCB : C ≠ B) (hx : x ∈ Icc 0 1) :
    let v k := circleMap c ρ (θ k)
    let Y := mark c ρ θ i x
    entryAt R (v C) (v A) (v B) Y (h A) (h B) = sideValue R ρ θ h i (oppositeAngle θ i) x ∧
    exitAt R (v C) (v A) (v B) Y (h A) (h B) = sideValue R ρ θ h i (π - oppositeAngle θ i) x := by
  dsimp only [entryAt, exitAt]
  rw [hθ.angle_eq_oppositeAngle_of_pair c hρ hs hCA hCB]
  have ha := hθ.oppositeAngle_mem i
  exact ⟨hθ.reading_at_mark c hρ hh hr hs hx ha,
    hθ.reading_at_mark c hρ hh hr hs hx ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩⟩

variable (hc : TriangleComparison P R)
include hc

theorem comparison_one_face (hu : TriangleBounds (fun k => circleMap c ρ (θ k)) h A B C)
    (hi : s(A, B) = s(i, i + 1)) (hj : s(A, C) = s(j, j + 1))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  obtain ⟨hab, hac, hbc⟩ := hu.distinct
  rw [← (hθ.readings_mark c hρ hh hr hi hac.symm hbc.symm hx).1,
    ← (hθ.readings_mark c hρ hh hr hj hab.symm hbc hy).2]
  exact hu.comparison hc (mark_mem_of_pair c ρ θ hi hx) (mark_mem_of_pair c ρ θ hj hy)

theorem comparison_two_faces (hu : TriangleBounds (fun k => circleMap c ρ (θ k)) h A B C)
    (hv : TriangleBounds (fun k => circleMap c ρ (θ k)) h D E F)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (hj : s(D, F) = s(j, j + 1))
    (ht : let v k := circleMap c ρ (θ k)
          ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) {Z : ℂ}
    (hz : Z ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hb : Wbtw ℝ (mark c ρ θ i x) Z (mark c ρ θ j y)) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  obtain ⟨_, hac, hbc⟩ := hu.distinct
  obtain ⟨hde, _, hef⟩ := hv.distinct
  rw [← (hθ.readings_mark c hρ hh hr hi hac.symm hbc.symm hx).1,
    ← (hθ.readings_mark c hρ hh hr hj hde.symm hef hy).2]
  exact hc.across_diagonal hr hu hv hs ht (mark_mem_of_pair c ρ θ hi hx) hz
    (mark_mem_of_pair c ρ θ hj hy) hb

end Ordered

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

section Arcs

variable {ι : Type*} [LinearOrder ι] {i j k l a b : ι}

def OppositeArcs (i j k l : ι) : Prop :=
  (k ∈ uIoo i j ∧ l ∉ uIcc i j) ∨ (l ∈ uIoo i j ∧ k ∉ uIcc i j)

namespace OppositeArcs

instance (i j k l : ι) : Decidable (OppositeArcs i j k l) := by
  unfold OppositeArcs uIoo uIcc
  infer_instance

theorem symm (ho : OppositeArcs i j k l) : OppositeArcs i j l k :=
  Or.symm ho

theorem swap (ho : OppositeArcs i j k l) : OppositeArcs j i k l := by
  rwa [OppositeArcs, uIoo_comm, uIcc_comm]

theorem of_pair (ho : OppositeArcs i j k l) (hs : s(i, j) = s(a, b)) :
    OppositeArcs a b k l := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ho
  · exact ho.swap

theorem distinct (ho : OppositeArcs i j k l) : i ≠ k ∧ i ≠ j ∧ k ≠ j := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [OppositeArcs] at ho

end OppositeArcs

end Arcs

theorem label_bound_of_pair {ι : Type*} {a b d e : ι} (v : ι → ℂ) {g : ι → ℝ}
    (hs : s(a, b) = s(d, e)) (hab : |g b - g a| ≤ dist (v a) (v b)) :
    |g e - g d| ≤ dist (v d) (v e) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · rwa [abs_sub_comm, _root_.dist_comm]

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ : ℝ}
  {i j k l A B C D E F : Fin (n + 1)}

namespace Ordered

variable (hθ : Ordered θ)
include hθ

theorem subpolygon {m : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : StrictMono f) :
    Ordered (θ ∘ f) :=
  ⟨hθ.1.comp hf, (hθ.angle_mem (f (Fin.last m))).2.trans_le
    (add_le_add_left (hθ.angle_mem (f 0)).1 _)⟩

theorem triple (hij : i < j) (hjk : j < k) : Ordered (θ ∘ ![i, j, k]) := by
  apply hθ.subpolygon
  apply Fin.strictMono_iff_lt_succ.mpr
  intro t
  fin_cases t
  · exact hij
  · exact hjk

variable (c : ℂ) (hρ : 0 < ρ)
include hρ

theorem angle_of_outside (hij : i < j) (hk : k < i ∨ j < k) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) =
      (θ j - θ i) / 2 := by
  rcases hk with hki | hjk
  · exact (hθ.triple hki hij).angle_eq_oppositeAngle c hρ (i := 1) (j := 0)
      (by decide) (by decide)
  · exact (hθ.triple hij hjk).angle_eq_oppositeAngle c hρ (i := 0) (j := 2)
      (by decide) (by decide)

theorem angle_of_inside (hik : i < k) (hkj : k < j) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) =
      π - (θ j - θ i) / 2 := by
  rw [angle_comm]
  refine ((hθ.triple hik hkj).angle_eq_oppositeAngle c hρ (i := 2) (j := 1)
    (by decide) (by decide)).trans ?_
  change (θ i + 2 * π - θ j) / 2 = _
  ring

open scoped Classical in
theorem angle_chord (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) =
      if k ∈ uIoo i j then π - |θ j - θ i| / 2 else |θ j - θ i| / 2 := by
  wlog hlt : i < j generalizing i j
  · rw [angle_comm, uIoo_comm, abs_sub_comm]
    exact this hij.symm hkj hki (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  rw [uIoo_of_lt hlt, abs_of_pos (sub_pos.mpr (hθ.1 hlt))]
  split
  next hk => exact hθ.angle_of_inside c hρ hk.1 hk.2
  next hk =>
    apply hθ.angle_of_outside c hρ hlt
    exact (lt_or_gt_of_ne hki).imp_right fun hik =>
      (lt_or_gt_of_ne hkj).resolve_left fun hkj' => hk ⟨hik, hkj'⟩

theorem inscribedAngle_mem (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) ∈ Ioo 0 π := by
  have hlo := half_pos (abs_pos.mpr (sub_ne_zero.mpr (hθ.1.injective.ne hij.symm)))
  have hhi : |θ j - θ i| / 2 < π := by
    rw [div_lt_iff₀ two_pos, abs_sub_lt_iff]
    constructor <;> linarith only [(hθ.angle_mem i).1, (hθ.angle_mem i).2,
      (hθ.angle_mem j).1, (hθ.angle_mem j).2]
  rw [hθ.angle_chord c hρ hij hki hkj]
  split
  · exact ⟨sub_pos.mpr hhi, sub_lt_self _ hlo⟩
  · exact ⟨hlo, hhi⟩

theorem not_collinear (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    let v t := circleMap c ρ (θ t)
    ¬ Collinear ℝ ({v A, v B, v C} : Set ℂ) := by
  have hv := hθ.vertices_injective c hρ
  have ht := hθ.inscribedAngle_mem c hρ hac hab.symm hbc
  dsimp only
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  exact not_or_intro (hv.ne hab) (not_or_intro (hv.ne hbc.symm) (not_or_intro ht.1.ne' ht.2.ne))

theorem angle_at_succ (hi : i ≠ i + 1 + 1) :
    let v t := circleMap c ρ (θ t)
    ∠ (v i) (v (i + 1)) (v (i + 1 + 1)) = π - (gap θ i + gap θ (i + 1)) / 2 := by
  have h₁ : i + 1 ≠ i := fun e => hi (by rw [e, e])
  have h₂ : i + 1 + 1 ≠ i + 1 := fun e => h₁ (add_right_cancel e)
  have hs := angle_add_angle_add_angle_eq_pi (circleMap c ρ (θ (i + 1 + 1)))
    ((hθ.vertices_injective c hρ).ne h₁)
  dsimp only at hs ⊢
  rw [angle_comm _ (circleMap c ρ (θ (i + 1 + 1))), angle_comm _ (circleMap c ρ (θ i)),
    hθ.angle_eq_oppositeAngle c hρ hi.symm h₂,
    hθ.angle_eq_oppositeAngle c hρ h₁.symm hi] at hs
  unfold oppositeAngle at hs
  linarith only [hs]

theorem angle_add_angle_eq_pi (ho : OppositeArcs i j k l) :
    let v t := circleMap c ρ (θ t)
    ∠ (v i) (v k) (v j) + ∠ (v i) (v l) (v j) = π := by
  obtain ⟨hik, hij, hkj⟩ := ho.distinct
  obtain ⟨hil, _, hlj⟩ := ho.symm.distinct
  dsimp only
  rw [hθ.angle_chord c hρ hij hik.symm hkj, hθ.angle_chord c hρ hij hil.symm hlj]
  rcases ho with ⟨hk, hl⟩ | ⟨hl, hk⟩
  · rw [if_pos hk, if_neg (notMem_subset uIoo_subset_uIcc_self hl), sub_add_cancel]
  · rw [if_neg (notMem_subset uIoo_subset_uIcc_self hk), if_pos hl, add_sub_cancel]

theorem angle_add_angle_eq_pi_of_pair (hs : s(A, C) = s(D, E)) (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hθ.angle_add_angle_eq_pi c hρ ho
  · dsimp only
    rw [angle_comm _ (circleMap c ρ (θ F))]
    exact hθ.angle_add_angle_eq_pi c hρ ho

variable [NeZero n] (hh : SideBounds ρ θ h)
include hh

theorem side_bound_of_pair (hi : s(A, B) = s(i, i + 1)) :
    |h B - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ B)) :=
  label_bound_of_pair (fun t => circleMap c ρ (θ t)) hi.symm ((hθ.sideBounds_iff c hρ h).mp hh i)

theorem comparison_two_faces_of_oppositeArcs {P x y : ℝ} {R : SideReading}
    (hr : OrientationIndependent R) (hc : TriangleComparison P R)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (hj : s(D, F) = s(j, j + 1))
    (ho : OppositeArcs A C B F)
    (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
    (hac : |h C - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hef : |h F - h E| ≤ dist (circleMap c ρ (θ E)) (circleMap c ρ (θ F)))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) {Z : ℂ}
    (hz : Z ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hb : Wbtw ℝ (mark c ρ θ i x) Z (mark c ρ θ j y)) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let v t := circleMap c ρ (θ t)
  obtain ⟨hAB, hAC, hBC⟩ := ho.distinct
  obtain ⟨hDF, hDE, hFE⟩ := (ho.symm.of_pair hs).distinct
  have hu : TriangleBounds v h A B C :=
    ⟨hθ.not_collinear c hρ hAB hAC hBC, hθ.side_bound_of_pair c hρ hh hi, hbc, hac⟩
  have hv : TriangleBounds v h D E F :=
    ⟨hθ.not_collinear c hρ hDE hDF hFE.symm, label_bound_of_pair v hs hac, hef,
      hθ.side_bound_of_pair c hρ hh hj⟩
  exact hθ.comparison_two_faces c hρ hh hr hc hu hv hi hs hj
    (hθ.angle_add_angle_eq_pi_of_pair c hρ hs ho) hx hy hz hb

end Ordered

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.DevelopedTriangle

open Real Set EuclideanGeometry TerminalRefinement SegmentNormalization

variable (t : Affine.Triangle ℝ ℂ)

def argument (i : Fin 3) : ℝ := (t.points i - t.circumcenter).arg

theorem circleMap_argument (i : Fin 3) :
    circleMap t.circumcenter t.circumradius (argument t i) = t.points i := by
  rw [← sub_left_inj (a := t.circumcenter), circleMap_sub_center,
    ← t.dist_circumcenter_eq_circumradius i, dist_eq_norm, argument, circleMap_zero_norm_arg]

theorem argument_injective : Function.Injective (argument t) := by
  intro i j h
  apply t.independent.injective
  rw [← circleMap_argument t i, ← circleMap_argument t j, h]

def perm : Equiv.Perm (Fin 3) := Tuple.sort (argument t)

def angles : Fin 3 → ℝ := argument t ∘ perm t

theorem ordered : Ordered (angles t) := by
  refine ⟨(Tuple.monotone_sort _).strictMono_of_injective
    ((argument_injective t).comp (perm t).injective), ?_⟩
  have hlo : -π < angles t 0 := Complex.neg_pi_lt_arg _
  have hhi : angles t (Fin.last 2) ≤ π := Complex.arg_le_pi _
  linarith only [hlo, hhi]

theorem circleMap_angles (r : Fin 3) :
    circleMap t.circumcenter t.circumradius (angles t r) = t.points (perm t r) :=
  circleMap_argument t _

theorem circleMap_angles_symm (i : Fin 3) :
    circleMap t.circumcenter t.circumradius (angles t ((perm t).symm i)) = t.points i := by
  rw [circleMap_angles, Equiv.apply_symm_apply]

variable {i j k : Fin 3}

def side (i j : Fin 3) : Fin 3 :=
  let a := (perm t).symm i
  let b := (perm t).symm j
  if a + 1 = b then a else b

private theorem step_iff {a b : Fin 3} (hab : a ≠ b) (r : Fin 3) :
    s(a, b) = s(r, r + 1) ↔ r = if a + 1 = b then a else b := by
  simp only [Sym2.eq_iff]
  decide +revert

private theorem step_ne : ∀ r : Fin 3, r ≠ r + 1 := by decide

theorem side_indices (hij : i ≠ j) :
    s((perm t).symm i, (perm t).symm j) = s(side t i j, side t i j + 1) :=
  (step_iff ((perm t).symm.injective.ne hij) _).mpr rfl

theorem side_iff (hij : i ≠ j) (r : Fin 3) :
    s(perm t r, perm t (r + 1)) = s(i, j) ↔ r = side t i j := by
  rw [eq_comm, ← (Sym2.map.injective (perm t).symm.injective).eq_iff,
    Sym2.map_mk, Sym2.map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact step_iff ((perm t).symm.injective.ne hij) _

theorem side_points_iff (hij : i ≠ j) (r : Fin 3) :
    s(t.points (perm t r), t.points (perm t (r + 1))) = s(t.points i, t.points j) ↔
      r = side t i j := by
  rw [← Sym2.map_mk t.points, ← Sym2.map_mk t.points,
    (Sym2.map.injective t.independent.injective).eq_iff, side_iff t hij]

theorem oppositeAngle_side (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    oppositeAngle (angles t) (side t i j) = ∠ (t.points i) (t.points k) (t.points j) := by
  rw [← (ordered t).angle_eq_oppositeAngle_of_pair t.circumcenter t.circumradius_pos
    (side_indices t hij) ((perm t).symm.injective.ne hki) ((perm t).symm.injective.ne hkj),
    circleMap_angles_symm, circleMap_angles_symm, circleMap_angles_symm]

theorem sideBounds_iff (h : Fin 3 → ℝ) :
    SideBounds t.circumradius (angles t) (h ∘ perm t) ↔
      ∀ i j : Fin 3, i ≠ j → |h j - h i| ≤ dist (t.points i) (t.points j) := by
  constructor
  · intro hh i j hij
    simpa only [circleMap_angles_symm, Function.comp_apply, Equiv.apply_symm_apply] using
      (ordered t).side_bound_of_pair t.circumcenter t.circumradius_pos hh (side_indices t hij)
  · intro hh
    apply ((ordered t).sideBounds_iff t.circumcenter t.circumradius_pos _).mpr
    intro r
    rw [circleMap_angles, circleMap_angles]
    exact hh _ _ ((perm t).injective.ne (step_ne r))

variable {S T A B : ℂ} {u : ℝ}

theorem normalized_vertex (S T : ℂ) (r : Fin 3) :
    circleMap (toUnit S T t.circumcenter) (t.circumradius / dist S T)
      (lifts S T (angles t) r) = toUnit S T (t.points (perm t r)) := by
  rw [lifts, ← toUnit_circleMap, circleMap_angles]

theorem normalized_oppositeAngle_side (S T : ℂ) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    oppositeAngle (lifts S T (angles t)) (side t i j) =
      ∠ (t.points i) (t.points k) (t.points j) := by
  rw [oppositeAngle_lifts, oppositeAngle_side t hij hki hkj]

def labels (S T : ℂ) (h : Fin 3 → ℝ) (r : Fin 3) : ℝ := h (perm t r) / dist S T

theorem normalized_sideBounds_iff (hST : S ≠ T) (h : Fin 3 → ℝ) :
    SideBounds (t.circumradius / dist S T) (lifts S T (angles t)) (labels t S T h) ↔
      ∀ i j : Fin 3, i ≠ j → |h j - h i| ≤ dist (t.points i) (t.points j) :=
  (sideBounds_lifts_iff hST _ _ (h ∘ perm t)).trans (sideBounds_iff t h)

theorem ne_of_crossing (p : TransverseCrossing S T A B u)
    (hp : s(t.points i, t.points j) = s(A, B)) : i ≠ j := by
  intro hij
  have h : A ≠ B := fun he => p.heights_ne (by rw [he])
  rw [hij] at hp
  rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> exact h (ha.symm.trans hb)

theorem separator_isSide_iff (p : TransverseCrossing S T A B u)
    (hp : s(t.points i, t.points j) = s(A, B)) (r : Fin 3) :
    p.separator.IsSide (toUnit S T t.circumcenter) (t.circumradius / dist S T)
      (lifts S T (angles t)) r ↔ r = side t i j := by
  rw [p.separator_isSide_iff, circleMap_angles, circleMap_angles, ← hp,
    side_points_iff t (ne_of_crossing t p hp)]

inductive Incidence (t : Affine.Triangle ℝ ℂ) (S T tip : ℂ) : Option Separator → Type where
  | terminal (i : Fin 3) (hi : t.points i = tip) : Incidence t S T tip none
  | crossed {A B : ℂ} {u : ℝ} (p : TransverseCrossing S T A B u) (i j : Fin 3)
      (hp : s(t.points i, t.points j) = s(A, B)) : Incidence t S T tip (some p.separator)

namespace Incidence

variable {t : Affine.Triangle ℝ ℂ} {tip : ℂ} {d : Option Separator}

def index : {d : Option Separator} → Incidence t S T tip d → Fin 3
  | _, .terminal i _ => (perm t).symm i
  | _, .crossed _ i j _ => side t i j

theorem normalized (e : Incidence t S T tip d) :
    d.elim (circleMap (toUnit S T t.circumcenter) (t.circumradius / dist S T)
      (lifts S T (angles t) e.index) = toUnit S T tip)
      (fun f => f.IsSide (toUnit S T t.circumcenter) (t.circumradius / dist S T)
        (lifts S T (angles t)) e.index) := by
  cases e with
  | terminal i hi =>
    rw [Option.elim_none, normalized_vertex, index, Equiv.apply_symm_apply, hi]
  | crossed p i j hp => exact (separator_isSide_iff t p hp _).mpr rfl

variable (e : Incidence t S T tip d)

theorem original_terminal (hd : d = none) (hi : t.points i = tip) :
    perm t e.index = i := by
  subst d
  cases e with
  | terminal j hj =>
    rw [index, Equiv.apply_symm_apply]
    exact t.independent.injective (hj.trans hi.symm)

variable (p : TransverseCrossing S T A B u) (hd : d = some p.separator)
  (hp : s(t.points i, t.points j) = s(A, B))
include hd hp

theorem index_of_crossing : e.index = side t i j := by
  subst d
  exact (separator_isSide_iff t p hp _).mp e.normalized

theorem original_pair : s(perm t e.index, perm t (e.index + 1)) = s(i, j) :=
  (side_iff t (ne_of_crossing t p hp) _).mpr (e.index_of_crossing p hd hp)

theorem oppositeAngle_of_crossing (hki : k ≠ i) (hkj : k ≠ j) :
    oppositeAngle (lifts S T (angles t)) e.index = ∠ (t.points i) (t.points k) (t.points j) := by
  rw [e.index_of_crossing p hd hp,
    normalized_oppositeAngle_side t S T (ne_of_crossing t p hp) hki hkj]

end Incidence

variable {a b : Option Separator} (hST : S ≠ T) (entry : Incidence t S T S a)
  (exit : Incidence t S T T b) (hlt : a.elim 0 Separator.u < b.elim 1 Separator.u)

def cell : AuxiliaryCell a b where
  n := 2
  size := le_rfl
  center := toUnit S T t.circumcenter
  radius := t.circumradius / dist S T
  radius_pos := radius_pos hST t.circumradius_pos
  θ := lifts S T (angles t)
  ordered := ordered_lifts S T (ordered t)
  entry := entry.index
  exit := exit.index
  entryAt := by simpa only [toUnit_source] using entry.normalized
  exitAt := by simpa only [toUnit_target hST] using exit.normalized
  lt := hlt

theorem cell_vertex (r : Fin 3) :
    (cell t hST entry exit hlt).vertex r = toUnit S T (t.points (perm t r)) :=
  normalized_vertex t S T r

end DelaunayDirect.SaturatedPrice.DevelopedTriangle

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice.RunGluing

variable {k : ℕ} (r : Fin k → ℕ)

theorem partialSum_last : Fin.partialSum r (Fin.last k) = ∑ i, r i := by
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]

theorem monotone_partialSum : Monotone (Fin.partialSum r) := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  rw [Fin.partialSum_succ]
  exact Nat.le_add_right _ _

def cut (a : Fin (k + 1)) : Fin ((∑ i, r i) + 1) :=
  ⟨Fin.partialSum r a, Nat.lt_succ_of_le
    ((monotone_partialSum r a.le_last).trans_eq (partialSum_last r))⟩

@[simp] theorem cut_zero : cut r 0 = 0 := Fin.ext (Fin.partialSum_zero r)

@[simp] theorem cut_last : cut r (Fin.last k) = Fin.last _ := Fin.ext (partialSum_last r)

theorem monotone_cut : Monotone (cut r) := fun _ _ h => monotone_partialSum r h

theorem val_cut_succ (i : Fin k) :
    (cut r i.succ).val = (cut r i.castSucc).val + r i :=
  Fin.partialSum_succ r i

theorem cut_step_eq_iff (i : Fin k) : cut r i.castSucc = cut r i.succ ↔ r i = 0 := by
  rw [Fin.ext_iff, val_cut_succ]
  omega

theorem cut_step_lt_iff (i : Fin k) : cut r i.castSucc < cut r i.succ ↔ 0 < r i := by
  rw [Fin.lt_def, val_cut_succ]
  omega

private theorem eq_of_adjacent {α : Type*} {f : Fin (k + 1) → α} {a b : Fin (k + 1)}
    (hab : a ≤ b) (h : ∀ m : Fin k, a ≤ m.castSucc → m.succ ≤ b → f m.castSucc = f m.succ) :
    f a = f b := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm hab (Fin.zero_le _)]
  | succ m ih =>
    rcases hab.eq_or_lt with rfl | hl
    · rfl
    have hm := Fin.le_castSucc_iff.mpr hl
    exact (ih hm fun t ht ht' => h t ht (ht'.trans m.castSucc_lt_succ.le)).trans (h m hm le_rfl)

theorem cut_eq_iff {a b : Fin (k + 1)} (hab : a ≤ b) :
    cut r a = cut r b ↔ ∀ m : Fin k, a ≤ m.castSucc → m.succ ≤ b → r m = 0 := by
  constructor
  · intro h m ha hb
    apply (cut_step_eq_iff r m).mp
    exact le_antisymm (monotone_cut r m.castSucc_lt_succ.le)
      ((monotone_cut r hb).trans (h.symm.trans_le (monotone_cut r ha)))
  · exact fun h => eq_of_adjacent hab fun m ha hb => (cut_step_eq_iff r m).mpr (h m ha hb)

def index (i : Fin k) (x : Fin (r i + 1)) : Fin ((∑ j, r j) + 1) :=
  ⟨(cut r i.castSucc).val + x.val, by
    have h := (cut r i.succ).isLt
    rw [val_cut_succ] at h
    omega⟩

theorem val_index (i : Fin k) (x : Fin (r i + 1)) :
    (index r i x).val = (∑ j with j < i, r j) + x.val := by
  change Fin.partialSum r i.castSucc + x.val = _
  rw [Fin.partialSum, List.sum_take_ofFn]
  rfl

@[simp] theorem index_zero (i : Fin k) : index r i 0 = cut r i.castSucc := by
  ext
  simp [index]

@[simp] theorem index_last (i : Fin k) : index r i (Fin.last _) = cut r i.succ :=
  Fin.ext (val_cut_succ r i).symm

theorem strictMono_index (i : Fin k) : StrictMono (index r i) := by
  intro x y h
  exact Nat.add_lt_add_left h _

theorem index_bounds (i : Fin k) (x : Fin (r i + 1)) :
    cut r i.castSucc ≤ index r i x ∧ index r i x ≤ cut r i.succ := by
  rw [← index_zero, ← index_last]
  exact ⟨(strictMono_index r i).monotone (Fin.zero_le _),
    (strictMono_index r i).monotone (Fin.le_last _)⟩

theorem index_eq_iff_of_lt {i j : Fin k} (hij : i < j)
    (x : Fin (r i + 1)) (y : Fin (r j + 1)) :
    index r i x = index r j y ↔
      x = Fin.last _ ∧ y = 0 ∧ ∀ m, i < m → m < j → r m = 0 := by
  have h := Fin.succ_le_castSucc_iff.mpr hij
  have hc := cut_eq_iff r h
  simp only [Fin.succ_le_castSucc_iff] at hc
  rw [← hc]
  have hle := monotone_cut r h
  simp only [Fin.le_def, Fin.ext_iff, index, Fin.val_last, Fin.val_zero, val_cut_succ] at hle ⊢
  omega

theorem index_join {i j : Fin k} (h : i.succ = j.castSucc) :
    index r i (Fin.last _) = index r j 0 := by
  rw [index_last, index_zero, h]

abbrev stepEquiv : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) := finSigmaFinEquiv

theorem val_stepEquiv (i : Fin k) (x : Fin (r i)) :
    (stepEquiv r ⟨i, x⟩).val = (cut r i.castSucc).val + x.val := by
  change (finSigmaFinEquiv (n := r) ⟨i, x⟩).val = ((List.ofFn r).take i.val).sum + x.val
  rw [finSigmaFinEquiv_apply, ← Fin.ofFn_take_eq_take_ofFn i.isLt.le, Fin.sum_ofFn]
  rfl

theorem index_castSucc (i : Fin k) (x : Fin (r i)) :
    index r i x.castSucc = (stepEquiv r ⟨i, x⟩).castSucc :=
  Fin.ext (val_stepEquiv r i x).symm

theorem index_succ (i : Fin k) (x : Fin (r i)) :
    index r i x.succ = (stepEquiv r ⟨i, x⟩).succ :=
  Fin.ext (congrArg Nat.succ (val_stepEquiv r i x).symm)

def locate (hk : 0 < k) : Fin ((∑ i, r i) + 1) → Σ i, Fin (r i + 1) :=
  Fin.cases ⟨⟨0, hk⟩, 0⟩ fun s =>
    let t := (stepEquiv r).symm s
    ⟨t.1, t.2.succ⟩

@[simp] theorem index_locate (hk : 0 < k) (z : Fin ((∑ i, r i) + 1)) :
    index r (locate r hk z).1 (locate r hk z).2 = z := by
  cases z using Fin.cases with
  | zero =>
    rw [locate, Fin.cases_zero, index_zero]
    exact cut_zero r
  | succ s =>
    simp only [locate, Fin.cases_succ, index_succ]
    exact congrArg Fin.succ ((stepEquiv r).apply_symm_apply s)

theorem exists_index (hk : 0 < k) (z : Fin ((∑ i, r i) + 1)) :
    ∃ i x, index r i x = z :=
  ⟨_, _, index_locate r hk z⟩

variable {α : Type*}

def Compatible (v : ∀ i, Fin (r i + 1) → α) : Prop :=
  ∀ i j : Fin k, i.succ = j.castSucc → v i (Fin.last _) = v j 0

def glue (hk : 0 < k) (v : ∀ i, Fin (r i + 1) → α) (z : Fin ((∑ i, r i) + 1)) : α :=
  v (locate r hk z).1 (locate r hk z).2

variable {r} {v : ∀ i, Fin (r i + 1) → α}

theorem Compatible.ends (hv : Compatible r v) {i j : Fin k} (hij : i < j)
    (hz : ∀ m, i < m → m < j → r m = 0) : v i (Fin.last _) = v j 0 := by
  let f : Fin (k + 1) → α := Fin.cases (v i 0) fun m => v m (Fin.last _)
  have hend (m : Fin k) : f m.succ = v m (Fin.last _) := Fin.cases_succ m
  have hstart (m : Fin k) (hm : i < m) : f m.castSucc = v m 0 := by
    rcases Fin.eq_zero_or_eq_succ m.castSucc with h | ⟨p, h⟩
    · have hzero : m.val = 0 := congrArg Fin.val h
      omega
    rw [h, hend, hv p m h.symm]
  rw [← hend i, ← hstart j hij]
  refine eq_of_adjacent (Fin.succ_le_castSucc_iff.mpr hij) ?_
  intro m hm hm'
  rw [Fin.succ_le_castSucc_iff] at hm hm'
  rw [hstart m hm, hend]
  exact congrArg (v m) (Fin.ext (hz m hm hm').symm)

theorem Compatible.eq_of_index_eq (hv : Compatible r v)
    {i j : Fin k} {x : Fin (r i + 1)} {y : Fin (r j + 1)}
    (h : index r i x = index r j y) : v i x = v j y := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨rfl, rfl, hz⟩ := (index_eq_iff_of_lt r hij x y).mp h
    exact hv.ends hij hz
  · exact congrArg (v i) ((strictMono_index r i).injective h)
  · obtain ⟨rfl, rfl, hz⟩ := (index_eq_iff_of_lt r hji y x).mp h.symm
    exact (hv.ends hji hz).symm

theorem Compatible.glue_index (hv : Compatible r v) (hk : 0 < k) (i : Fin k)
    (x : Fin (r i + 1)) : glue r hk v (index r i x) = v i x :=
  hv.eq_of_index_eq (index_locate r hk _)

theorem compatible_iff_existsUnique (hk : 0 < k) :
    Compatible r v ↔ ∃! f : Fin ((∑ i, r i) + 1) → α, ∀ i x, f (index r i x) = v i x := by
  constructor
  · intro hv
    refine ⟨glue r hk v, hv.glue_index hk, ?_⟩
    intro f hf
    funext z
    obtain ⟨i, x, rfl⟩ := exists_index r hk z
    rw [hf, hv.glue_index]
  · rintro ⟨f, hf, _⟩ i j hij
    rw [← hf, ← hf, index_join r hij]

end DelaunayDirect.SaturatedPrice.RunGluing

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

variable {n : ℕ}

namespace RunGluing

variable {r : Fin (n + 1) → ℕ}

theorem cut_pos (hf : 0 < r 0) {a : Fin (n + 2)} (ha : 0 < a) : 0 < cut r a := by
  have h := (cut_step_lt_iff r 0).mpr hf
  rw [Fin.castSucc_zero, cut_zero] at h
  exact h.trans_le (monotone_cut r (Fin.castSucc_lt_iff_succ_le.mp ha))

theorem cut_lt_last (hl : 0 < r (Fin.last n)) {a : Fin (n + 2)}
    (ha : a < Fin.last _) : cut r a < Fin.last _ := by
  have h := (cut_step_lt_iff r (Fin.last n)).mpr hl
  rw [Fin.succ_last, cut_last] at h
  exact (monotone_cut r (Fin.le_castSucc_iff.mpr ha)).trans_lt h

theorem total_pos (hf : 0 < r 0) : 0 < ∑ i, r i := by
  have h := cut_pos hf (Fin.succ_pos (Fin.last n))
  rw [Fin.succ_last, cut_last] at h
  exact h

end RunGluing

structure BoundaryLists (n : ℕ) where
  lowerSteps : Fin (n + 1) → ℕ
  upperSteps : Fin (n + 1) → ℕ
  first : 0 < lowerSteps 0 ∧ 0 < upperSteps 0
  last : 0 < lowerSteps (Fin.last n) ∧ 0 < upperSteps (Fin.last n)
  advance : ∀ i, 0 < lowerSteps i ∨ 0 < upperSteps i

namespace BoundaryLists

open RunGluing

variable (B : BoundaryLists n)

abbrev L := ∑ i, B.lowerSteps i
abbrev U := ∑ i, B.upperSteps i

theorem L_pos : 0 < B.L := total_pos B.first.1

theorem U_pos : 0 < B.U := total_pos B.first.2

abbrev Vertex := Fin (B.L + B.U)

instance instNeZeroSize : NeZero (B.L + B.U) := NeZero.of_pos (Nat.add_pos_left B.L_pos _)

def lower (x : Fin (B.L + 1)) : B.Vertex :=
  x.castLE (Nat.succ_le_of_lt (Nat.lt_add_of_pos_right B.U_pos))

def upper (y : Fin (B.U + 1)) : B.Vertex :=
  -y.castLE (Nat.succ_le_of_lt (Nat.lt_add_of_pos_left B.L_pos))

def source : B.Vertex := 0

def target : B.Vertex := B.lower (Fin.last _)

@[simp] theorem val_lower (x : Fin (B.L + 1)) : (B.lower x).val = x.val := rfl

theorem val_upper (y : Fin (B.U + 1)) :
    (B.upper y).val = if y = 0 then 0 else B.L + B.U - y.val := by
  rw [upper, Fin.val_neg]
  simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_zero]

@[simp] theorem val_source : B.source.val = 0 := rfl

@[simp] theorem val_target : B.target.val = B.L := rfl

theorem source_lt_target : B.source < B.target := B.L_pos

@[simp] theorem lower_zero : B.lower 0 = B.source := Fin.ext rfl

@[simp] theorem lower_last : B.lower (Fin.last _) = B.target := rfl

@[simp] theorem upper_zero : B.upper 0 = B.source := by
  ext
  simp [val_upper]

@[simp] theorem upper_last : B.upper (Fin.last _) = B.target := by
  have h : Fin.last B.U ≠ 0 := Fin.val_ne_zero_iff.mp B.U_pos.ne'
  ext
  simp [val_upper, h]

theorem strictMono_lower : StrictMono B.lower := fun _ _ h => h

theorem lower_injective : Function.Injective B.lower := B.strictMono_lower.injective

theorem upper_injective : Function.Injective B.upper :=
  neg_injective.comp (Fin.castLE_injective _)

theorem upper_lt_upper {x y : Fin (B.U + 1)} (hx : 0 < x) (h : x < y) :
    B.upper y < B.upper x := by
  rw [Fin.lt_def, val_upper, val_upper, if_neg (hx.trans h).ne', if_neg hx.ne']
  omega

private theorem castLE_step {k m : ℕ} [NeZero m] (h : k + 1 ≤ m) (x : Fin k) :
    x.succ.castLE h = x.castSucc.castLE h + 1 :=
  Fin.ext (Fin.val_add_one_of_lt' (i := x.castSucc.castLE h) (x.succ.isLt.trans_le h)).symm

theorem lower_step (x : Fin B.L) : B.lower x.succ = B.lower x.castSucc + 1 :=
  castLE_step _ x

theorem upper_step (y : Fin B.U) : B.upper y.succ + 1 = B.upper y.castSucc := by
  rw [upper, upper, castLE_step, neg_add, neg_add_cancel_right]

theorem lower_castSucc (x : Fin B.L) : B.lower x.castSucc = Fin.castAdd B.U x := rfl

theorem upper_succ (y : Fin B.U) : B.upper y.succ = Fin.natAdd B.L y.rev := by
  apply Fin.ext
  rw [val_upper, if_neg y.succ_ne_zero, Fin.val_succ, Fin.val_natAdd, Fin.val_rev]
  omega

theorem vertices (z : B.Vertex) : z ∈ Set.range B.lower ∨ z ∈ Set.range B.upper := by
  refine Fin.addCases (fun x => Or.inl ⟨x.castSucc, B.lower_castSucc x⟩) (fun y => ?_) z
  exact Or.inr ⟨y.rev.succ, by rw [upper_succ, Fin.rev_rev]⟩

theorem meet_iff (x : Fin (B.L + 1)) (y : Fin (B.U + 1)) :
    B.lower x = B.upper y ↔ (x = 0 ∧ y = 0) ∨ (x = Fin.last _ ∧ y = Fin.last _) := by
  have := B.U_pos
  rw [Fin.ext_iff, val_lower, val_upper]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split <;> omega

def cutPair (a : Fin (n + 2)) : Fin (B.L + 1) × Fin (B.U + 1) :=
  (cut B.lowerSteps a, cut B.upperSteps a)

theorem strictMono_cutPair : StrictMono B.cutPair := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rcases B.advance i with hl | hu
  · exact Prod.mk_lt_mk_of_lt_of_le ((cut_step_lt_iff _ i).mpr hl)
      (monotone_cut _ i.castSucc_lt_succ.le)
  · exact Prod.mk_lt_mk_of_le_of_lt (monotone_cut _ i.castSucc_lt_succ.le)
      ((cut_step_lt_iff _ i).mpr hu)

theorem cut_order {a b : Fin (n + 2)} (h : a < b) :
    (B.cutPair a).1 ≤ (B.cutPair b).1 ∧ (B.cutPair a).2 ≤ (B.cutPair b).2 ∧
      ((B.cutPair a).1 < (B.cutPair b).1 ∨ (B.cutPair a).2 < (B.cutPair b).2) := by
  have hab := B.strictMono_cutPair h
  refine ⟨hab.le.1, hab.le.2, ?_⟩
  exact (Prod.lt_iff.mp hab).imp And.left And.right

def lowerCut (a : Fin (n + 2)) : B.Vertex := B.lower (cut B.lowerSteps a)

def upperCut (a : Fin (n + 2)) : B.Vertex := B.upper (cut B.upperSteps a)

@[simp] theorem lowerCut_zero : B.lowerCut 0 = B.source := by simp [lowerCut]

@[simp] theorem upperCut_zero : B.upperCut 0 = B.source := by simp [upperCut]

@[simp] theorem lowerCut_last : B.lowerCut (Fin.last _) = B.target := by simp [lowerCut]

@[simp] theorem upperCut_last : B.upperCut (Fin.last _) = B.target := by simp [upperCut]

theorem internal_order {a : Fin (n + 2)} (ha : 0 < a) (ha' : a < Fin.last _) :
    B.source < B.lowerCut a ∧ B.lowerCut a < B.target ∧ B.target < B.upperCut a := by
  refine ⟨B.strictMono_lower (cut_pos B.first.1 ha),
    B.strictMono_lower (cut_lt_last B.last.1 ha'), ?_⟩
  rw [← B.upper_last]
  exact B.upper_lt_upper (cut_pos B.first.2 ha) (cut_lt_last B.last.2 ha')

theorem cut_eq_iff (a b : Fin (n + 2)) :
    B.lowerCut a = B.lowerCut b ∧ B.upperCut a = B.upperCut b ↔ a = b := by
  rw [lowerCut, lowerCut, upperCut, upperCut, B.lower_injective.eq_iff,
    B.upper_injective.eq_iff, ← Prod.mk.injEq]
  exact B.strictMono_cutPair.injective.eq_iff

variable {α : Type*} (f : Fin (B.L + 1) → α) (g : Fin (B.U + 1) → α)

def glue : B.Vertex → α :=
  Fin.append (m := B.L) (n := B.U) (fun i => f i.castSucc) (fun j => g j.rev.succ)

theorem glue_lower_of_ne_last {x : Fin (B.L + 1)} (hx : x ≠ Fin.last _) :
    B.glue f g (B.lower x) = f x := by
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
  rw [glue, lower_castSucc, Fin.append_left]

theorem glue_upper_of_ne_zero {y : Fin (B.U + 1)} (hy : y ≠ 0) :
    B.glue f g (B.upper y) = g y := by
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hy
  rw [glue, upper_succ, Fin.append_right, Fin.rev_rev]

theorem glue_lower (ht : f (Fin.last _) = g (Fin.last _)) (x : Fin (B.L + 1)) :
    B.glue f g (B.lower x) = f x := by
  rcases eq_or_ne x (Fin.last _) with rfl | h
  · have h : Fin.last B.U ≠ 0 := Fin.val_ne_zero_iff.mp B.U_pos.ne'
    rw [lower_last, ← upper_last, B.glue_upper_of_ne_zero f g h, ht]
  · exact B.glue_lower_of_ne_last f g h

theorem glue_upper (hs : f 0 = g 0) (y : Fin (B.U + 1)) :
    B.glue f g (B.upper y) = g y := by
  rcases eq_or_ne y 0 with rfl | h
  · have h : (0 : Fin (B.L + 1)) ≠ Fin.last _ := Fin.lt_last_iff_ne_last.mp B.L_pos
    rw [upper_zero, ← lower_zero, B.glue_lower_of_ne_last f g h, hs]
  · exact B.glue_upper_of_ne_zero f g h

theorem agree_iff_existsUnique :
    f 0 = g 0 ∧ f (Fin.last _) = g (Fin.last _) ↔
      ∃! v : B.Vertex → α, (∀ x, v (B.lower x) = f x) ∧ (∀ y, v (B.upper y) = g y) := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨B.glue f g, ⟨B.glue_lower f g ht, B.glue_upper f g hs⟩, ?_⟩
    rintro v ⟨hl, hu⟩
    funext z
    rcases B.vertices z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hl, B.glue_lower f g ht]
    · rw [hu, B.glue_upper f g hs]
  · rintro ⟨v, ⟨hl, hu⟩, _⟩
    constructor <;> rw [← hl, ← hu] <;> simp

theorem compatible_runs_iff_existsUnique
    (l : ∀ i, Fin (B.lowerSteps i + 1) → α) (u : ∀ i, Fin (B.upperSteps i + 1) → α) :
    RunGluing.Compatible B.lowerSteps l ∧ RunGluing.Compatible B.upperSteps u ∧
      l 0 0 = u 0 0 ∧ l (Fin.last n) (Fin.last _) = u (Fin.last n) (Fin.last _) ↔
      ∃! v : B.Vertex → α,
        (∀ i x, v (B.lower (index B.lowerSteps i x)) = l i x) ∧
        (∀ i y, v (B.upper (index B.upperSteps i y)) = u i y) := by
  constructor
  · rintro ⟨hl, hu, hs, ht⟩
    obtain ⟨p, hp, hp'⟩ := (compatible_iff_existsUnique (Nat.succ_pos n)).mp hl
    obtain ⟨q, hq, hq'⟩ := (compatible_iff_existsUnique (Nat.succ_pos n)).mp hu
    have hs' := (hp 0 0).trans (hs.trans (hq 0 0).symm)
    have ht' := (hp (Fin.last n) (Fin.last _)).trans
      (ht.trans (hq (Fin.last n) (Fin.last _)).symm)
    simp only [index_zero, Fin.castSucc_zero, cut_zero] at hs'
    simp only [index_last, Fin.succ_last, cut_last] at ht'
    obtain ⟨v, ⟨vl, vu⟩, hv⟩ := (B.agree_iff_existsUnique p q).mp ⟨hs', ht'⟩
    refine ⟨v, ⟨fun i x => (vl _).trans (hp i x), fun i y => (vu _).trans (hq i y)⟩, ?_⟩
    rintro w ⟨wl, wu⟩
    exact hv w ⟨congrFun (hp' (w ∘ B.lower) wl), congrFun (hq' (w ∘ B.upper) wu)⟩
  · rintro ⟨v, ⟨vl, vu⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [← vl, ← vl, index_join _ hij]
    · intro i j hij
      rw [← vu, ← vu, index_join _ hij]
    · rw [← vl, ← vu]
      simp
    · rw [← vl, ← vu]
      simp

end BoundaryLists

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice.BoundaryLists

open RunGluing

variable {n : ℕ} (B : BoundaryLists n)

abbrev Step := (Σ i, Fin (B.lowerSteps i)) ⊕ (Σ i, Fin (B.upperSteps i))

def sideStart : B.Step ≃ B.Vertex :=
  (Equiv.sumCongr (stepEquiv B.lowerSteps)
    ((stepEquiv B.upperSteps).trans Fin.revPerm)).trans finSumFinEquiv

theorem lower_endpoints (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) :
    B.sideStart (.inl ⟨i, x⟩) = B.lower (index B.lowerSteps i x.castSucc) ∧
    B.sideStart (.inl ⟨i, x⟩) + 1 = B.lower (index B.lowerSteps i x.succ) := by
  rw [index_castSucc, index_succ, lower_step, lower_castSucc]
  exact ⟨rfl, rfl⟩

theorem upper_endpoints (i : Fin (n + 1)) (y : Fin (B.upperSteps i)) :
    B.sideStart (.inr ⟨i, y⟩) = B.upper (index B.upperSteps i y.succ) ∧
    B.sideStart (.inr ⟨i, y⟩) + 1 = B.upper (index B.upperSteps i y.castSucc) := by
  rw [index_succ, index_castSucc, ← upper_step, upper_succ]
  exact ⟨rfl, rfl⟩

def boundarySide (z : B.Vertex) : Sym2 B.Vertex := s(z, z + 1)

theorem boundarySide_lower (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) :
    B.boundarySide (B.sideStart (.inl ⟨i, x⟩)) =
      s(B.lower (index B.lowerSteps i x.castSucc), B.lower (index B.lowerSteps i x.succ)) := by
  rw [boundarySide, (B.lower_endpoints i x).2, (B.lower_endpoints i x).1]

theorem boundarySide_upper (i : Fin (n + 1)) (y : Fin (B.upperSteps i)) :
    B.boundarySide (B.sideStart (.inr ⟨i, y⟩)) =
      s(B.upper (index B.upperSteps i y.castSucc), B.upper (index B.upperSteps i y.succ)) := by
  rw [boundarySide, (B.upper_endpoints i y).2, (B.upper_endpoints i y).1, Sym2.eq_swap]

def joinLower (i : Fin n) : B.Vertex := B.lowerCut i.castSucc.succ

def joinUpper (i : Fin n) : B.Vertex := B.upperCut i.castSucc.succ

def joiningSide (i : Fin n) : Sym2 B.Vertex := s(B.joinLower i, B.joinUpper i)

theorem join_order (i : Fin n) :
    B.source < B.joinLower i ∧ B.joinLower i < B.target ∧ B.target < B.joinUpper i :=
  B.internal_order i.castSucc.succ_pos i.succ.castSucc_lt_last

theorem joinLower_lt_joinUpper (i j : Fin n) : B.joinLower i < B.joinUpper j :=
  (B.join_order i).2.1.trans (B.join_order j).2.2

theorem joiningSides_nested {i j : Fin n} (h : i < j) :
    B.joinLower i ≤ B.joinLower j ∧ B.joinLower j < B.joinUpper j ∧
    B.joinUpper j ≤ B.joinUpper i ∧
      (B.joinLower i < B.joinLower j ∨ B.joinUpper j < B.joinUpper i) := by
  have hc : i.castSucc.succ < j.castSucc.succ := Fin.succ_lt_succ_iff.mpr h
  obtain ⟨hl, hu, hs⟩ := B.cut_order hc
  have rev := B.upper_lt_upper (cut_pos B.first.2 i.castSucc.succ_pos)
    (y := (B.cutPair j.castSucc.succ).2)
  refine ⟨B.strictMono_lower.monotone hl, B.joinLower_lt_joinUpper j j, ?_,
    hs.imp (fun hlt => B.strictMono_lower hlt) rev⟩
  exact hu.eq_or_lt.elim (fun e => (congrArg B.upper e).symm.le) (fun hlt => (rev hlt).le)

theorem joiningSide_injective : Function.Injective B.joiningSide := by
  intro i j h
  rcases Sym2.eq_iff.mp h with he | he
  · exact Fin.castSucc_injective _ (Fin.succ_injective _ ((B.cut_eq_iff _ _).mp he))
  · exact ((B.joinLower_lt_joinUpper i j).ne he.1).elim

theorem lower_ne_joinUpper (x : Fin (B.L + 1)) (i : Fin n) : B.lower x ≠ B.joinUpper i :=
  ((B.strictMono_lower.monotone x.le_last).trans_lt (B.join_order i).2.2).ne

theorem upper_ne_joinLower (y : Fin (B.U + 1)) (i : Fin n) : B.upper y ≠ B.joinLower i := by
  intro h
  rcases (B.meet_iff _ y).mp h.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (B.join_order i).1.ne (B.upper_zero.symm.trans h)
  · exact (B.join_order i).2.1.ne (h.symm.trans B.upper_last)

theorem boundarySide_ne_joiningSide (z : B.Vertex) (i : Fin n) :
    B.boundarySide z ≠ B.joiningSide i := by
  obtain ⟨⟨c, x⟩ | ⟨c, y⟩, rfl⟩ := B.sideStart.surjective z
  · rw [boundarySide_lower]
    simp [joiningSide, B.lower_ne_joinUpper]
  · rw [boundarySide_upper]
    simp [joiningSide, B.upper_ne_joinLower]

theorem four_le_size (hn : 0 < n) : 4 ≤ B.L + B.U := by
  obtain ⟨ha, hb, hc⟩ := B.join_order ⟨0, hn⟩
  simp only [Fin.lt_def] at ha hb hc
  omega

theorem three_le_size (hs : n = 0 → 3 ≤ B.L + B.U) : 3 ≤ B.L + B.U := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact hs h
  · exact le_trans (by decide : 3 ≤ 4) (B.four_le_size h)

theorem boundarySide_not_isDiag (z : B.Vertex) : ¬ (B.boundarySide z).IsDiag := by
  rw [boundarySide, Sym2.mk_isDiag_iff]
  intro h
  have he : (0 : B.Vertex) = 1 := add_left_cancel ((add_zero z).trans h)
  have := Fin.zero_eq_one_iff.mp he
  have := B.L_pos
  have := B.U_pos
  omega

theorem joiningSide_not_isDiag (i : Fin n) : ¬ (B.joiningSide i).IsDiag :=
  fun h => (B.joinLower_lt_joinUpper i i).ne (Sym2.mk_isDiag_iff.mp h)

theorem boundarySide_injective (hs : n = 0 → 3 ≤ B.L + B.U) :
    Function.Injective B.boundarySide := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h | ⟨rfl, he⟩
  · exact h.1
  have hm := B.three_le_size hs
  have htwo : (1 : B.Vertex) + 1 = 0 :=
    add_left_cancel ((add_assoc y 1 1).symm.trans (he.trans (add_zero y).symm))
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < B.L + B.U),
    Nat.mod_eq_of_lt hm, Fin.val_zero] at htwo
  contradiction

def edge : B.Vertex ⊕ Fin n → Sym2 B.Vertex := Sum.elim B.boundarySide B.joiningSide

theorem edge_injective (hs : n = 0 → 3 ≤ B.L + B.U) : Function.Injective B.edge :=
  (B.boundarySide_injective hs).sumElim B.joiningSide_injective B.boundarySide_ne_joiningSide

def edges : Finset (Sym2 B.Vertex) := Finset.univ.image B.edge

theorem mem_edges_iff (e : Sym2 B.Vertex) :
    e ∈ B.edges ↔ (∃ z, B.boundarySide z = e) ∨ ∃ i, B.joiningSide i = e := by
  simp [edges, edge]

@[simp] theorem boundarySide_mem_edges (z : B.Vertex) : B.boundarySide z ∈ B.edges :=
  (B.mem_edges_iff _).mpr (.inl ⟨z, rfl⟩)

@[simp] theorem joiningSide_mem_edges (i : Fin n) : B.joiningSide i ∈ B.edges :=
  (B.mem_edges_iff _).mpr (.inr ⟨i, rfl⟩)

theorem not_isDiag_of_mem_edges {e : Sym2 B.Vertex} (he : e ∈ B.edges) : ¬ e.IsDiag := by
  rcases (B.mem_edges_iff e).mp he with ⟨z, rfl⟩ | ⟨i, rfl⟩
  · exact B.boundarySide_not_isDiag z
  · exact B.joiningSide_not_isDiag i

theorem forall_edges_iff (P : Sym2 B.Vertex → Prop) :
    (∀ e ∈ B.edges, P e) ↔
      (∀ i (x : Fin (B.lowerSteps i)),
        P s(B.lower (index B.lowerSteps i x.castSucc), B.lower (index B.lowerSteps i x.succ))) ∧
      (∀ i (y : Fin (B.upperSteps i)),
        P s(B.upper (index B.upperSteps i y.castSucc), B.upper (index B.upperSteps i y.succ))) ∧
      ∀ i, P (B.joiningSide i) := by
  constructor
  · intro h
    refine ⟨fun i x => ?_, fun i y => ?_, fun i => h _ (B.joiningSide_mem_edges i)⟩
    · rw [← boundarySide_lower]
      exact h _ (B.boundarySide_mem_edges _)
    · rw [← boundarySide_upper]
      exact h _ (B.boundarySide_mem_edges _)
  · rintro ⟨hl, hu, hj⟩ e he
    rcases (B.mem_edges_iff e).mp he with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨⟨i, x⟩ | ⟨i, y⟩, rfl⟩ := B.sideStart.surjective z
      · rw [boundarySide_lower]
        exact hl i x
      · rw [boundarySide_upper]
        exact hu i y
    · exact hj i

theorem card_edges (hs : n = 0 → 3 ≤ B.L + B.U) : B.edges.card = B.L + B.U + n := by
  rw [edges, Finset.card_image_of_injective _ (B.edge_injective hs), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

end DelaunayDirect.SaturatedPrice.BoundaryLists

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set RunGluing

structure AuxiliaryDevelopment (n : ℕ) where
  d : Fin (n + 2) → Option Separator
  none_iff : ∀ a, d a = none ↔ a = 0 ∨ a = Fin.last _
  cell : ∀ i : Fin (n + 1), AuxiliaryCell (d i.castSucc) (d i.succ)

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

@[simp] theorem d_zero : D.d 0 = none := (D.none_iff _).mpr (.inl rfl)

@[simp] theorem d_last : D.d (Fin.last _) = none := (D.none_iff _).mpr (.inr rfl)

theorem entry_none_iff (i : Fin (n + 1)) : D.d i.castSucc = none ↔ i = 0 := by
  rw [D.none_iff, or_iff_left i.castSucc_ne_last, ← Fin.castSucc_zero (n := n + 1),
    Fin.castSucc_inj]

theorem exit_none_iff (i : Fin (n + 1)) : D.d i.succ = none ↔ i = Fin.last _ :=
  (D.none_iff _).trans ((or_iff_right i.succ_ne_zero).trans Fin.succ_eq_last_succ)

def separator (j : Fin n) : Separator :=
  (D.d j.castSucc.succ).get (Option.ne_none_iff_isSome.mp
    ((D.exit_none_iff _).not.mpr j.castSucc_ne_last))

theorem d_internal (j : Fin n) : D.d j.castSucc.succ = some (D.separator j) :=
  (Option.some_get _).symm

section

variable {α : Type*} [Zero α] [One α] (f : Separator → α)

def atCut (a : Fin (n + 2)) : α := (D.d a).elim (if a = 0 then 0 else 1) f

@[simp] theorem atCut_zero : D.atCut f 0 = 0 := by simp [atCut]

@[simp] theorem atCut_last : D.atCut f (Fin.last _) = 1 := by
  simp [atCut, Fin.last_pos.ne']

theorem atCut_internal (j : Fin n) : D.atCut f j.castSucc.succ = f (D.separator j) := by
  rw [atCut, D.d_internal, Option.elim_some]

theorem atCut_castSucc (i : Fin (n + 1)) :
    D.atCut f i.castSucc = (D.d i.castSucc).elim 0 f := by
  rw [atCut]
  cases h : D.d i.castSucc with
  | none => rw [if_pos (((D.none_iff _).mp h).resolve_right i.castSucc_ne_last)]
  | some => rfl

theorem atCut_succ (i : Fin (n + 1)) : D.atCut f i.succ = (D.d i.succ).elim 1 f := by
  rw [atCut, if_neg i.succ_ne_zero]

end

def mark : Fin (n + 2) → ℝ := D.atCut Separator.u

@[simp] theorem mark_zero : D.mark 0 = 0 := D.atCut_zero _

@[simp] theorem mark_last : D.mark (Fin.last _) = 1 := D.atCut_last _

theorem mark_internal (j : Fin n) : D.mark j.castSucc.succ = (D.separator j).u :=
  D.atCut_internal _ j

theorem mark_lt (i : Fin (n + 1)) : D.mark i.castSucc < D.mark i.succ := by
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact (D.cell i).lt

theorem strictMono_mark : StrictMono D.mark := Fin.strictMono_iff_lt_succ.mpr D.mark_lt

theorem mark_mem (a : Fin (n + 2)) : D.mark a ∈ Icc (0 : ℝ) 1 :=
  ⟨D.mark_zero.symm.trans_le (D.strictMono_mark.monotone (Fin.zero_le a)),
    (D.strictMono_mark.monotone a.le_last).trans_eq D.mark_last⟩

theorem strictMono_separator_u : StrictMono fun j => (D.separator j).u := by
  intro i j h
  change (D.separator i).u < (D.separator j).u
  rw [← D.mark_internal, ← D.mark_internal]
  exact D.strictMono_mark (Fin.succ_lt_succ_iff.mpr h)

theorem segment_subset (i : Fin (n + 1)) :
    segment ℝ (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) ⊆ (D.cell i).hull := by
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact (D.cell i).segment_subset

theorem mapsTo_Icc (i : Fin (n + 1)) :
    MapsTo Complex.ofReal (Icc (D.mark i.castSucc) (D.mark i.succ)) (D.cell i).hull := by
  rw [mapsTo_iff_image_subset, ofReal_image_Icc_eq_segment (D.mark_lt i).le]
  exact D.segment_subset i

theorem iUnion_pieces :
    (⋃ i : Fin (n + 1), Icc (D.mark i.castSucc) (D.mark i.succ)) = Icc 0 1 := by
  let I (i : Fin (n + 1)) := Icc (D.mark i.castSucc) (D.mark i.succ)
  refine subset_antisymm (iUnion_subset fun i =>
    Icc_subset_Icc (D.mark_mem _).1 (D.mark_mem _).2) ?_
  suffices ∀ a, Icc (D.mark 0) (D.mark a) ⊆ ⋃ i, I i by
    simpa only [D.mark_zero, D.mark_last] using this (Fin.last _)
  intro a
  induction a using Fin.induction with
  | zero => exact (Icc_subset_Icc_right (D.mark_lt 0).le).trans (subset_iUnion I 0)
  | succ i ih => exact Icc_subset_Icc_union_Icc.trans (union_subset ih (subset_iUnion I i))

theorem piece_length (i : Fin (n + 1)) :
    dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) = D.mark i.succ - D.mark i.castSucc := by
  rw [Complex.isometry_ofReal.dist_eq, _root_.dist_comm, Real.dist_eq,
    abs_of_pos (sub_pos.mpr (D.mark_lt i))]

theorem sum_lengths :
    ∑ i : Fin (n + 1), dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) = 1 := by
  have hall : Finset.Iic (Fin.last n) = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Finset.mem_Iic.mpr i.le_last
  simp only [D.piece_length]
  simpa only [hall, Fin.succ_last, D.mark_last, D.mark_zero, sub_zero] using
    Fin.sum_Iic_sub (Fin.last n) D.mark

abbrev boundary : BoundaryLists n where
  lowerSteps i := (D.cell i).lowerSteps
  upperSteps i := (D.cell i).upperSteps
  first := (D.cell 0).terminal_steps_pos (.inl D.d_zero)
  last := (D.cell (Fin.last n)).terminal_steps_pos (.inr D.d_last)
  advance i := (D.cell i).advance

theorem singleton_size (D : AuxiliaryDevelopment 0) :
    D.boundary.L + D.boundary.U = (D.cell 0).n + 1 := by
  rw [BoundaryLists.L, BoundaryLists.U, Fin.sum_univ_one, Fin.sum_univ_one]
  have h := (D.cell 0).steps_total
  have hc : AuxiliaryCell.separatorCount (D.d (0 : Fin 1).castSucc) (D.d (0 : Fin 1).succ) = 0 := by
    change AuxiliaryCell.separatorCount (D.d 0) (D.d (Fin.last _)) = 0
    rw [D.d_zero, D.d_last]
    rfl
  rw [hc, add_zero] at h
  exact h

theorem three_le_size : 3 ≤ D.boundary.L + D.boundary.U := by
  apply D.boundary.three_le_size
  rintro rfl
  rw [D.singleton_size]
  exact (D.cell 0).size

theorem lower_compatible :
    RunGluing.Compatible D.boundary.lowerSteps (fun i => (D.cell i).lowerPoint) := by
  intro i j h
  dsimp only
  rw [AuxiliaryCell.lowerPoint_last, AuxiliaryCell.lowerPoint_zero,
    ← D.atCut_succ, ← D.atCut_castSucc, h]

theorem upper_compatible :
    RunGluing.Compatible D.boundary.upperSteps (fun i => (D.cell i).upperPoint) := by
  intro i j h
  dsimp only
  rw [AuxiliaryCell.upperPoint_last, AuxiliaryCell.upperPoint_zero,
    ← D.atCut_succ, ← D.atCut_castSucc, h]

def Develops (p : D.boundary.Vertex → ℂ) : Prop :=
  (∀ i x, p (D.boundary.lower (index D.boundary.lowerSteps i x)) = (D.cell i).lowerPoint x) ∧
  (∀ i y, p (D.boundary.upper (index D.boundary.upperSteps i y)) = (D.cell i).upperPoint y)

theorem existsUnique_development : ∃! p, D.Develops p := by
  apply (D.boundary.compatible_runs_iff_existsUnique
    (fun i => (D.cell i).lowerPoint) (fun i => (D.cell i).upperPoint)).mp
  refine ⟨D.lower_compatible, D.upper_compatible, ?_, ?_⟩
  · rw [AuxiliaryCell.lowerPoint_zero, AuxiliaryCell.upperPoint_zero, Fin.castSucc_zero,
      D.d_zero, Option.elim_none, Option.elim_none]
  · rw [AuxiliaryCell.lowerPoint_last, AuxiliaryCell.upperPoint_last, Fin.succ_last,
      D.d_last, Option.elim_none, Option.elim_none]

def develop : D.boundary.Vertex → ℂ := D.existsUnique_development.exists.choose

theorem develops : D.Develops D.develop := D.existsUnique_development.exists.choose_spec

@[simp] theorem develop_lower (i : Fin (n + 1)) (x : Fin ((D.cell i).lowerSteps + 1)) :
    D.develop (D.boundary.lower (index D.boundary.lowerSteps i x)) = (D.cell i).lowerPoint x :=
  D.develops.1 i x

@[simp] theorem develop_upper (i : Fin (n + 1)) (y : Fin ((D.cell i).upperSteps + 1)) :
    D.develop (D.boundary.upper (index D.boundary.upperSteps i y)) = (D.cell i).upperPoint y :=
  D.develops.2 i y

@[simp] theorem develop_source : D.develop D.boundary.source = 0 := by
  have h := (D.develop_lower 0 0).trans (D.cell 0).lowerPoint_zero
  simpa only [index_zero, Fin.castSucc_zero, cut_zero, BoundaryLists.lower_zero,
    D.d_zero, Option.elim_none] using h

theorem develop_lowerCut (a : Fin (n + 2)) :
    D.develop (D.boundary.lowerCut a) = D.atCut Separator.L a := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    rw [BoundaryLists.lowerCut, ← index_last, D.develop_lower, AuxiliaryCell.lowerPoint_last,
      D.atCut_succ]

theorem develop_upperCut (a : Fin (n + 2)) :
    D.develop (D.boundary.upperCut a) = D.atCut Separator.U a := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    rw [BoundaryLists.upperCut, ← index_last, D.develop_upper, AuxiliaryCell.upperPoint_last,
      D.atCut_succ]

@[simp] theorem develop_target : D.develop D.boundary.target = 1 := by
  rw [← D.boundary.upperCut_last, D.develop_upperCut, D.atCut_last]

@[simp] theorem develop_joinLower (j : Fin n) :
    D.develop (D.boundary.joinLower j) = (D.separator j).L := by
  rw [BoundaryLists.joinLower, D.develop_lowerCut, D.atCut_internal]

@[simp] theorem develop_joinUpper (j : Fin n) :
    D.develop (D.boundary.joinUpper j) = (D.separator j).U := by
  rw [BoundaryLists.joinUpper, D.develop_upperCut, D.atCut_internal]

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set RunGluing

variable {n : ℕ}

namespace RunGluing

variable {r : Fin (n + 1) → ℕ}

theorem index_eq_zero_iff (hf : 0 < r 0) (i : Fin (n + 1)) (x : Fin (r i + 1)) :
    index r i x = 0 ↔ i = 0 ∧ x = 0 := by
  constructor
  · intro h
    have hi : i = 0 := by
      by_contra hne
      have hp : 0 < i.castSucc := (Fin.zero_le i).lt_of_ne (Ne.symm hne)
      exact ((cut_pos hf hp).trans_le (index_bounds r i x).1).ne' h
    subst i
    exact ⟨rfl, (strictMono_index r 0).injective (by simpa using h)⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem index_eq_last_iff (hl : 0 < r (Fin.last n)) (i : Fin (n + 1)) (x : Fin (r i + 1)) :
    index r i x = Fin.last _ ↔ i = Fin.last _ ∧ x = Fin.last _ := by
  constructor
  · intro h
    have hi : i = Fin.last _ := by
      by_contra hne
      have hp : i.succ < Fin.last _ := Fin.succ_lt_succ_iff.mpr (i.le_last.lt_of_ne hne)
      exact ((index_bounds r i x).2.trans_lt (cut_lt_last hl hp)).ne h
    subst i
    exact ⟨rfl, (strictMono_index r _).injective (by simpa using h)⟩
  · rintro ⟨rfl, rfl⟩
    simp

end RunGluing

theorem BoundaryLists.lower_index_eq_upper_iff (B : BoundaryLists n) (i j : Fin (n + 1))
    (x : Fin (B.lowerSteps i + 1)) (y : Fin (B.upperSteps j + 1)) :
    B.lower (index B.lowerSteps i x) = B.upper (index B.upperSteps j y) ↔
      i = j ∧ ((i = 0 ∧ x = 0 ∧ y = 0) ∨
        (i = Fin.last _ ∧ x = Fin.last _ ∧ y = Fin.last _)) := by
  rw [B.meet_iff, index_eq_zero_iff B.first.1, index_eq_zero_iff B.first.2,
    index_eq_last_iff B.last.1, index_eq_last_iff B.last.2]
  grind

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

def vertexMap (i : Fin (n + 1)) : (D.cell i).Vertex → D.boundary.Vertex :=
  Function.extend (D.cell i).lower (fun x => D.boundary.lower (index D.boundary.lowerSteps i x))
    (fun k => D.boundary.upper (index D.boundary.upperSteps i (Function.invFun (D.cell i).upper k)))

@[simp] theorem vertexMap_lower (i : Fin (n + 1)) (x : Fin ((D.cell i).lowerSteps + 1)) :
    D.vertexMap i ((D.cell i).lower x) = D.boundary.lower (index D.boundary.lowerSteps i x) :=
  (D.cell i).lower_injective.extend_apply _ _ x

@[simp] theorem vertexMap_upper (i : Fin (n + 1)) (y : Fin ((D.cell i).upperSteps + 1)) :
    D.vertexMap i ((D.cell i).upper y) = D.boundary.upper (index D.boundary.upperSteps i y) := by
  by_cases h : (D.cell i).upper y ∈ range (D.cell i).lower
  · obtain ⟨x, hx⟩ := h
    rw [← hx, D.vertexMap_lower, D.boundary.lower_index_eq_upper_iff]
    have hm := ((D.cell i).meet_iff x y).mp hx
    rw [D.entry_none_iff, D.exit_none_iff] at hm
    exact ⟨rfl, hm⟩
  · rw [vertexMap, Function.extend_apply' _ _ _ h,
      Function.leftInverse_invFun (D.cell i).upper_injective y]

@[simp] theorem develop_vertexMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.develop (D.vertexMap i k) = (D.cell i).vertex k := by
  rcases (D.cell i).vertices k with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [D.vertexMap_lower, D.develop_lower]
    rfl
  · rw [D.vertexMap_upper, D.develop_upper]
    rfl

theorem vertexMap_injective (i : Fin (n + 1)) : Function.Injective (D.vertexMap i) := by
  intro k l h
  apply (D.cell i).vertex_injective
  rw [← D.develop_vertexMap, ← D.develop_vertexMap, h]

theorem mem_range_vertexMap_iff (i : Fin (n + 1)) (z : D.boundary.Vertex) :
    z ∈ range (D.vertexMap i) ↔
      (∃ x, D.boundary.lower (index D.boundary.lowerSteps i x) = z) ∨
      (∃ y, D.boundary.upper (index D.boundary.upperSteps i y) = z) := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases (D.cell i).vertices k with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact .inl ⟨x, (D.vertexMap_lower i x).symm⟩
    · exact .inr ⟨y, (D.vertexMap_upper i y).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, D.vertexMap_lower i x⟩
    · exact ⟨_, D.vertexMap_upper i y⟩

theorem exists_vertexMap (z : D.boundary.Vertex) : ∃ i k, D.vertexMap i k = z := by
  rcases D.boundary.vertices z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨i, u, rfl⟩ := exists_index D.boundary.lowerSteps (Nat.succ_pos n) x
    exact ⟨i, _, D.vertexMap_lower i u⟩
  · obtain ⟨i, v, rfl⟩ := exists_index D.boundary.upperSteps (Nat.succ_pos n) y
    exact ⟨i, _, D.vertexMap_upper i v⟩

theorem vertexMap_lowerStart (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).lowerStart = D.boundary.lowerCut i.castSucc := by
  rw [← (D.cell i).lower_zero, D.vertexMap_lower, index_zero]
  rfl

theorem vertexMap_entry (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).entry = D.boundary.upperCut i.castSucc := by
  rw [← (D.cell i).upper_zero, D.vertexMap_upper, index_zero]
  rfl

theorem vertexMap_exit (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).exit = D.boundary.lowerCut i.succ := by
  rw [← (D.cell i).lower_last, D.vertexMap_lower, index_last]
  rfl

theorem vertexMap_upperEnd (i : Fin (n + 1)) :
    D.vertexMap i (D.cell i).upperEnd = D.boundary.upperCut i.succ := by
  rw [← (D.cell i).upper_last, D.vertexMap_upper, index_last]
  rfl

@[simp] theorem vertexMap_source : D.vertexMap 0 (D.cell 0).entry = D.boundary.source :=
  (D.vertexMap_entry 0).trans D.boundary.upperCut_zero

@[simp] theorem vertexMap_target :
    D.vertexMap (Fin.last n) (D.cell (Fin.last n)).exit = D.boundary.target :=
  (D.vertexMap_exit _).trans D.boundary.lowerCut_last

theorem vertexMap_entry_endpoints (j : Fin n) :
    D.vertexMap j.succ (D.cell j.succ).entry = D.boundary.joinUpper j ∧
    D.vertexMap j.succ ((D.cell j.succ).entry + 1) = D.boundary.joinLower j := by
  have h : (D.cell j.succ).lowerStart = (D.cell j.succ).entry + 1 := by
    simp only [AuxiliaryCell.lowerStart, ← Fin.succ_castSucc, D.d_internal, Option.elim_some]
  rw [← h]
  exact ⟨D.vertexMap_entry _, D.vertexMap_lowerStart _⟩

theorem vertexMap_exit_endpoints (j : Fin n) :
    D.vertexMap j.castSucc (D.cell j.castSucc).exit = D.boundary.joinLower j ∧
    D.vertexMap j.castSucc ((D.cell j.castSucc).exit + 1) = D.boundary.joinUpper j := by
  have h : (D.cell j.castSucc).upperEnd = (D.cell j.castSucc).exit + 1 := by
    simp only [AuxiliaryCell.upperEnd, D.d_internal, Option.elim_some]
  rw [← h]
  exact ⟨D.vertexMap_exit _, D.vertexMap_upperEnd _⟩

theorem mem_inter_range_vertexMap_iff {i j : Fin (n + 1)} (hij : i < j) (z : D.boundary.Vertex) :
    z ∈ range (D.vertexMap i) ∩ range (D.vertexMap j) ↔
      (z = D.boundary.lowerCut j.castSucc ∧ ∀ m, i < m → m < j → (D.cell m).lowerSteps = 0) ∨
      (z = D.boundary.upperCut j.castSucc ∧ ∀ m, i < m → m < j → (D.cell m).upperSteps = 0) := by
  constructor
  · rintro ⟨hi, hj⟩
    rcases (D.mem_range_vertexMap_iff i z).mp hi with ⟨x, hx⟩ | ⟨y, hy⟩ <;>
      rcases (D.mem_range_vertexMap_iff j z).mp hj with ⟨u, hu⟩ | ⟨v, hv⟩
    · have h := D.boundary.lower_injective (hx.trans hu.symm)
      obtain ⟨_, rfl, hz⟩ := (index_eq_iff_of_lt _ hij x u).mp h
      rw [index_zero] at hu
      exact .inl ⟨hu.symm, hz⟩
    · exact (hij.ne ((D.boundary.lower_index_eq_upper_iff i j x v).mp (hx.trans hv.symm)).1).elim
    · exact (hij.ne' ((D.boundary.lower_index_eq_upper_iff j i u y).mp (hu.trans hy.symm)).1).elim
    · have h := D.boundary.upper_injective (hy.trans hv.symm)
      obtain ⟨_, rfl, hz⟩ := (index_eq_iff_of_lt _ hij y v).mp h
      rw [index_zero] at hv
      exact .inr ⟨hv.symm, hz⟩
  · have hcut := Fin.succ_le_castSucc_iff.mpr hij
    rintro (⟨rfl, hz⟩ | ⟨rfl, hz⟩)
    · refine ⟨⟨_, (D.vertexMap_exit i).trans ?_⟩, ⟨_, D.vertexMap_lowerStart j⟩⟩
      apply congrArg D.boundary.lower
      apply (RunGluing.cut_eq_iff _ hcut).mpr
      simpa only [Fin.succ_le_castSucc_iff] using hz
    · refine ⟨⟨_, (D.vertexMap_upperEnd i).trans ?_⟩, ⟨_, D.vertexMap_entry j⟩⟩
      apply congrArg D.boundary.upper
      apply (RunGluing.cut_eq_iff _ hcut).mpr
      simpa only [Fin.succ_le_castSucc_iff] using hz

theorem mem_joiningSide_of_mem_ranges {i : Fin (n + 1)} {j : Fin n} {z : D.boundary.Vertex}
    (hij : i < j.succ) (hi : z ∈ range (D.vertexMap i)) (hj : z ∈ range (D.vertexMap j.succ)) :
    z ∈ D.boundary.joiningSide j := by
  have h := (D.mem_inter_range_vertexMap_iff hij z).mp ⟨hi, hj⟩
  exact Sym2.mem_iff.mpr (h.imp And.left And.left)

theorem inter_adjacent (j : Fin n) :
    range (D.vertexMap j.castSucc) ∩ range (D.vertexMap j.succ) =
      (D.boundary.joiningSide j : Set D.boundary.Vertex) := by
  refine subset_antisymm (fun _ h => D.mem_joiningSide_of_mem_ranges j.castSucc_lt_succ h.1 h.2) ?_
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact ⟨⟨_, (D.vertexMap_exit_endpoints j).1⟩, ⟨_, (D.vertexMap_entry_endpoints j).2⟩⟩
  · exact ⟨⟨_, (D.vertexMap_exit_endpoints j).2⟩, ⟨_, (D.vertexMap_entry_endpoints j).1⟩⟩

theorem inter_previous (j : Fin n) :
    (⋃ i < j.succ, range (D.vertexMap i)) ∩ range (D.vertexMap j.succ) =
      (D.boundary.joiningSide j : Set D.boundary.Vertex) := by
  refine subset_antisymm ?_ ?_
  · rintro z ⟨hz, hj⟩
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hz
    exact D.mem_joiningSide_of_mem_ranges hi h hj
  · rw [← D.inter_adjacent]
    rintro z ⟨hi, hj⟩
    exact ⟨mem_iUnion₂_of_mem j.castSucc_lt_succ hi, hj⟩

theorem vertexMap_mem_previous_iff (j : Fin n) (k : (D.cell j.succ).Vertex) :
    D.vertexMap j.succ k ∈ ⋃ i < j.succ, range (D.vertexMap i) ↔
      k = (D.cell j.succ).entry ∨ k = (D.cell j.succ).entry + 1 := by
  have h := Set.ext_iff.mp (D.inter_previous j) (D.vertexMap j.succ k)
  have hk : D.vertexMap j.succ k ∈ range (D.vertexMap j.succ) := mem_range_self k
  rw [mem_inter_iff, and_iff_left hk, SetLike.mem_coe, BoundaryLists.joiningSide, Sym2.mem_iff,
    ← (D.vertexMap_entry_endpoints j).1, ← (D.vertexMap_entry_endpoints j).2,
    (D.vertexMap_injective _).eq_iff, (D.vertexMap_injective _).eq_iff] at h
  exact h.trans or_comm

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

namespace RunGluing

theorem ofFn_steps {k : ℕ} {α : Type*} (r : Fin k → ℕ) (f : Fin (∑ i, r i) → α) :
    List.ofFn f =
      (List.ofFn fun i => List.ofFn fun x : Fin (r i) => f (stepEquiv r ⟨i, x⟩)).flatten := by
  let row (i : Fin k) := List.ofFn fun x : Fin (r i) => f (stepEquiv r ⟨i, x⟩)
  have h (a : Fin (k + 1)) :
      (List.ofFn f).take (cut r a).val = ((List.ofFn row).take a.val).flatten := by
    induction a using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hi : i.val < (List.ofFn row).length := by simp
      rw [val_cut_succ, List.take_add, ih, Fin.val_castSucc, Fin.val_succ,
        List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton,
        List.getElem_ofFn]
      apply congrArg (_ ++ ·)
      change ((List.ofFn f).drop (cut r i.castSucc).val).take (r i) = row i
      apply List.ext_getElem
      · have hb := (cut r i.succ).isLt
        rw [val_cut_succ] at hb
        simp only [row, List.length_ofFn, List.length_take, List.length_drop]
        omega
      · intro j hj hj'
        simp only [List.getElem_take, List.getElem_drop, row, List.getElem_ofFn]
        exact congrArg f (Fin.ext (val_stepEquiv r i ⟨j, by simpa [row] using hj'⟩).symm)
  have hl := h (Fin.last _)
  rw [cut_last, Fin.val_last, Fin.val_last, List.take_of_length_le (by simp),
    List.take_of_length_le (by simp)] at hl
  exact hl

end RunGluing

namespace BoundaryLists

open RunGluing SimpleGraph

variable {n : ℕ} (B : BoundaryLists n)

def H : SimpleGraph B.Vertex := SimpleGraph.fromEdgeSet B.edges

theorem edgeSet_H : B.H.edgeSet = ↑B.edges :=
  (SimpleGraph.edgeSet_eq_iff _ _).mpr
    ⟨rfl, Set.disjoint_left.mpr fun _ he => B.not_isDiag_of_mem_edges he⟩

theorem adj_iff (x y : B.Vertex) : B.H.Adj x y ↔ s(x, y) ∈ B.edges := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_H, Finset.mem_coe]

instance instDecidableAdj : DecidableRel B.H.Adj :=
  fun x y => decidable_of_iff _ (B.adj_iff x y).symm

theorem edgeFinset_H : B.H.edgeFinset = B.edges :=
  Finset.coe_injective (B.H.coe_edgeFinset.trans B.edgeSet_H)

theorem adj_boundary (z : B.Vertex) : B.H.Adj z (z + 1) :=
  (B.adj_iff _ _).mpr (B.boundarySide_mem_edges z)

theorem adj_lower (x : Fin B.L) : B.H.Adj (B.lower x.castSucc) (B.lower x.succ) := by
  rw [lower_step]
  exact B.adj_boundary _

theorem adj_upper (y : Fin B.U) : B.H.Adj (B.upper y.castSucc) (B.upper y.succ) := by
  rw [← upper_step]
  exact (B.adj_boundary _).symm

theorem adj_join (i : Fin n) : B.H.Adj (B.joinLower i) (B.joinUpper i) :=
  (B.adj_iff _ _).mpr (B.joiningSide_mem_edges i)

theorem adj_lower_run (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) :
    B.H.Adj (B.lower (index B.lowerSteps i x.castSucc))
      (B.lower (index B.lowerSteps i x.succ)) := by
  rw [index_castSucc, index_succ]
  exact B.adj_lower _

theorem adj_upper_run (i : Fin (n + 1)) (y : Fin (B.upperSteps i)) :
    B.H.Adj (B.upper (index B.upperSteps i y.castSucc))
      (B.upper (index B.upperSteps i y.succ)) := by
  rw [index_castSucc, index_succ]
  exact B.adj_upper _

section

variable {k : ℕ} (f : Fin (k + 1) → B.Vertex) (hf : Function.Injective f)
  (hs : f 0 = B.source) (ht : f (Fin.last _) = B.target)
  (ha : ∀ i : Fin k, B.H.Adj (f i.castSucc) (f i.succ))

def outerPath : B.H.Path B.source B.target := by
  have hn : List.ofFn f ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero _)
  have hc : (List.ofFn f).IsChain B.H.Adj :=
    List.isChain_ofFn.mpr fun i hi => ha ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  refine ⟨(Walk.ofSupport _ hn hc).copy ((List.head_ofFn hn).trans hs)
    ((List.getLast_ofFn hn).trans ht), ?_⟩
  rw [Walk.isPath_def, Walk.support_copy, Walk.support_ofSupport]
  exact List.nodup_ofFn.mpr hf

theorem support_outerPath :
    (B.outerPath f hf hs ht ha).val.support = List.ofFn f := by
  simp only [outerPath, Walk.support_copy, Walk.support_ofSupport]

theorem edges_outerPath :
    (B.outerPath f hf hs ht ha).val.edges =
      List.ofFn fun i : Fin k => s(f i.castSucc, f i.succ) := by
  rw [Walk.edges_eq_zipWith_support, support_outerPath]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_zipWith, List.getElem_tail, List.getElem_ofFn]
    rfl

end

def lowerPath : B.H.Path B.source B.target :=
  B.outerPath B.lower B.lower_injective B.lower_zero B.lower_last B.adj_lower

def upperPath : B.H.Path B.source B.target :=
  B.outerPath B.upper B.upper_injective B.upper_zero B.upper_last B.adj_upper

theorem support_lowerPath : B.lowerPath.val.support = List.ofFn B.lower :=
  B.support_outerPath _ _ _ _ _

theorem support_upperPath : B.upperPath.val.support = List.ofFn B.upper :=
  B.support_outerPath _ _ _ _ _

theorem mem_support_lowerPath_iff (z : B.Vertex) :
    z ∈ B.lowerPath.val.support ↔ z ∈ Set.range B.lower := by
  rw [support_lowerPath, List.mem_ofFn']

theorem mem_support_upperPath_iff (z : B.Vertex) :
    z ∈ B.upperPath.val.support ↔ z ∈ Set.range B.upper := by
  rw [support_upperPath, List.mem_ofFn']

theorem paths_cover (z : B.Vertex) :
    z ∈ B.lowerPath.val.support ∨ z ∈ B.upperPath.val.support := by
  rw [mem_support_lowerPath_iff, mem_support_upperPath_iff]
  exact B.vertices z

theorem reachable_source (z : B.Vertex) : B.H.Reachable B.source z := by
  rcases B.paths_cover z with hl | hu
  · exact ⟨B.lowerPath.val.takeUntil z hl⟩
  · exact ⟨B.upperPath.val.takeUntil z hu⟩

theorem connected : B.H.Connected :=
  B.H.connected_iff_exists_forall_reachable.mpr ⟨B.source, B.reachable_source⟩

theorem edges_lowerPath :
    B.lowerPath.val.edges = List.ofFn fun x : Fin B.L => s(B.lower x.castSucc, B.lower x.succ) :=
  B.edges_outerPath _ _ _ _ _

theorem edges_upperPath :
    B.upperPath.val.edges = List.ofFn fun y : Fin B.U => s(B.upper y.castSucc, B.upper y.succ) :=
  B.edges_outerPath _ _ _ _ _

theorem edges_lowerPath_runs :
    B.lowerPath.val.edges = (List.ofFn fun i => List.ofFn fun x : Fin (B.lowerSteps i) =>
      s(B.lower (index B.lowerSteps i x.castSucc), B.lower (index B.lowerSteps i x.succ))).flatten := by
  rw [edges_lowerPath, ofFn_steps B.lowerSteps]
  simp only [index_castSucc, index_succ]

theorem edges_upperPath_runs :
    B.upperPath.val.edges = (List.ofFn fun i => List.ofFn fun y : Fin (B.upperSteps i) =>
      s(B.upper (index B.upperSteps i y.castSucc), B.upper (index B.upperSteps i y.succ))).flatten := by
  rw [edges_upperPath, ofFn_steps B.upperSteps]
  simp only [index_castSucc, index_succ]

end BoundaryLists

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.BoundaryLists

open RunGluing SimpleGraph
open scoped Topology

variable {n : ℕ} (B : BoundaryLists n) (p : B.Vertex → ℂ) {x y z : B.Vertex}

def edgeLength : Sym2 B.Vertex → ℝ :=
  Sym2.lift ⟨fun x y => dist (p x) (p y), fun _ _ => _root_.dist_comm _ _⟩

@[simp] theorem edgeLength_mk (x y : B.Vertex) :
    B.edgeLength p s(x, y) = dist (p x) (p y) := rfl

theorem edgeLength_nonneg (e : Sym2 B.Vertex) : 0 ≤ B.edgeLength p e :=
  Sym2.inductionOn e fun a b => (dist_nonneg : 0 ≤ dist (p a) (p b))

def walkLength (w : B.H.Walk x y) : ℝ := (w.edges.map (B.edgeLength p)).sum

@[simp] theorem walkLength_nil (x : B.Vertex) :
    B.walkLength p (.nil : B.H.Walk x x) = 0 := rfl

@[simp] theorem walkLength_cons (e : B.H.Adj x y) (w : B.H.Walk y z) :
    B.walkLength p (w.cons e) = dist (p x) (p y) + B.walkLength p w := rfl

@[simp] theorem walkLength_append (w : B.H.Walk x y) (v : B.H.Walk y z) :
    B.walkLength p (w.append v) = B.walkLength p w + B.walkLength p v := by
  simp [walkLength, Walk.edges_append]

@[simp] theorem walkLength_reverse (w : B.H.Walk x y) :
    B.walkLength p w.reverse = B.walkLength p w := by
  simp [walkLength, Walk.edges_reverse]

theorem walkLength_bypass_le (w : B.H.Walk x y) :
    B.walkLength p w.bypass ≤ B.walkLength p w := by
  apply (w.edges_bypass_sublist_edges.map (B.edgeLength p)).sum_le_sum
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact B.edgeLength_nonneg p e

theorem dist_le_walkLength (w : B.H.Walk x y) : dist (p x) (p y) ≤ B.walkLength p w := by
  induction w with
  | nil => simp
  | cons _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add le_rfl ih)

def d_H (x y : B.Vertex) : ℝ :=
  sInf (Set.range fun w : B.H.Walk x y => B.walkLength p w)

theorem d_H_le_walkLength (w : B.H.Walk x y) : B.d_H p x y ≤ B.walkLength p w := by
  refine csInf_le ⟨dist (p x) (p y), ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact B.dist_le_walkLength p v

theorem paths_nonempty (x y : B.Vertex) :
    (Finset.univ : Finset (B.H.Path x y)).Nonempty := by
  obtain ⟨w⟩ := B.connected x y
  exact ⟨w.toPath, Finset.mem_univ _⟩

theorem d_H_eq_inf' (x y : B.Vertex) :
    B.d_H p x y = Finset.univ.inf' (B.paths_nonempty x y)
      (fun w => B.walkLength p w.val) := by
  obtain ⟨w⟩ := B.connected x y
  refine le_antisymm (Finset.le_inf' _ _ fun v _ => B.d_H_le_walkLength p v.val)
    (le_csInf ⟨_, w, rfl⟩ ?_)
  rintro _ ⟨v, rfl⟩
  exact Finset.inf'_le_of_le _ (Finset.mem_univ v.toPath) (B.walkLength_bypass_le p v)

theorem exists_shortest_path (x y : B.Vertex) :
    ∃ w : B.H.Path x y, B.walkLength p w.val = B.d_H p x y := by
  rw [d_H_eq_inf']
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf' (B.paths_nonempty x y)
    (fun w => B.walkLength p w.val)
  exact ⟨w, hw.symm⟩

theorem continuous_walkLength (w : B.H.Walk x y) :
    Continuous (fun q => B.walkLength q w) := by
  induction w with
  | nil => exact continuous_const
  | @cons a b c e v ih =>
    simp only [walkLength_cons]
    exact ((continuous_apply a).dist (continuous_apply b)).add ih

theorem continuous_d_H (x y : B.Vertex) : Continuous (fun q => B.d_H q x y) := by
  simp_rw [d_H_eq_inf']
  exact Continuous.finset_inf'_apply (B.paths_nonempty x y)
    (f := fun (w : B.H.Path x y) q => B.walkLength q w.val)
    fun w _ => B.continuous_walkLength w.val

theorem tendsto_d_H {ι : Type*} {l : Filter ι} {q : ι → B.Vertex → ℂ}
    (hq : ∀ v, Filter.Tendsto (fun i => q i v) l (𝓝 (p v))) (x y : B.Vertex) :
    Filter.Tendsto (fun i => B.d_H (q i) x y) l (𝓝 (B.d_H p x y)) :=
  ((B.continuous_d_H x y).tendsto p).comp (tendsto_pi_nhds.mpr hq)

def SideAdmissible (h : B.Vertex → ℝ) : Prop :=
  ∀ ⦃x y⦄, B.H.Adj x y → |h x - h y| ≤ dist (p x) (p y)

section
variable {B p} {h : B.Vertex → ℝ}

theorem SideAdmissible.le_walkLength (hh : B.SideAdmissible p h) (w : B.H.Walk x y) :
    |h x - h y| ≤ B.walkLength p w := by
  induction w with
  | nil => simp
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem SideAdmissible.le_d_H (hh : B.SideAdmissible p h) (x y : B.Vertex) :
    |h x - h y| ≤ B.d_H p x y := by
  obtain ⟨w, hw⟩ := B.exists_shortest_path p x y
  exact (hh.le_walkLength w.val).trans_eq hw

theorem SideAdmissible.eq_of_d_H_eq_zero (hh : B.SideAdmissible p h)
    (hxy : B.d_H p x y = 0) : h x = h y := by
  simpa only [hxy, abs_nonpos_iff, sub_eq_zero] using hh.le_d_H x y

end

theorem dist_le_d_H (x y : B.Vertex) : dist (p x) (p y) ≤ B.d_H p x y := by
  obtain ⟨w, hw⟩ := B.exists_shortest_path p x y
  exact (B.dist_le_walkLength p w.val).trans_eq hw

theorem d_H_nonneg (x y : B.Vertex) : 0 ≤ B.d_H p x y :=
  dist_nonneg.trans (B.dist_le_d_H p x y)

@[simp] theorem d_H_self (x : B.Vertex) : B.d_H p x x = 0 :=
  le_antisymm (B.d_H_le_walkLength p (.nil : B.H.Walk x x)) (B.d_H_nonneg p x x)

theorem d_H_eq_dist_of_adj (e : B.H.Adj x y) : B.d_H p x y = dist (p x) (p y) := by
  refine le_antisymm ?_ (B.dist_le_d_H p x y)
  simpa [Adj.toWalk] using B.d_H_le_walkLength p e.toWalk

theorem d_H_eq_zero_iff_of_adj (e : B.H.Adj x y) : B.d_H p x y = 0 ↔ p x = p y := by
  rw [d_H_eq_dist_of_adj _ _ e, dist_eq_zero]

theorem d_H_comm (x y : B.Vertex) : B.d_H p x y = B.d_H p y x := by
  have h (a b : B.Vertex) : B.d_H p a b ≤ B.d_H p b a := by
    obtain ⟨w, hw⟩ := B.exists_shortest_path p b a
    simpa only [walkLength_reverse, hw] using B.d_H_le_walkLength p w.val.reverse
  exact le_antisymm (h x y) (h y x)

theorem d_H_triangle (x y z : B.Vertex) :
    B.d_H p x z ≤ B.d_H p x y + B.d_H p y z := by
  obtain ⟨w, hw⟩ := B.exists_shortest_path p x y
  obtain ⟨v, hv⟩ := B.exists_shortest_path p y z
  simpa only [walkLength_append, hw, hv] using B.d_H_le_walkLength p (w.val.append v.val)

theorem admissible_d_H (a : B.Vertex) : B.SideAdmissible p (B.d_H p a) := by
  intro x y e
  rw [← B.d_H_eq_dist_of_adj p e, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨?_, B.d_H_triangle p a x y⟩
  rw [B.d_H_comm p x y]
  exact B.d_H_triangle p a y x

theorem d_H_le_iff_labels (x y : B.Vertex) (b : ℝ) :
    B.d_H p x y ≤ b ↔ ∀ h, B.SideAdmissible p h → |h x - h y| ≤ b := by
  refine ⟨fun hb _ hh => (hh.le_d_H x y).trans hb, fun h => ?_⟩
  simpa [abs_of_nonneg (B.d_H_nonneg p x y)] using h _ (B.admissible_d_H p x)

def sourceLabel : B.Vertex → ℝ := B.d_H p B.source

def terminalDistance : ℝ := B.d_H p B.source B.target

theorem sourceLabel_admissible : B.SideAdmissible p (B.sourceLabel p) :=
  B.admissible_d_H p B.source

@[simp] theorem sourceLabel_source : B.sourceLabel p B.source = 0 := B.d_H_self p _

@[simp] theorem sourceLabel_target : B.sourceLabel p B.target = B.terminalDistance p := rfl

theorem terminalDistance_isGreatest :
    IsGreatest {d | ∃ h, B.SideAdmissible p h ∧ h B.source = 0 ∧ h B.target = d}
      (B.terminalDistance p) := by
  refine ⟨⟨B.sourceLabel p, B.sourceLabel_admissible p, B.sourceLabel_source p, rfl⟩, ?_⟩
  rintro _ ⟨h, hh, hs, rfl⟩
  simpa only [terminalDistance, hs, sub_zero] using
    (abs_sub_le_iff.mp (hh.le_d_H B.source B.target)).2

def lowerRunLength (i : Fin (n + 1)) : ℝ :=
  ∑ x : Fin (B.lowerSteps i), dist (p (B.lower (index B.lowerSteps i x.castSucc)))
    (p (B.lower (index B.lowerSteps i x.succ)))

def upperRunLength (i : Fin (n + 1)) : ℝ :=
  ∑ y : Fin (B.upperSteps i), dist (p (B.upper (index B.upperSteps i y.castSucc)))
    (p (B.upper (index B.upperSteps i y.succ)))

theorem walkLength_lowerPath :
    B.walkLength p B.lowerPath.val = ∑ i, B.lowerRunLength p i := by
  simp only [walkLength, edges_lowerPath_runs, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, Fin.sum_ofFn, edgeLength_mk, lowerRunLength]

theorem walkLength_upperPath :
    B.walkLength p B.upperPath.val = ∑ i, B.upperRunLength p i := by
  simp only [walkLength, edges_upperPath_runs, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, Fin.sum_ofFn, edgeLength_mk, upperRunLength]

private theorem sum_differences {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (f 0),
    add_comm (f (Fin.last k)), ← Fin.sum_univ_succ f, ← Fin.sum_univ_castSucc f]

section
variable {B p} {h : B.Vertex → ℝ}

theorem SideAdmissible.sub_le_sum (hh : B.SideAdmissible p h) {k : ℕ}
    (v : Fin (k + 1) → B.Vertex) (hv : ∀ i : Fin k, B.H.Adj (v i.castSucc) (v i.succ)) :
    h (v (Fin.last k)) - h (v 0) ≤ ∑ i : Fin k, dist (p (v i.castSucc)) (p (v i.succ)) := by
  refine (sum_differences (fun i => h (v i))).symm.trans_le (Finset.sum_le_sum ?_)
  exact fun i _ => (abs_sub_le_iff.mp (hh (hv i))).2

theorem SideAdmissible.sub_le_lowerRunLength (hh : B.SideAdmissible p h) (i : Fin (n + 1)) :
    h (B.lowerCut i.succ) - h (B.lowerCut i.castSucc) ≤ B.lowerRunLength p i := by
  simpa only [index_last, index_zero, lowerCut, lowerRunLength] using
    hh.sub_le_sum (fun x => B.lower (index B.lowerSteps i x)) (B.adj_lower_run i)

theorem SideAdmissible.sub_le_upperRunLength (hh : B.SideAdmissible p h) (i : Fin (n + 1)) :
    h (B.upperCut i.succ) - h (B.upperCut i.castSucc) ≤ B.upperRunLength p i := by
  simpa only [index_last, index_zero, upperCut, upperRunLength] using
    hh.sub_le_sum (fun y => B.upper (index B.upperSteps i y)) (B.adj_upper_run i)

end

private theorem sum_eq_iff {k : ℕ} (f : Fin (k + 1) → ℝ) (L : Fin k → ℝ)
    (h : ∀ i, f i.succ - f i.castSucc ≤ L i) :
    ∑ i, L i = f (Fin.last k) - f 0 ↔ ∀ i, f i.succ - f i.castSucc = L i := by
  rw [eq_comm, ← sum_differences f, Finset.sum_eq_sum_iff_of_le (fun i _ => h i)]
  simp

theorem lowerPath_shortest_iff :
    B.walkLength p B.lowerPath.val = B.terminalDistance p ↔
      ∀ i, B.sourceLabel p (B.lowerCut i.succ) - B.sourceLabel p (B.lowerCut i.castSucc) =
        B.lowerRunLength p i := by
  rw [walkLength_lowerPath]
  simpa only [lowerCut_last, lowerCut_zero, sourceLabel_target, sourceLabel_source, sub_zero]
    using sum_eq_iff (fun a => B.sourceLabel p (B.lowerCut a)) (B.lowerRunLength p)
      (B.sourceLabel_admissible p).sub_le_lowerRunLength

theorem upperPath_shortest_iff :
    B.walkLength p B.upperPath.val = B.terminalDistance p ↔
      ∀ i, B.sourceLabel p (B.upperCut i.succ) - B.sourceLabel p (B.upperCut i.castSucc) =
        B.upperRunLength p i := by
  rw [walkLength_upperPath]
  simpa only [upperCut_last, upperCut_zero, sourceLabel_target, sourceLabel_source, sub_zero]
    using sum_eq_iff (fun a => B.sourceLabel p (B.upperCut a)) (B.upperRunLength p)
      (B.sourceLabel_admissible p).sub_le_upperRunLength

end DelaunayDirect.SaturatedPrice.BoundaryLists

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set TerminalRefinement

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def sideMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) : Sym2 D.boundary.Vertex :=
  s(D.vertexMap i k, D.vertexMap i (k + 1))

theorem sideMap_lower (i : Fin (n + 1)) (x : Fin (D.cell i).lowerSteps) :
    D.sideMap i ((D.cell i).lower x.castSucc) =
      D.boundary.boundarySide (D.boundary.sideStart (.inl ⟨i, x⟩)) := by
  rw [sideMap, ← (D.cell i).lower_step, D.vertexMap_lower, D.vertexMap_lower,
    D.boundary.boundarySide_lower]

theorem sideMap_upper (i : Fin (n + 1)) (y : Fin (D.cell i).upperSteps) :
    D.sideMap i ((D.cell i).upper y.succ) =
      D.boundary.boundarySide (D.boundary.sideStart (.inr ⟨i, y⟩)) := by
  rw [sideMap, (D.cell i).upper_step, D.vertexMap_upper, D.vertexMap_upper,
    D.boundary.boundarySide_upper, Sym2.eq_swap]

theorem sideMap_exit (j : Fin n) :
    D.sideMap j.castSucc (D.cell j.castSucc).exit = D.boundary.joiningSide j := by
  obtain ⟨hl, hu⟩ := D.vertexMap_exit_endpoints j
  rw [sideMap, hl, hu, BoundaryLists.joiningSide]

theorem sideMap_entry (j : Fin n) :
    D.sideMap j.succ (D.cell j.succ).entry = D.boundary.joiningSide j := by
  obtain ⟨hu, hl⟩ := D.vertexMap_entry_endpoints j
  rw [sideMap, hu, hl, BoundaryLists.joiningSide, Sym2.eq_swap]

abbrev CellSide := Σ i, (D.cell i).Vertex

def outerCopy : D.boundary.Step → D.CellSide
  | .inl ⟨i, x⟩ => ⟨i, (D.cell i).lower x.castSucc⟩
  | .inr ⟨i, y⟩ => ⟨i, (D.cell i).upper y.succ⟩

def exitCopy (j : Fin n) : D.CellSide := ⟨j.castSucc, (D.cell j.castSucc).exit⟩

def entryCopy (j : Fin n) : D.CellSide := ⟨j.succ, (D.cell j.succ).entry⟩

theorem sideMap_outerCopy (t : D.boundary.Step) :
    D.sideMap (D.outerCopy t).1 (D.outerCopy t).2 =
      D.boundary.boundarySide (D.boundary.sideStart t) := by
  rcases t with ⟨i, x⟩ | ⟨i, y⟩
  · exact D.sideMap_lower i x
  · exact D.sideMap_upper i y

theorem cellSide_cases (a : D.CellSide) :
    (∃ t, D.outerCopy t = a) ∨ (∃ j, D.exitCopy j = a) ∨ (∃ j, D.entryCopy j = a) := by
  obtain ⟨i, k⟩ := a
  by_cases h : k ∈ range (D.cell i).sideStart
  · obtain ⟨x | y, rfl⟩ := h
    · exact .inl ⟨.inl ⟨i, x⟩, rfl⟩
    · exact .inl ⟨.inr ⟨i, y⟩, rfl⟩
  simp only [(D.cell i).mem_range_sideStart, D.entry_none_iff, D.exit_none_iff,
    not_and_or, not_or, not_not] at h
  rcases h with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact .inr (.inr ⟨j, rfl⟩)
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    exact .inr (.inl ⟨j, rfl⟩)

theorem sideMap_mem_edgeSet (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.sideMap i k ∈ D.boundary.H.edgeSet := by
  rw [D.boundary.edgeSet_H, Finset.mem_coe]
  suffices ∀ a : D.CellSide, D.sideMap a.1 a.2 ∈ D.boundary.edges from this ⟨i, k⟩
  intro a
  rcases D.cellSide_cases a with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [D.sideMap_outerCopy]
    exact D.boundary.boundarySide_mem_edges _
  · rw [exitCopy, D.sideMap_exit]
    exact D.boundary.joiningSide_mem_edges j
  · rw [entryCopy, D.sideMap_entry]
    exact D.boundary.joiningSide_mem_edges j

theorem adj_sideMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.boundary.H.Adj (D.vertexMap i k) (D.vertexMap i (k + 1)) :=
  D.sideMap_mem_edgeSet i k

theorem mem_edgeSet_iff (e : Sym2 D.boundary.Vertex) :
    e ∈ D.boundary.H.edgeSet ↔ ∃ i k, D.sideMap i k = e := by
  constructor
  · rw [D.boundary.edgeSet_H, Finset.mem_coe, D.boundary.mem_edges_iff]
    rintro (⟨z, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨t, rfl⟩ := D.boundary.sideStart.surjective z
      exact ⟨_, _, D.sideMap_outerCopy t⟩
    · exact ⟨_, _, D.sideMap_exit j⟩
  · rintro ⟨i, k, rfl⟩
    exact D.sideMap_mem_edgeSet i k

def copies (e : Sym2 D.boundary.Vertex) : Set D.CellSide :=
  {a | D.sideMap a.1 a.2 = e}

theorem copies_boundarySide (z : D.boundary.Vertex) :
    D.copies (D.boundary.boundarySide z) = {D.outerCopy (D.boundary.sideStart.symm z)} := by
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  · exact (D.sideMap_outerCopy _).trans
      (congrArg D.boundary.boundarySide (D.boundary.sideStart.apply_symm_apply z))
  · intro a ha
    change D.sideMap a.1 a.2 = D.boundary.boundarySide z at ha
    rcases D.cellSide_cases a with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [D.sideMap_outerCopy] at ha
      exact congrArg D.outerCopy (D.boundary.sideStart.eq_symm_apply.mpr
        (D.boundary.boundarySide_injective (fun _ => D.three_le_size) ha))
    · exact (D.boundary.boundarySide_ne_joiningSide z j (ha.symm.trans (D.sideMap_exit j))).elim
    · exact (D.boundary.boundarySide_ne_joiningSide z j (ha.symm.trans (D.sideMap_entry j))).elim

theorem copies_joiningSide (j : Fin n) :
    D.copies (D.boundary.joiningSide j) = {D.exitCopy j, D.entryCopy j} := by
  ext a
  rw [copies, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    rcases D.cellSide_cases a with ⟨t, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [D.sideMap_outerCopy] at h
      exact (D.boundary.boundarySide_ne_joiningSide _ _ h).elim
    · rw [exitCopy, D.sideMap_exit] at h
      exact .inl (congrArg D.exitCopy (D.boundary.joiningSide_injective h))
    · rw [entryCopy, D.sideMap_entry] at h
      exact .inr (congrArg D.entryCopy (D.boundary.joiningSide_injective h))
  · rintro (rfl | rfl)
    · exact D.sideMap_exit j
    · exact D.sideMap_entry j

theorem eq_or_join_of_mem_copies {e : Sym2 D.boundary.Vertex} {a b : D.CellSide}
    (ha : a ∈ D.copies e) (hb : b ∈ D.copies e) (hab : a.1 ≤ b.1) :
    a = b ∨ ∃ j, a = D.exitCopy j ∧ b = D.entryCopy j ∧ e = D.boundary.joiningSide j := by
  have he := (D.mem_edgeSet_iff e).mpr ⟨a.1, a.2, ha⟩
  rw [D.boundary.edgeSet_H, Finset.mem_coe, D.boundary.mem_edges_iff] at he
  rcases he with ⟨z, rfl⟩ | ⟨j, rfl⟩
  · rw [D.copies_boundarySide, mem_singleton_iff] at ha hb
    exact .inl (ha.trans hb.symm)
  · rw [D.copies_joiningSide, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨j, rfl, rfl, rfl⟩
    · exact (j.castSucc_lt_succ.not_ge hab).elim
    · exact .inl rfl

theorem sideMap_injective (i : Fin (n + 1)) : Function.Injective (D.sideMap i) := by
  intro k l h
  rcases D.eq_or_join_of_mem_copies (e := D.sideMap i l) (a := ⟨i, k⟩) (b := ⟨i, l⟩)
    h rfl le_rfl with he | ⟨j, ha, hb, _⟩
  · exact sigma_mk_injective (β := fun i => (D.cell i).Vertex) he
  · have hi : j.castSucc = i := congrArg Sigma.fst ha.symm
    exact (j.castSucc_lt_succ.ne (hi.trans (congrArg Sigma.fst hb))).elim

theorem edgeLength_sideMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.boundary.edgeLength D.develop (D.sideMap i k) =
      chord (D.cell i).radius (gap (D.cell i).θ k) := by
  rw [sideMap, BoundaryLists.edgeLength_mk, D.develop_vertexMap, D.develop_vertexMap]
  exact (D.cell i).ordered.dist_eq_chord (D.cell i).center (D.cell i).radius_pos k

theorem edgeLength_joiningSide (j : Fin n) :
    D.boundary.edgeLength D.develop (D.boundary.joiningSide j) =
      dist (D.separator j).L (D.separator j).U := by
  rw [BoundaryLists.joiningSide, BoundaryLists.edgeLength_mk,
    D.develop_joinLower, D.develop_joinUpper]

theorem separator_chords (j : Fin n) :
    chord (D.cell j.castSucc).radius (gap (D.cell j.castSucc).θ (D.cell j.castSucc).exit) =
        dist (D.separator j).L (D.separator j).U ∧
    chord (D.cell j.succ).radius (gap (D.cell j.succ).θ (D.cell j.succ).entry) =
        dist (D.separator j).L (D.separator j).U := by
  rw [← D.edgeLength_sideMap, ← D.edgeLength_sideMap, D.sideMap_exit, D.sideMap_entry,
    D.edgeLength_joiningSide]
  exact ⟨rfl, rfl⟩

theorem edgeLength_pos {e : Sym2 D.boundary.Vertex} (he : e ∈ D.boundary.H.edgeSet) :
    0 < D.boundary.edgeLength D.develop e := by
  obtain ⟨i, k, rfl⟩ := (D.mem_edgeSet_iff e).mp he
  rw [D.edgeLength_sideMap]
  exact chord_pos (D.cell i).radius_pos ((D.cell i).ordered.gap_mem k)

theorem sideAdmissible_iff (h : D.boundary.Vertex → ℝ) :
    D.boundary.SideAdmissible D.develop h ↔
      ∀ i, SideBounds (D.cell i).radius (D.cell i).θ (h ∘ D.vertexMap i) := by
  constructor
  · intro hh i k
    rw [← D.edgeLength_sideMap, abs_sub_comm]
    exact hh (D.adj_sideMap i k)
  · intro hh x y hxy
    obtain ⟨i, k, he⟩ := (D.mem_edgeSet_iff s(x, y)).mp hxy
    have hk := hh i k
    rw [← D.edgeLength_sideMap] at hk
    rw [abs_sub_comm]
    exact label_bound_of_pair D.develop (g := h) he hk

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap EuclideanGeometry TerminalRefinement

namespace Separator

variable (d : Separator) {X Y : ℂ}

theorem mem_line_iff_sideDet_eq_zero : X ∈ line[ℝ, d.L, d.U] ↔ sideDet d.L d.U X = 0 := by
  refine ⟨sideDet_eq_zero_of_mem_line, fun h => ?_⟩
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨(X.im - d.L.im) / (d.U.im - d.L.im), ?_⟩
  have hn := d.height_pos.ne'
  simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im] at h
  apply Complex.ext <;>
    simp only [lineMap_apply_module', Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul]
  · field_simp
    linarith only [h]
  · rw [div_mul_cancel₀ _ hn, sub_add_cancel]

theorem sOppSide_of_sideDet (hx : 0 < sideDet d.L d.U X) (hy : sideDet d.L d.U Y < 0) :
    line[ℝ, d.L, d.U].SOppSide X Y := by
  refine ⟨AffineSubspace.wOppSide_iff_exists_wbtw.mpr ?_,
    d.mem_line_iff_sideDet_eq_zero.not.mpr hx.ne', d.mem_line_iff_sideDet_eq_zero.not.mpr hy.ne⟩
  have hp := sub_pos.mpr (hy.trans hx)
  let t := sideDet d.L d.U X / (sideDet d.L d.U X - sideDet d.L d.U Y)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hx hp).le, (div_le_one hp).mpr (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hy.le))⟩
  refine ⟨lineMap X Y t, d.mem_line_iff_sideDet_eq_zero.mpr ?_,
    mem_segment_iff_wbtw.mp (lineMap_mem_segment ℝ X Y ht)⟩
  rw [sideDet_lineMap]
  dsimp only [t]
  field_simp
  ring

end Separator

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem dist_vertex_center (i : C.Vertex) : dist (C.vertex i) C.center = C.radius :=
  Metric.mem_sphere.mp (circleMap_mem_sphere _ C.radius_pos.le _)

theorem hull_subset_closedBall : C.hull ⊆ Metric.closedBall C.center C.radius := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨k, rfl⟩
  exact Metric.mem_closedBall.mpr (C.dist_vertex_center k).le

theorem side_endpoints_ne (i : C.Vertex) : C.vertex i ≠ C.vertex (i + 1) := by
  rw [← dist_pos, vertex, vertex, C.ordered.dist_eq_chord _ C.radius_pos]
  exact chord_pos C.radius_pos (C.ordered.gap_mem _)

theorem mem_side_of_mem_line (i : C.Vertex) {X : ℂ} (hx : X ∈ C.hull)
    (hl : X ∈ line[ℝ, C.vertex i, C.vertex (i + 1)]) :
    X ∈ segment ℝ (C.vertex i) (C.vertex (i + 1)) := by
  have hc : Collinear ℝ ({C.vertex i, X, C.vertex (i + 1)} : Set ℂ) := by
    rw [insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair hl
  exact (hc.wbtw_of_dist_eq_of_dist_le (C.dist_vertex_center i)
    (Metric.mem_closedBall.mp (C.hull_subset_closedBall hx)) (C.dist_vertex_center _)
    (C.side_endpoints_ne i)).mem_segment

theorem rotate_gap (i : C.Vertex) :
    circleMap 0 1 (gap C.θ i) * (C.vertex i - C.center) = C.vertex (i + 1) - C.center := by
  rw [vertex, vertex, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul,
    one_mul, gap, sub_add_cancel]
  split
  · subst i
    rw [periodic_circleMap, Fin.last_add_one]
  · rfl

theorem rotate_complement_gap (i : C.Vertex) :
    circleMap 0 1 (2 * π - gap C.θ i) * (C.vertex (i + 1) - C.center) =
      C.vertex i - C.center := by
  rw [← C.rotate_gap, ← mul_assoc, circleMap_zero_mul, one_mul, sub_add_cancel,
    ← zero_add (2 * π), periodic_circleMap]
  simp [circleMap_zero]

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

theorem exit_endpoints :
    (D.cell j.castSucc).vertex (D.cell j.castSucc).exit = (D.separator j).L ∧
    (D.cell j.castSucc).vertex ((D.cell j.castSucc).exit + 1) = (D.separator j).U := by
  obtain ⟨hl, hu⟩ := D.vertexMap_exit_endpoints j
  simpa only [D.develop_vertexMap, D.develop_joinLower, D.develop_joinUpper] using
    And.intro (congrArg D.develop hl) (congrArg D.develop hu)

theorem entry_endpoints :
    (D.cell j.succ).vertex (D.cell j.succ).entry = (D.separator j).U ∧
    (D.cell j.succ).vertex ((D.cell j.succ).entry + 1) = (D.separator j).L := by
  obtain ⟨hu, hl⟩ := D.vertexMap_entry_endpoints j
  simpa only [D.develop_vertexMap, D.develop_joinLower, D.develop_joinUpper] using
    And.intro (congrArg D.develop hu) (congrArg D.develop hl)

variable {X Y : ℂ}

theorem sideDet_nonneg_of_mem_exit_cell (hx : X ∈ (D.cell j.castSucc).hull) :
    0 ≤ sideDet (D.separator j).L (D.separator j).U X := by
  rw [← (D.exit_endpoints j).1, ← (D.exit_endpoints j).2]
  exact (D.cell j.castSucc).ordered.sideDet_nonneg _ (D.cell j.castSucc).radius_pos _ hx

theorem sideDet_nonpos_of_mem_entry_cell (hy : Y ∈ (D.cell j.succ).hull) :
    sideDet (D.separator j).L (D.separator j).U Y ≤ 0 := by
  rw [← neg_nonneg, ← sideDet_swap, ← (D.entry_endpoints j).1, ← (D.entry_endpoints j).2]
  exact (D.cell j.succ).ordered.sideDet_nonneg _ (D.cell j.succ).radius_pos _ hy

theorem wOppSide_hulls (hx : X ∈ (D.cell j.castSucc).hull) (hy : Y ∈ (D.cell j.succ).hull) :
    line[ℝ, (D.separator j).L, (D.separator j).U].WOppSide X Y := by
  rcases (D.sideDet_nonneg_of_mem_exit_cell j hx).eq_or_lt with he | hp
  · exact AffineSubspace.wOppSide_of_left_mem _
      ((D.separator j).mem_line_iff_sideDet_eq_zero.mpr he.symm)
  rcases (D.sideDet_nonpos_of_mem_entry_cell j hy).eq_or_lt with he | hn
  · exact AffineSubspace.wOppSide_of_right_mem _
      ((D.separator j).mem_line_iff_sideDet_eq_zero.mpr he)
  exact ((D.separator j).sOppSide_of_sideDet hp hn).wOppSide

def exitAngle : ℝ := oppositeAngle (D.cell j.castSucc).θ (D.cell j.castSucc).exit

def entryAngle : ℝ := oppositeAngle (D.cell j.succ).θ (D.cell j.succ).entry

theorem exitAngle_mem : D.exitAngle j ∈ Ioo 0 π :=
  (D.cell j.castSucc).ordered.oppositeAngle_mem _

theorem entryAngle_mem : D.entryAngle j ∈ Ioo 0 π :=
  (D.cell j.succ).ordered.oppositeAngle_mem _

def StrictlyLegal : Prop := ∀ j, D.exitAngle j + D.entryAngle j < π

theorem strictlyLegal_singleton (D : AuxiliaryDevelopment 0) : D.StrictlyLegal :=
  fun j => Fin.elim0 j

private theorem rotations_eq_iff {L U c c' z z' : ℂ} (hne : L ≠ U)
    (hz : z * (L - c) = U - c) (hz' : z' * (L - c') = U - c') :
    z = z' ↔ c = c' := by
  have h : (z - 1) * (L - c) = U - L := by
    rw [sub_mul, one_mul, hz, sub_sub_sub_cancel_right]
  have h' : (z' - 1) * (L - c') = U - L := by
    rw [sub_mul, one_mul, hz', sub_sub_sub_cancel_right]
  have hn := h.trans_ne (sub_ne_zero.mpr hne.symm)
  have he := h.trans h'.symm
  constructor
  · rintro rfl
    exact sub_right_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul hn) he)
  · rintro rfl
    exact sub_left_inj.mp (mul_right_cancel₀ (right_ne_zero_of_mul hn) he)

theorem tie_iff_center_eq :
    D.exitAngle j + D.entryAngle j = π ↔ (D.cell j.castSucc).center = (D.cell j.succ).center := by
  have he := (D.cell j.castSucc).rotate_gap (D.cell j.castSucc).exit
  have hi := (D.cell j.succ).rotate_complement_gap (D.cell j.succ).entry
  rw [(D.exit_endpoints j).1, (D.exit_endpoints j).2] at he
  rw [(D.entry_endpoints j).1, (D.entry_endpoints j).2] at hi
  rw [← rotations_eq_iff (D.separator j).ne he hi, exitAngle, entryAngle,
    oppositeAngle, oppositeAngle]
  have hg := (D.cell j.castSucc).ordered.gap_mem (D.cell j.castSucc).exit
  have hh := (D.cell j.succ).ordered.gap_mem (D.cell j.succ).entry
  constructor
  · intro h
    exact congrArg (circleMap 0 1) (by linarith only [h])
  · intro h
    have heq := eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith only [hg.1, hh.1], by linarith only [hg.2, hh.2]⟩) h
    linarith only [heq]

theorem same_circle_of_tie (h : D.exitAngle j + D.entryAngle j = π) :
    (D.cell j.castSucc).center = (D.cell j.succ).center ∧
    (D.cell j.castSucc).radius = (D.cell j.succ).radius := by
  have hc := (D.tie_iff_center_eq j).mp h
  refine ⟨hc, ?_⟩
  rw [← (D.cell j.castSucc).dist_vertex_center (D.cell j.castSucc).exit,
    ← (D.cell j.succ).dist_vertex_center ((D.cell j.succ).entry + 1),
    (D.exit_endpoints j).1, (D.entry_endpoints j).2, hc]

end AuxiliaryDevelopment

structure AuxiliaryTest (n : ℕ) extends AuxiliaryDevelopment n where
  strictlyLegal : toAuxiliaryDevelopment.StrictlyLegal

namespace AuxiliaryTest

def singleton (D : AuxiliaryDevelopment 0) : AuxiliaryTest 0 :=
  ⟨D, D.strictlyLegal_singleton⟩

variable {n : ℕ} (T : AuxiliaryTest n)

def distance : ℝ := T.boundary.terminalDistance T.develop

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

theorem OppositeArcs.cross {ι : Type*} [LinearOrder ι] {i j k l : ι}
    (ho : OppositeArcs i j k l) : OppositeArcs k l i j := by
  simp only [OppositeArcs, uIoo_eq_union, mem_union, mem_Ioo, mem_uIcc] at ho ⊢
  grind

section Separation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B C F : V}

theorem sOppSide_of_angle_split (hb : ¬ Collinear ℝ ({B, A, C} : Set V))
    (hf : ¬ Collinear ℝ ({F, A, C} : Set V)) (hlt : ∠ B A F < π)
    (hs : ∠ B A F = ∠ B A C + ∠ C A F) : line[ℝ, A, C].SOppSide B F := by
  refine ⟨?_, fun h => hb (collinear_insert_of_mem_affineSpan_pair h),
    fun h => hf (collinear_insert_of_mem_affineSpan_pair h)⟩
  have hca := sub_ne_zero.mpr (ne₂₃_of_not_collinear hb).symm
  simp only [angle, vsub_eq_sub] at hlt hs
  have hm := ((InnerProductGeometry.angle_eq_angle_add_angle_iff hca).mp hs).resolve_left hlt.ne
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hm
  rw [NNReal.smul_def, NNReal.smul_def] at huv
  have hp : 0 < (u : ℝ) + v := by
    by_contra! hn
    have hu : (u : ℝ) = 0 := le_antisymm ((le_add_of_nonneg_right v.2).trans hn) u.2
    have hv : (v : ℝ) = 0 := le_antisymm ((le_add_of_nonneg_left u.2).trans hn) v.2
    exact hca (by simpa only [hu, hv, zero_smul, add_zero] using huv.symm)
  refine AffineSubspace.wOppSide_iff_exists_wbtw.mpr
    ⟨_, smul_vsub_vadd_mem_affineSpan_pair ((u : ℝ) + v)⁻¹ A C, mem_segment_iff_wbtw.mp ?_⟩
  refine mem_segment_iff_div.mpr ⟨u, v, u.2, v.2, hp, ?_⟩
  apply smul_right_injective _ hp.ne'
  dsimp only [vadd_eq_add, vsub_eq_sub]
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne', smul_add, smul_smul, mul_inv_cancel₀ hp.ne', one_smul,
    ← huv, smul_sub, smul_sub, add_smul]
  abel

theorem wOppSide_of_closed_marks {D Y W : V} (hop : line[ℝ, A, C].SOppSide B F)
    (hd : D ∈ line[ℝ, A, C]) (hy : Y ∈ segment ℝ A B) (hw : W ∈ segment ℝ D F) :
    line[ℝ, A, C].WOppSide Y W := by
  have h₁ := (mem_segment_iff_wbtw.mp hy).wSameSide₂₃ (left_mem_affineSpan_pair ℝ A C)
  have h₂ := (mem_segment_iff_wbtw.mp hw).wSameSide₃₂ hd
  exact (h₁.trans_sOppSide hop).trans_wSameSide h₂ hop.right_notMem

theorem exists_chord_mark_of_wOppSide {c Y W : V} {ρ : ℝ} (ha : A ∈ Metric.sphere c ρ)
    (hc : C ∈ Metric.sphere c ρ) (hac : A ≠ C) (hop : line[ℝ, A, C].WOppSide Y W)
    (hy : Y ∈ Metric.closedBall c ρ) (hw : W ∈ Metric.closedBall c ρ) :
    ∃ Z ∈ segment ℝ A C, Wbtw ℝ Y Z W := by
  obtain ⟨Z, hz, hb⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.mp hop
  have hd := (convex_closedBall c ρ).mem_of_wbtw hb hy hw
  have hcol : Collinear ℝ ({A, Z, C} : Set V) := by
    rw [insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair hz
  exact ⟨Z, (hcol.wbtw_of_dist_eq_of_dist_le (Metric.mem_sphere.mp ha)
    (Metric.mem_closedBall.mp hd) (Metric.mem_sphere.mp hc) hac).mem_segment, hb⟩

end Separation

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ : ℝ}
  {i j A B C D E F : Fin (n + 1)}

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem angle_split_of_oppositeArcs (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    ∠ (v B) (v A) (v F) = ∠ (v B) (v A) (v C) + ∠ (v C) (v A) (v F) := by
  let v t := circleMap c ρ (θ t)
  have hv := hθ.vertices_injective c hρ
  obtain ⟨hab, hac, _⟩ := ho.distinct
  have hu := angle_add_angle_add_angle_eq_pi (v C) (hv.ne hab)
  have hw := angle_add_angle_add_angle_eq_pi (v F) (hv.ne hac)
  have ht := angle_le_angle_add_angle (v C) (v F) (v A) (v B)
  rw [angle_comm (v C) (v B) (v A)] at hu
  rw [angle_comm (v F) (v C) (v B)] at ht
  refine le_antisymm (angle_le_angle_add_angle _ _ _ _) ?_
  linarith only [hu, hw, ht, hθ.angle_add_angle_eq_pi c hρ ho,
    hθ.angle_add_angle_eq_pi c hρ ho.cross]

theorem sOppSide_of_oppositeArcs (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    line[ℝ, v A, v C].SOppSide (v B) (v F) := by
  obtain ⟨hab, hac, hbc⟩ := ho.distinct
  obtain ⟨haf, _, hfc⟩ := ho.symm.distinct
  exact sOppSide_of_angle_split (hθ.not_collinear c hρ hab.symm hbc hac)
    (hθ.not_collinear c hρ haf.symm hfc hac)
    (hθ.inscribedAngle_mem c hρ ho.cross.distinct.2.1 hab haf).2
    (hθ.angle_split_of_oppositeArcs c hρ ho)

theorem exists_diagonal_mark (hs : s(A, C) = s(D, E)) (ho : OppositeArcs A C B F)
    {Y W : ℂ} (hy : Y ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
    (hw : W ∈ segment ℝ (circleMap c ρ (θ D)) (circleMap c ρ (θ F))) :
    ∃ Z ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)), Wbtw ℝ Y Z W := by
  let v t := circleMap c ρ (θ t)
  have hd : v D ∈ line[ℝ, v A, v C] := by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
  have hop := wOppSide_of_closed_marks (hθ.sOppSide_of_oppositeArcs c hρ ho) hd hy hw
  have hball (t : Fin (n + 1)) := circleMap_mem_closedBall c hρ.le (θ t)
  exact exists_chord_mark_of_wOppSide (circleMap_mem_sphere c hρ.le (θ A))
    (circleMap_mem_sphere c hρ.le (θ C)) ((hθ.vertices_injective c hρ).ne ho.distinct.2.1) hop
    ((convex_closedBall c ρ).segment_subset (hball A) (hball B) hy)
    ((convex_closedBall c ρ).segment_subset (hball D) (hball F) hw)

theorem exists_strict_chord_intersection (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    ∃ Z, Sbtw ℝ (v A) Z (v C) ∧ Sbtw ℝ (v B) Z (v F) := by
  obtain ⟨Z, hz, hbf⟩ := hθ.exists_diagonal_mark c hρ rfl ho
    (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hac := mem_segment_iff_wbtw.mp hz
  have h₁ := hθ.sOppSide_of_oppositeArcs c hρ ho
  have h₂ := hθ.sOppSide_of_oppositeArcs c hρ ho.cross
  exact ⟨Z, ⟨hac, ne_of_mem_of_not_mem hbf.mem_affineSpan h₂.left_notMem,
    ne_of_mem_of_not_mem hbf.mem_affineSpan h₂.right_notMem⟩,
    ⟨hbf, ne_of_mem_of_not_mem hac.mem_affineSpan h₁.left_notMem,
    ne_of_mem_of_not_mem hac.mem_affineSpan h₁.right_notMem⟩⟩

theorem comparison_two_faces_of_chord_bounds [NeZero n] (hh : SideBounds ρ θ h)
    {P x y : ℝ} {R : SideReading} (hr : OrientationIndependent R) (hc : TriangleComparison P R)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (hj : s(D, F) = s(j, j + 1))
    (ho : OppositeArcs A C B F)
    (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
    (hac : |h C - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hef : |h F - h E| ≤ dist (circleMap c ρ (θ E)) (circleMap c ρ (θ F)))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  obtain ⟨Z, hz, hb⟩ := hθ.exists_diagonal_mark c hρ hs ho
    (mark_mem_of_pair c ρ θ hi hx) (mark_mem_of_pair c ρ θ hj hy)
  exact hθ.comparison_two_faces_of_oppositeArcs c hρ hh hr hc hi hs hj ho hbc hac hef hx hy hz hb

end Ordered

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

theorem OppositeArcs.extend {ι : Type*} [LinearOrder ι] {D E B F K : ι}
    (h₁ : OppositeArcs D E B F) (h₂ : OppositeArcs D F E K) :
    OppositeArcs D E B K := by
  simp only [OppositeArcs, uIoo_eq_union, mem_union, mem_Ioo, mem_uIcc] at h₁ h₂ ⊢
  grind

theorem convex_wOppSide {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : AffineSubspace ℝ V} {x p : V} (hx : x ∉ s) (hp : p ∈ s) :
    Convex ℝ {y | s.WOppSide x y} := by
  rw [AffineSubspace.setOfPred_wOppSide_eq_image2 hx hp, ← Set.image_prod]
  exact ((convex_Iic (0 : ℝ)).prod s.convex).linear_image
    ((LinearMap.fst ℝ ℝ V).smulRight (x - p) + LinearMap.snd ℝ ℝ V)

namespace Ordered

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ}
  {A B C D E F G H K : Fin (n + 1)} (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem wOppSide_of_three_faces (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (ho₁ : OppositeArcs A C B F) (ho₂ : OppositeArcs D F E K)
    {Y W : ℂ} (hy : Y ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
    (hw : W ∈ segment ℝ (circleMap c ρ (θ G)) (circleMap c ρ (θ K))) :
    let v t := circleMap c ρ (θ t)
    line[ℝ, v A, v C].WOppSide Y W := by
  let v t := circleMap c ρ (θ t)
  have ha := left_mem_affineSpan_pair ℝ (v A) (v C)
  have hd : v D ∈ segment ℝ (v A) (v C) := by
    rw [segment_eq_of_pair v hs]
    exact left_mem_segment _ _ _
  have hg : v G ∈ segment ℝ (v D) (v F) := by
    rw [segment_eq_of_pair v ht]
    exact left_mem_segment _ _ _
  have hf := hθ.sOppSide_of_oppositeArcs c hρ ho₁
  have hk := hθ.sOppSide_of_oppositeArcs c hρ (((ho₁.of_pair hs).extend ho₂).of_pair hs.symm)
  have hconv := convex_wOppSide hf.left_notMem ha
  have hbd := AffineSubspace.wOppSide_of_right_mem (v B) (mem_segment_iff_wbtw.mp hd).mem_affineSpan
  have hbg := hconv.segment_subset hbd hf.wOppSide hg
  have hbw := hconv.segment_subset hbg hk.wOppSide hw
  exact ((mem_segment_iff_wbtw.mp hy).wSameSide₂₃ ha).trans_wOppSide hbw hf.left_notMem

theorem exists_two_diagonal_marks (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (ho₁ : OppositeArcs A C B F) (ho₂ : OppositeArcs D F E K)
    {Y W : ℂ} (hy : Y ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
    (hw : W ∈ segment ℝ (circleMap c ρ (θ G)) (circleMap c ρ (θ K))) :
    let v t := circleMap c ρ (θ t)
    ∃ Z ∈ segment ℝ (v A) (v C), ∃ T ∈ segment ℝ (v D) (v F),
      Wbtw ℝ Y Z W ∧ Wbtw ℝ Z T W := by
  let v t := circleMap c ρ (θ t)
  have hop := hθ.wOppSide_of_three_faces c hρ hs ht ho₁ ho₂ hy hw
  have hball (t : Fin (n + 1)) := circleMap_mem_closedBall c hρ.le (θ t)
  obtain ⟨Z, hz, hb⟩ := exists_chord_mark_of_wOppSide
    (circleMap_mem_sphere c hρ.le (θ A)) (circleMap_mem_sphere c hρ.le (θ C))
    ((hθ.vertices_injective c hρ).ne ho₁.distinct.2.1) hop
    ((convex_closedBall c ρ).segment_subset (hball A) (hball B) hy)
    ((convex_closedBall c ρ).segment_subset (hball G) (hball K) hw)
  obtain ⟨T, hT, hb'⟩ := hθ.exists_diagonal_mark c hρ ht ho₂ ((segment_eq_of_pair v hs) ▸ hz) hw
  exact ⟨Z, hz, T, hT, hb, hb'⟩

end Ordered

variable {P : ℝ} {R : SideReading}

theorem TriangleComparison.across_two_diagonals {ι : Type*} {v : ι → ℂ} {h : ι → ℝ}
    {A B C D E F G H K : ι} {Y Z T W : ℂ} (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) (hu : TriangleBounds v h A B C)
    (hv : TriangleBounds v h D E F) (hw : TriangleBounds v h G H K)
    (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (hα : ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π)
    (hβ : ∠ (v D) (v E) (v F) + ∠ (v G) (v K) (v H) = π)
    (hY : Y ∈ segment ℝ (v A) (v B)) (hZ : Z ∈ segment ℝ (v A) (v C))
    (hT : T ∈ segment ℝ (v D) (v F)) (hW : W ∈ segment ℝ (v G) (v K))
    (hb : Wbtw ℝ Y Z W) (hb' : Wbtw ℝ Z T W) :
    exitAt R (v H) (v G) (v K) W (h G) (h K) -
      entryAt R (v C) (v A) (v B) Y (h A) (h B) ≤ P * dist W Y := by
  have h₁ := hu.comparison hc hY hZ
  rw [hr.diagonal_eq hu.noncollinear hu.ac hs hα hZ] at h₁
  exact comparison_trans hb h₁ (hc.across_diagonal hr hv hw ht hβ
    ((segment_eq_of_pair v hs) ▸ hZ) hT hW hb')

theorem Ordered.comparison_three_faces_of_chord_bounds {n : ℕ} [NeZero n]
    {θ h : Fin (n + 1) → ℝ} {ρ x y : ℝ} {i j A B C D E F G H K : Fin (n + 1)}
    (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
    (hr : OrientationIndependent R) (hc : TriangleComparison P R)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (ht : s(D, F) = s(G, H))
    (hj : s(G, K) = s(j, j + 1)) (ho₁ : OppositeArcs A C B F) (ho₂ : OppositeArcs D F E K)
    (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
    (hac : |h C - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hef : |h F - h E| ≤ dist (circleMap c ρ (θ E)) (circleMap c ρ (θ F)))
    (hdf : |h F - h D| ≤ dist (circleMap c ρ (θ D)) (circleMap c ρ (θ F)))
    (hhk : |h K - h H| ≤ dist (circleMap c ρ (θ H)) (circleMap c ρ (θ K)))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let v t := circleMap c ρ (θ t)
  obtain ⟨hAB, hAC, hBC⟩ := ho₁.distinct
  obtain ⟨hDE, hDF, hEF⟩ := ho₂.distinct
  obtain ⟨hGK, hGH, hKH⟩ := (ho₂.symm.of_pair ht).distinct
  have hu : TriangleBounds v h A B C :=
    ⟨hθ.not_collinear c hρ hAB hAC hBC, hθ.side_bound_of_pair c hρ hh hi, hbc, hac⟩
  have hv : TriangleBounds v h D E F :=
    ⟨hθ.not_collinear c hρ hDE hDF hEF, label_bound_of_pair v hs hac, hef, hdf⟩
  have hw : TriangleBounds v h G H K :=
    ⟨hθ.not_collinear c hρ hGH hGK hKH.symm, label_bound_of_pair v ht hdf, hhk,
      hθ.side_bound_of_pair c hρ hh hj⟩
  have hY := mark_mem_of_pair c ρ θ hi hx
  have hW := mark_mem_of_pair c ρ θ hj hy
  obtain ⟨Z, hz, T, hT, hb, hb'⟩ := hθ.exists_two_diagonal_marks c hρ hs ht ho₁ ho₂ hY hW
  rw [← (hθ.readings_mark c hρ hh hr hi hAC.symm hBC.symm hx).1,
    ← (hθ.readings_mark c hρ hh hr hj hGH.symm hKH.symm hy).2]
  exact hc.across_two_diagonals hr hu hv hw hs ht
    (hθ.angle_add_angle_eq_pi_of_pair c hρ hs ho₁)
    (hθ.angle_add_angle_eq_pi_of_pair c hρ ht ho₂) hY hz hT hW hb hb'

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set

private def OnEar (r u b i : Fin 5) : Prop :=
  ∃ A C, s(A, C) = s(r, u) ∧ s(A, b) = s(i, i + 1) ∧ ∃ l, s(b, C) = s(l, l + 1)

private theorem fan_sides (r i : Fin 5) :
    OnEar r (r + 2) (r + 1) i ∨ OnEar r (r + 3) (r + 4) i ∨ i = r + 2 := by
  simp only [OnEar, Sym2.eq_iff]
  decide +revert

private theorem fan_arcs (r : Fin 5) :
    OppositeArcs r (r + 2) (r + 1) (r + 3) ∧
    OppositeArcs r (r + 3) (r + 4) (r + 2) := by
  decide +revert

private theorem OnEar.other {r u b i j A C : Fin 5} (hj : OnEar r u b j)
    (hs : s(A, C) = s(r, u)) (hi : s(A, b) = s(i, i + 1)) (hij : i ≠ j) :
    s(b, C) = s(j, j + 1) := by
  have hinj : Function.Injective (fun l : Fin 5 => s(l, l + 1)) := by
    simp only [Function.Injective, Sym2.eq_iff]
    decide
  obtain ⟨G, H, ht, hg, _⟩ := hj
  rcases Sym2.eq_iff.mp (hs.trans ht.symm) with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact (hij (hinj (hi.symm.trans hg))).elim
  · exact Sym2.eq_swap.trans hg

variable {P ρ x y : ℝ} {R : SideReading} {θ h : Fin 5 → ℝ} {i j r : Fin 5}

namespace Ordered

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
  (hr : OrientationIndependent R) (hc : TriangleComparison P R)
  {u v b k m : Fin 5}
include hθ hρ hh hr hc

private theorem comparison_from_ear (hm : s(u, v) = s(m, m + 1))
    (ho : OppositeArcs r u b v) (ho' : OppositeArcs r v k u)
    (hru : |h u - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ u)))
    (hrv : |h v - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ v)))
    (hi : OnEar r u b i) (hj : OnEar r u b j ∨ OnEar r v k j ∨ j = m)
    (hij : i ≠ j) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let p t := circleMap c ρ (θ t)
  obtain ⟨A, C, hs, hi, l, hl⟩ := hi
  have hac := label_bound_of_pair p hs.symm hru
  have hbc := hθ.side_bound_of_pair c hρ hh hl
  have harc := ho.of_pair hs.symm
  rcases hj with hj | hj | rfl
  · obtain ⟨hab, hAC, hBC⟩ := harc.distinct
    have hi' := Sym2.eq_swap.trans hi
    have hu : TriangleBounds p h b A C :=
      ⟨hθ.not_collinear c hρ hab.symm hBC hAC, hθ.side_bound_of_pair c hρ hh hi', hac, hbc⟩
    exact hθ.comparison_one_face c hρ hh hr hc hu hi' (hj.other hs hi hij) hx hy
  · obtain ⟨G, H, ht, hj, l', hl'⟩ := hj
    exact hθ.comparison_three_faces_of_chord_bounds c hρ hh hr hc hi hs ht.symm hj
      harc ho'.symm hbc hac (hθ.side_bound_of_pair c hρ hh hm) hrv
      (hθ.side_bound_of_pair c hρ hh (Sym2.eq_swap.trans hl')) hx hy
  · exact hθ.comparison_two_faces_of_chord_bounds c hρ hh hr hc hi
      (hs.trans Sym2.eq_swap) hm harc hbc hac hrv hx hy

private theorem comparison_from_middle (hi : s(u, v) = s(i, i + 1))
    (ho : OppositeArcs r u b v)
    (hru : |h u - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ u)))
    (hrv : |h v - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ v)))
    (hj : OnEar r u b j) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let p t := circleMap c ρ (θ t)
  obtain ⟨A, C, hs, hj, l, hl⟩ := hj
  exact hθ.comparison_two_faces_of_chord_bounds c hρ hh hr hc hi
    (Sym2.eq_swap.trans hs.symm) hj ho.swap.symm
    (label_bound_of_pair p Sym2.eq_swap hrv) (label_bound_of_pair p Sym2.eq_swap hru)
    (hθ.side_bound_of_pair c hρ hh (Sym2.eq_swap.trans hl)) hx hy

theorem comparison_pentagon_of_fan
    (h₂ : |h (r + 2) - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ (r + 2))))
    (h₃ : |h (r + 3) - h r| ≤ dist (circleMap c ρ (θ r)) (circleMap c ρ (θ (r + 3))))
    (hij : i ≠ j) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  have hm : s(r + 2, r + 3) = s(r + 2, r + 2 + 1) := by rw [add_assoc]; rfl
  have hm' := Sym2.eq_swap.trans hm
  obtain ⟨ho, ho'⟩ := fan_arcs r
  have hj := fan_sides r j
  rcases fan_sides r i with hi | hi | rfl
  · exact hθ.comparison_from_ear c hρ hh hr hc hm ho ho' h₂ h₃ hi hj hij hx hy
  · exact hθ.comparison_from_ear c hρ hh hr hc hm' ho' ho h₃ h₂ hi
      (or_left_comm.mp hj) hij hx hy
  · rcases hj with hj | hj | hj
    · exact hθ.comparison_from_middle c hρ hh hr hc hm ho h₂ h₃ hj hx hy
    · exact hθ.comparison_from_middle c hρ hh hr hc hm' ho' h₃ h₂ hj hx hy
    · exact (hij hj.symm).elim

end Ordered

def HasPentagonFans : Prop :=
  ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ → ∀ ⦃θ h : Fin 5 → ℝ⦄, Ordered θ → SideBounds ρ θ h →
    let p t := circleMap c ρ (θ t)
    ∃ r : Fin 5, |h (r + 2) - h r| ≤ dist (p r) (p (r + 2)) ∧
      |h (r + 3) - h r| ≤ dist (p r) (p (r + 3))

theorem TriangleComparison.pentagonComparison_of_fans (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) (hf : HasPentagonFans) : PentagonComparison P R := by
  intro c ρ hρ θ h hθ hh
  obtain ⟨r, h₂, h₃⟩ := hf c hρ hθ hh
  intro i j hij x hx y hy
  exact hθ.comparison_pentagon_of_fan c hρ hh hr hc h₂ h₃ hij hx hy

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

theorem label_pairing_le_max (a b c f : ℝ) :
    |c - a| + |f - b| ≤ max (|b - a| + |f - c|) (|c - b| + |a - f|) := by
  rcases abs_choice (c - a) with hx | hx <;> rcases abs_choice (f - b) with hy | hy
  · apply le_max_of_le_right
    linarith only [hx, hy, le_abs_self (c - b), neg_le_abs (a - f)]
  · apply le_max_of_le_left
    linarith only [hx, hy, le_abs_self (b - a), neg_le_abs (f - c)]
  · apply le_max_of_le_left
    linarith only [hx, hy, neg_le_abs (b - a), le_abs_self (f - c)]
  · apply le_max_of_le_right
    linarith only [hx, hy, neg_le_abs (c - b), le_abs_self (a - f)]

section Crossing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B C F Z : V}

private theorem dist_lt_via_chord (hac : Sbtw ℝ A Z C) (hb : B ∉ line[ℝ, A, C]) :
    dist A B < dist A Z + dist Z B := by
  refine dist_lt_dist_add_dist_iff.mpr fun h => hb ?_
  rw [← affineSpan_pair_eq_of_right_mem_of_ne hac.wbtw.mem_affineSpan hac.ne_left]
  exact h.right_mem_affineSpan_of_left_ne hac.left_ne

theorem opposite_side_sum_lt_of_crossing (hac : Sbtw ℝ A Z C) (hbf : Sbtw ℝ B Z F)
    (hop : line[ℝ, A, C].SOppSide B F) :
    dist A B + dist C F < dist A C + dist B F := by
  have hf : F ∉ line[ℝ, C, A] := by
    rw [AffineSubspace.affineSpan_pair_comm]
    exact hop.right_notMem
  refine (add_lt_add (dist_lt_via_chord hac hop.left_notMem)
    (dist_lt_via_chord hac.symm hf)).trans_eq ?_
  rw [_root_.dist_comm C Z, _root_.dist_comm Z B, ← hac.wbtw.dist_add_dist, ← hbf.wbtw.dist_add_dist]
  ac_rfl

end Crossing

namespace Ordered

section Quadrilateral

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ : ℝ} {A B C F : Fin (n + 1)}
  (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (ho : OppositeArcs A C B F)
include hθ hρ ho

theorem max_side_sums_lt_diagonal_sum :
    let v t := circleMap c ρ (θ t)
    max (dist (v A) (v B) + dist (v C) (v F)) (dist (v B) (v C) + dist (v F) (v A)) <
      dist (v A) (v C) + dist (v B) (v F) := by
  let v t := circleMap c ρ (θ t)
  obtain ⟨Z, hac, hbf⟩ := hθ.exists_strict_chord_intersection c hρ ho
  refine max_lt (opposite_side_sum_lt_of_crossing hac hbf
    (hθ.sOppSide_of_oppositeArcs c hρ ho)) ?_
  rw [_root_.dist_comm (v A) (v C), add_comm (dist (v C) (v A))]
  exact opposite_side_sum_lt_of_crossing hbf hac.symm
    (hθ.sOppSide_of_oppositeArcs c hρ ho.cross.symm)

variable (hab : |h B - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
  (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
  (hcf : |h F - h C| ≤ dist (circleMap c ρ (θ C)) (circleMap c ρ (θ F)))
  (hfa : |h A - h F| ≤ dist (circleMap c ρ (θ F)) (circleMap c ρ (θ A)))
include hab hbc hcf hfa

theorem diagonal_label_sum_lt :
    let v t := circleMap c ρ (θ t)
    |h C - h A| + |h F - h B| < dist (v A) (v C) + dist (v B) (v F) := by
  refine (label_pairing_le_max (h A) (h B) (h C) (h F)).trans_lt ?_
  exact (max_le_max (add_le_add hab hcf) (add_le_add hbc hfa)).trans_lt
    (hθ.max_side_sums_lt_diagonal_sum c hρ ho)

theorem strict_diagonal_of_oppositeArcs :
    let v t := circleMap c ρ (θ t)
    |h C - h A| < dist (v A) (v C) ∨ |h F - h B| < dist (v B) (v F) :=
  lt_or_lt_of_add_lt_add (hθ.diagonal_label_sum_lt c hρ ho hab hbc hcf hfa)

end Quadrilateral

variable {θ h : Fin 5 → ℝ} {ρ : ℝ} {i : Fin 5} (hθ : Ordered θ) (c : ℂ)
  (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
include hθ hρ hh

theorem strict_second_diagonal
    (h₂ : |h (i + 2) - h i| ≤ dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 2)))) :
    let v t := circleMap c ρ (θ t)
    |h (i + 3) - h i| < dist (v i) (v (i + 3)) ∨
      |h (i + 4) - h (i + 2)| < dist (v (i + 2)) (v (i + 4)) := by
  have ho : ∀ j : Fin 5, OppositeArcs j (j + 3) (j + 2) (j + 4) := by decide
  have hs := (hθ.sideBounds_iff c hρ h).mp hh
  have h₂₃ := hs (i + 2)
  have h₃₄ := hs (i + 3)
  have h₄₀ := hs (i + 4)
  rw [add_assoc] at h₂₃ h₃₄ h₄₀
  rw [show (4 : Fin 5) + 1 = 0 from rfl, add_zero] at h₄₀
  exact hθ.strict_diagonal_of_oppositeArcs c hρ (ho i) h₂ h₂₃ h₃₄ h₄₀

theorem exists_pentagon_fan_of_diagonal
    (h₂ : |h (i + 2) - h i| ≤ dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 2)))) :
    let v t := circleMap c ρ (θ t)
    ∃ r : Fin 5, |h (r + 2) - h r| ≤ dist (v r) (v (r + 2)) ∧
      |h (r + 3) - h r| ≤ dist (v r) (v (r + 3)) := by
  rcases hθ.strict_second_diagonal c hρ hh h₂ with h₃ | h₄
  · exact ⟨i, h₂, h₃.le⟩
  · refine ⟨i + 2, ?_, ?_⟩
    · rw [add_assoc]
      exact h₄.le
    · rw [add_assoc, show (2 : Fin 5) + 3 = 0 from rfl, add_zero, abs_sub_comm, _root_.dist_comm]
      exact h₂

end Ordered

theorem hasPentagonFans_iff_diagonal : HasPentagonFans ↔
    ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ → ∀ ⦃θ h : Fin 5 → ℝ⦄, Ordered θ → SideBounds ρ θ h →
      let v t := circleMap c ρ (θ t)
      ∃ i : Fin 5, |h (i + 2) - h i| ≤ dist (v i) (v (i + 2)) := by
  constructor
  · intro hf c ρ hρ θ h hθ hh
    obtain ⟨r, h₂, _⟩ := hf c hρ hθ hh
    exact ⟨r, h₂⟩
  · intro hd c ρ hρ θ h hθ hh
    obtain ⟨i, h₂⟩ := hd c hρ hθ hh
    exact hθ.exists_pentagon_fan_of_diagonal c hρ hh h₂

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

theorem sum_gap {n : ℕ} (θ : Fin (n + 1) → ℝ) : ∑ i, gap θ i = 2 * π := by
  have hg (i : Fin (n + 1)) :
      gap θ i = (θ (i + 1) - θ i) + if i = Fin.last n then 2 * π else 0 := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [gap, if_pos rfl, Fin.last_add_one, if_pos rfl, add_sub_right_comm]
    · simp [gap, hi]
  have hrot : ∑ i, θ (i + 1) = ∑ i, θ i := Equiv.sum_comp (Equiv.addRight 1) θ
  simp [hg, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrot]

end DelaunayDirect.TerminalRefinement

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

namespace BoundaryRun

variable {n : ℕ} (i : Fin (n + 1))

def arcIndex : Equiv.Perm (Fin (n + 1)) := Equiv.addLeft (i + 1)

@[simp] theorem arcIndex_zero : arcIndex i 0 = i + 1 := add_zero _

@[simp] theorem arcIndex_last : arcIndex i (Fin.last n) = i := by
  change i + 1 + Fin.last n = i
  rw [add_right_comm, add_assoc, Fin.last_add_one, add_zero]

def arcSide (k : Fin n) : Fin (n + 1) := arcIndex i k.castSucc

theorem arcIndex_succ (k : Fin n) : arcIndex i k.succ = arcSide i k + 1 := by
  change i + 1 + k.succ = i + 1 + k.castSucc + 1
  rw [add_assoc (i + 1), Fin.coeSucc_eq_succ]

theorem arcSide_ne (k : Fin n) : arcSide i k ≠ i :=
  fun h => k.castSucc_ne_last ((arcIndex i).injective (h.trans (arcIndex_last i).symm))

theorem existsUnique_arcSide_iff (v : Fin (n + 1)) :
    (∃! k, arcSide i k = v) ↔ v ≠ i := by
  constructor
  · rintro ⟨k, rfl, _⟩
    exact arcSide_ne i k
  · intro h
    obtain ⟨t, rfl⟩ := (arcIndex i).surjective v
    rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
    · exact ⟨k, rfl, fun l hl => Fin.castSucc_injective _ ((arcIndex i).injective hl)⟩
    · exact (h (arcIndex_last i)).elim

end BoundaryRun

open BoundaryRun

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b) (i : C.Vertex) (x : ℝ)

def arcLift (t : C.Vertex) : ℝ :=
  x + Fin.partialSum (fun k => gap C.θ (arcSide i k)) t

@[simp] theorem arcLift_zero : C.arcLift i x 0 = x := by
  rw [arcLift, Fin.partialSum_zero, add_zero]

theorem arcLift_succ (k : Fin C.n) :
    C.arcLift i x k.succ = C.arcLift i x k.castSucc + gap C.θ (arcSide i k) := by
  rw [arcLift, Fin.partialSum_succ, arcLift, add_assoc]

theorem sum_gap_arcSide : ∑ k, gap C.θ (arcSide i k) = 2 * π - gap C.θ i := by
  have h := Equiv.sum_comp (arcIndex i) (gap C.θ)
  rw [Fin.sum_univ_castSucc, arcIndex_last, sum_gap] at h
  exact eq_sub_of_add_eq h

theorem arcLift_last :
    C.arcLift i x (Fin.last C.n) = x + (2 * π - gap C.θ i) := by
  rw [arcLift, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, C.sum_gap_arcSide]

theorem circleMap_arcLift {x : ℝ} (hx : circleMap C.center C.radius x = C.vertex (i + 1))
    (t : C.Vertex) :
    circleMap C.center C.radius (C.arcLift i x t) = C.vertex (arcIndex i t) := by
  induction t using Fin.induction with
  | zero => rw [C.arcLift_zero, arcIndex_zero, hx]
  | succ k ih =>
    rw [C.arcLift_succ, arcIndex_succ, ← sub_left_inj (a := C.center), ← C.rotate_gap,
      arcSide, ← ih, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul,
      one_mul, add_comm]

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

def exitArc : (D.cell j.castSucc).Vertex → ℝ :=
  (D.cell j.castSucc).arcLift (D.cell j.castSucc).exit
    ((D.cell j.castSucc).θ ((D.cell j.castSucc).exit + 1))

def entryArc : (D.cell j.succ).Vertex → ℝ :=
  (D.cell j.succ).arcLift (D.cell j.succ).entry (D.exitArc j (Fin.last _))

theorem entryArc_zero : D.entryArc j 0 = D.exitArc j (Fin.last _) :=
  (D.cell j.succ).arcLift_zero _ _

theorem exitArc_span :
    D.exitArc j (Fin.last _) - D.exitArc j 0 = 2 * π - 2 * D.exitAngle j := by
  rw [exitArc, AuxiliaryCell.arcLift_last, AuxiliaryCell.arcLift_zero, add_sub_cancel_left,
    exitAngle, oppositeAngle, mul_div_cancel₀ _ two_ne_zero]

theorem entryArc_span :
    D.entryArc j (Fin.last _) - D.entryArc j 0 = 2 * π - 2 * D.entryAngle j := by
  rw [entryArc, AuxiliaryCell.arcLift_last, AuxiliaryCell.arcLift_zero, add_sub_cancel_left,
    entryAngle, oppositeAngle, mul_div_cancel₀ _ two_ne_zero]

theorem entryArc_last_eq_iff :
    D.entryArc j (Fin.last _) = D.exitArc j 0 + 2 * π ↔ D.exitAngle j + D.entryAngle j = π := by
  have he := D.exitArc_span j
  have hi := D.entryArc_span j
  rw [D.entryArc_zero] at hi
  constructor <;> intro h <;> linarith only [he, hi, h]

theorem circleMap_exitArc (t : (D.cell j.castSucc).Vertex) :
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.exitArc j t) =
      (D.cell j.castSucc).vertex (arcIndex (D.cell j.castSucc).exit t) :=
  (D.cell j.castSucc).circleMap_arcLift _ rfl t

theorem circleMap_exitArc_endpoints :
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.exitArc j 0) =
        (D.separator j).U ∧
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.exitArc j (Fin.last _)) =
        (D.separator j).L := by
  rw [D.circleMap_exitArc, D.circleMap_exitArc, arcIndex_zero, arcIndex_last]
  exact (D.exit_endpoints j).symm

theorem circleMap_entryArc_of_tie (h : D.exitAngle j + D.entryAngle j = π)
    (t : (D.cell j.succ).Vertex) :
    circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.entryArc j t) =
      (D.cell j.succ).vertex (arcIndex (D.cell j.succ).entry t) := by
  obtain ⟨hc, hr⟩ := D.same_circle_of_tie j h
  rw [hc, hr, entryArc]
  apply (D.cell j.succ).circleMap_arcLift
  rw [← hc, ← hr, (D.circleMap_exitArc_endpoints j).2, (D.entry_endpoints j).2]

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real Set TerminalRefinement BoundaryRun

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

def tiedLast : ℕ := (D.cell j.castSucc).n + (D.cell j.succ).n - 1

theorem tiedLast_add_one :
    D.tiedLast j + 1 = (D.cell j.castSucc).n + (D.cell j.succ).n := by
  have := (D.cell j.succ).size
  unfold tiedLast
  omega

theorem tied_size : 4 ≤ D.tiedLast j + 1 := by
  rw [D.tiedLast_add_one]
  have := (D.cell j.castSucc).size
  have := (D.cell j.succ).size
  omega

instance instNeZeroTiedLast : NeZero (D.tiedLast j) := by
  have := D.tied_size j
  exact NeZero.of_pos (by omega)

abbrev TiedVertex := Fin (D.tiedLast j + 1)
abbrev TiedStep := Fin (D.cell j.castSucc).n ⊕ Fin (D.cell j.succ).n

def tiedSideStart : D.TiedStep j ≃ D.TiedVertex j :=
  finSumFinEquiv.trans (finCongr (D.tiedLast_add_one j).symm)

@[simp] theorem tiedSideStart_exit_val (k : Fin (D.cell j.castSucc).n) :
    (D.tiedSideStart j (.inl k)).val = k.val := rfl

@[simp] theorem tiedSideStart_entry_val (k : Fin (D.cell j.succ).n) :
    (D.tiedSideStart j (.inr k)).val = (D.cell j.castSucc).n + k.val := rfl

@[simp] theorem tiedSideStart_zero : D.tiedSideStart j (.inl 0) = 0 := Fin.ext rfl

def tiedAngles (v : D.TiedVertex j) : ℝ :=
  Fin.append (fun k => D.exitArc j k.castSucc) (fun k => D.entryArc j k.castSucc)
    (v.cast (D.tiedLast_add_one j))

theorem tiedAngles_exit (k : Fin (D.cell j.castSucc).n) :
    D.tiedAngles j (D.tiedSideStart j (.inl k)) = D.exitArc j k.castSucc :=
  Fin.append_left _ _ k

theorem tiedAngles_entry (k : Fin (D.cell j.succ).n) :
    D.tiedAngles j (D.tiedSideStart j (.inr k)) = D.entryArc j k.castSucc :=
  Fin.append_right _ _ k

theorem tiedAngles_zero : D.tiedAngles j 0 = D.exitArc j 0 := by
  simpa only [D.tiedSideStart_zero, Fin.castSucc_zero] using D.tiedAngles_exit j 0

def tiedExitIndex (v : (D.cell j.castSucc).Vertex) : D.TiedVertex j :=
  Fin.snoc (α := fun _ => D.TiedVertex j)
    (fun k => D.tiedSideStart j (.inl k)) (D.tiedSideStart j (.inr 0))
    ((arcIndex (D.cell j.castSucc).exit).symm v)

def tiedEntryIndex (v : (D.cell j.succ).Vertex) : D.TiedVertex j :=
  Fin.snoc (α := fun _ => D.TiedVertex j)
    (fun k => D.tiedSideStart j (.inr k)) 0 ((arcIndex (D.cell j.succ).entry).symm v)

@[simp] theorem tiedExitIndex_arcSide (k : Fin (D.cell j.castSucc).n) :
    D.tiedExitIndex j (arcSide (D.cell j.castSucc).exit k) = D.tiedSideStart j (.inl k) := by
  rw [tiedExitIndex, arcSide, Equiv.symm_apply_apply, Fin.snoc_castSucc]

@[simp] theorem tiedEntryIndex_arcSide (k : Fin (D.cell j.succ).n) :
    D.tiedEntryIndex j (arcSide (D.cell j.succ).entry k) = D.tiedSideStart j (.inr k) := by
  rw [tiedEntryIndex, arcSide, Equiv.symm_apply_apply, Fin.snoc_castSucc]

@[simp] theorem tiedExitIndex_exit :
    D.tiedExitIndex j (D.cell j.castSucc).exit = D.tiedSideStart j (.inr 0) := by
  rw [tiedExitIndex, (arcIndex _).symm_apply_eq.mpr (arcIndex_last _).symm, Fin.snoc_last]

@[simp] theorem tiedEntryIndex_entry : D.tiedEntryIndex j (D.cell j.succ).entry = 0 := by
  rw [tiedEntryIndex, (arcIndex _).symm_apply_eq.mpr (arcIndex_last _).symm, Fin.snoc_last]

@[simp] theorem tiedExitIndex_exit_add_one :
    D.tiedExitIndex j ((D.cell j.castSucc).exit + 1) = 0 := by
  simpa only [arcSide, Fin.castSucc_zero, arcIndex_zero, D.tiedSideStart_zero] using
    D.tiedExitIndex_arcSide j 0

@[simp] theorem tiedEntryIndex_entry_add_one :
    D.tiedEntryIndex j ((D.cell j.succ).entry + 1) = D.tiedSideStart j (.inr 0) := by
  simpa only [arcSide, Fin.castSucc_zero, arcIndex_zero] using D.tiedEntryIndex_arcSide j 0

theorem tiedSideStart_exit_lt_last (k : Fin (D.cell j.castSucc).n) :
    D.tiedSideStart j (.inl k) < Fin.last _ := by
  rw [Fin.lt_def, D.tiedSideStart_exit_val, Fin.val_last]
  have := D.tiedLast_add_one j
  have := (D.cell j.succ).size
  omega

theorem tiedSideStart_entry_eq_last_iff (k : Fin (D.cell j.succ).n) :
    D.tiedSideStart j (.inr k) = Fin.last _ ↔ k.succ = Fin.last _ := by
  simp only [Fin.ext_iff, D.tiedSideStart_entry_val, Fin.val_succ, Fin.val_last]
  have := D.tiedLast_add_one j
  omega

theorem tiedExitIndex_step (k : Fin (D.cell j.castSucc).n) :
    D.tiedExitIndex j (arcIndex (D.cell j.castSucc).exit k.succ) =
      D.tiedSideStart j (.inl k) + 1 := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (D.tiedSideStart_exit_lt_last j k), D.tiedSideStart_exit_val]
  rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨l, hl⟩ | hl
  · rw [hl, ← arcSide, D.tiedExitIndex_arcSide, D.tiedSideStart_exit_val]
    exact congrArg Fin.val hl.symm
  · rw [hl, arcIndex_last, D.tiedExitIndex_exit, D.tiedSideStart_entry_val, Fin.val_zero]
    exact congrArg Fin.val hl.symm

theorem tiedEntryIndex_step (k : Fin (D.cell j.succ).n) :
    D.tiedEntryIndex j (arcIndex (D.cell j.succ).entry k.succ) =
      D.tiedSideStart j (.inr k) + 1 := by
  rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨l, hl⟩ | hl
  · have hne := (D.tiedSideStart_entry_eq_last_iff j k).not.mpr (hl.trans_ne l.castSucc_ne_last)
    rw [hl, ← arcSide, D.tiedEntryIndex_arcSide, Fin.ext_iff,
      Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hne), D.tiedSideStart_entry_val,
      D.tiedSideStart_entry_val]
    exact congrArg ((D.cell j.castSucc).n + ·) (congrArg Fin.val hl.symm)
  · rw [hl, arcIndex_last, D.tiedEntryIndex_entry,
      (D.tiedSideStart_entry_eq_last_iff j k).mpr hl, Fin.last_add_one]

theorem tiedExitIndex_add_one {v : (D.cell j.castSucc).Vertex}
    (hv : v ≠ (D.cell j.castSucc).exit) :
    D.tiedExitIndex j (v + 1) = D.tiedExitIndex j v + 1 := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [← arcIndex_succ, D.tiedExitIndex_step, D.tiedExitIndex_arcSide]

theorem tiedEntryIndex_add_one {v : (D.cell j.succ).Vertex}
    (hv : v ≠ (D.cell j.succ).entry) :
    D.tiedEntryIndex j (v + 1) = D.tiedEntryIndex j v + 1 := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [← arcIndex_succ, D.tiedEntryIndex_step, D.tiedEntryIndex_arcSide]

theorem tied_side_cases (i : D.TiedVertex j) :
    (∃ v, v ≠ (D.cell j.castSucc).exit ∧ D.tiedExitIndex j v = i) ∨
    (∃ v, v ≠ (D.cell j.succ).entry ∧ D.tiedEntryIndex j v = i) := by
  obtain ⟨k | k, rfl⟩ := (D.tiedSideStart j).surjective i
  · exact .inl ⟨_, arcSide_ne _ k, D.tiedExitIndex_arcSide j k⟩
  · exact .inr ⟨_, arcSide_ne _ k, D.tiedEntryIndex_arcSide j k⟩

theorem tiedAngles_exitArc (t : (D.cell j.castSucc).Vertex) :
    D.tiedAngles j (D.tiedExitIndex j (arcIndex (D.cell j.castSucc).exit t)) =
      D.exitArc j t := by
  rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
  · rw [← arcSide, D.tiedExitIndex_arcSide, D.tiedAngles_exit]
  · rw [arcIndex_last, D.tiedExitIndex_exit, D.tiedAngles_entry, Fin.castSucc_zero,
      D.entryArc_zero]

theorem tiedAngles_entryArc (h : D.exitAngle j + D.entryAngle j = π)
    (t : (D.cell j.succ).Vertex) :
    (if t = Fin.last _ then D.tiedAngles j 0 + 2 * π else
      D.tiedAngles j (D.tiedEntryIndex j (arcIndex (D.cell j.succ).entry t))) =
        D.entryArc j t := by
  rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
  · rw [if_neg k.castSucc_ne_last, ← arcSide, D.tiedEntryIndex_arcSide,
      D.tiedAngles_entry]
  · rw [if_pos rfl, D.tiedAngles_zero, (D.entryArc_last_eq_iff j).mpr h]

theorem gap_tiedExitIndex {v : (D.cell j.castSucc).Vertex} (hv : v ≠ (D.cell j.castSucc).exit) :
    gap (D.tiedAngles j) (D.tiedExitIndex j v) = gap (D.cell j.castSucc).θ v := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [D.tiedExitIndex_arcSide, gap, if_neg (D.tiedSideStart_exit_lt_last j k).ne,
    ← D.tiedExitIndex_step, D.tiedAngles_exitArc, D.tiedAngles_exit, exitArc,
    AuxiliaryCell.arcLift_succ, add_sub_cancel_left]

theorem gap_tiedEntryIndex (h : D.exitAngle j + D.entryAngle j = π)
    {v : (D.cell j.succ).Vertex} (hv : v ≠ (D.cell j.succ).entry) :
    gap (D.tiedAngles j) (D.tiedEntryIndex j v) = gap (D.cell j.succ).θ v := by
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [D.tiedEntryIndex_arcSide, gap, if_congr (D.tiedSideStart_entry_eq_last_iff j k) rfl rfl,
    ← D.tiedEntryIndex_step, D.tiedAngles_entryArc j h, D.tiedAngles_entry, entryArc,
    AuxiliaryCell.arcLift_succ, add_sub_cancel_left]

theorem tiedAngles_ordered (h : D.exitAngle j + D.entryAngle j = π) :
    Ordered (D.tiedAngles j) := by
  have pos (i : D.TiedVertex j) : 0 < gap (D.tiedAngles j) i := by
    rcases D.tied_side_cases j i with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [D.gap_tiedExitIndex j hv]
      exact ((D.cell j.castSucc).ordered.gap_mem v).1
    · rw [D.gap_tiedEntryIndex j h hv]
      exact ((D.cell j.succ).ordered.gap_mem v).1
  refine ⟨Fin.strictMono_iff_lt_succ.mpr fun k => ?_, ?_⟩
  · simpa only [gap, if_neg k.castSucc_ne_last, Fin.coeSucc_eq_succ, sub_pos] using
      pos k.castSucc
  · simpa only [gap, ↓reduceIte, sub_pos] using pos (Fin.last _)

theorem oppositeAngle_tiedExitIndex {v : (D.cell j.castSucc).Vertex}
    (hv : v ≠ (D.cell j.castSucc).exit) :
    oppositeAngle (D.tiedAngles j) (D.tiedExitIndex j v) =
      oppositeAngle (D.cell j.castSucc).θ v := by
  rw [oppositeAngle, D.gap_tiedExitIndex j hv, oppositeAngle]

theorem oppositeAngle_tiedEntryIndex (h : D.exitAngle j + D.entryAngle j = π)
    {v : (D.cell j.succ).Vertex} (hv : v ≠ (D.cell j.succ).entry) :
    oppositeAngle (D.tiedAngles j) (D.tiedEntryIndex j v) =
      oppositeAngle (D.cell j.succ).θ v := by
  rw [oppositeAngle, D.gap_tiedEntryIndex j h hv, oppositeAngle]

def tiedVertex (i : D.TiedVertex j) : ℂ :=
  circleMap (D.cell j.castSucc).center (D.cell j.castSucc).radius (D.tiedAngles j i)

@[simp] theorem tiedVertex_exitIndex (v : (D.cell j.castSucc).Vertex) :
    D.tiedVertex j (D.tiedExitIndex j v) = (D.cell j.castSucc).vertex v := by
  obtain ⟨t, rfl⟩ := (arcIndex (D.cell j.castSucc).exit).surjective v
  rw [tiedVertex, D.tiedAngles_exitArc, D.circleMap_exitArc]

theorem tiedVertex_entryIndex (h : D.exitAngle j + D.entryAngle j = π)
    (v : (D.cell j.succ).Vertex) :
    D.tiedVertex j (D.tiedEntryIndex j v) = (D.cell j.succ).vertex v := by
  by_cases hv : v = (D.cell j.succ).entry
  · rw [hv, D.tiedEntryIndex_entry, tiedVertex, D.tiedAngles_zero,
      (D.circleMap_exitArc_endpoints j).1, (D.entry_endpoints j).1]
  obtain ⟨k, rfl, _⟩ := (existsUnique_arcSide_iff _ _).mpr hv
  rw [D.tiedEntryIndex_arcSide, tiedVertex, D.tiedAngles_entry, D.circleMap_entryArc_of_tie j h]
  rfl

theorem tiedExitIndex_endpoints {v : (D.cell j.castSucc).Vertex}
    (hv : v ≠ (D.cell j.castSucc).exit) :
    D.tiedVertex j (D.tiedExitIndex j v) = (D.cell j.castSucc).vertex v ∧
    D.tiedVertex j (D.tiedExitIndex j v + 1) = (D.cell j.castSucc).vertex (v + 1) := by
  rw [← D.tiedExitIndex_add_one j hv]
  exact ⟨D.tiedVertex_exitIndex j v, D.tiedVertex_exitIndex j _⟩

theorem tiedEntryIndex_endpoints (h : D.exitAngle j + D.entryAngle j = π)
    {v : (D.cell j.succ).Vertex} (hv : v ≠ (D.cell j.succ).entry) :
    D.tiedVertex j (D.tiedEntryIndex j v) = (D.cell j.succ).vertex v ∧
    D.tiedVertex j (D.tiedEntryIndex j v + 1) = (D.cell j.succ).vertex (v + 1) := by
  rw [← D.tiedEntryIndex_add_one j hv]
  exact ⟨D.tiedVertex_entryIndex j h v, D.tiedVertex_entryIndex j h _⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)
  (h : D.exitAngle j + D.entryAngle j = π)

def tiedCell :
    AuxiliaryCell (D.d j.castSucc.castSucc) (D.d j.succ.succ) where
  n := D.tiedLast j
  size := le_trans (by decide : 3 ≤ 4) (D.tied_size j)
  center := (D.cell j.castSucc).center
  radius := (D.cell j.castSucc).radius
  radius_pos := (D.cell j.castSucc).radius_pos
  θ := D.tiedAngles j
  ordered := D.tiedAngles_ordered j h
  entry := D.tiedExitIndex j (D.cell j.castSucc).entry
  exit := D.tiedEntryIndex j (D.cell j.succ).exit
  entryAt := by
    let i := D.tiedExitIndex j (D.cell j.castSucc).entry
    change (D.d j.castSucc.castSucc).elim (D.tiedVertex j i = 0)
      (fun d => s(D.tiedVertex j i, D.tiedVertex j (i + 1)) = s(d.L, d.U))
    obtain ⟨he, he'⟩ := D.tiedExitIndex_endpoints j (D.cell j.castSucc).entry_ne_exit
    dsimp only [i]
    rw [he, he']
    exact (D.cell j.castSucc).entryAt
  exitAt := by
    let i := D.tiedEntryIndex j (D.cell j.succ).exit
    change (D.d j.succ.succ).elim (D.tiedVertex j i = 1)
      (fun d => s(D.tiedVertex j i, D.tiedVertex j (i + 1)) = s(d.L, d.U))
    obtain ⟨he, he'⟩ := D.tiedEntryIndex_endpoints j h (D.cell j.succ).entry_ne_exit.symm
    dsimp only [i]
    rw [he, he']
    exact (D.cell j.succ).exitAt
  lt := by
    rw [← D.atCut_castSucc, ← D.atCut_succ]
    exact (D.mark_lt j.castSucc).trans (D.mark_lt j.succ)

theorem tiedCell_entry :
    (D.tiedCell j h).entry = D.tiedExitIndex j (D.cell j.castSucc).entry := rfl

theorem tiedCell_exit :
    (D.tiedCell j h).exit = D.tiedEntryIndex j (D.cell j.succ).exit := rfl

theorem tiedCell_lowerStart :
    (D.tiedCell j h).lowerStart = D.tiedExitIndex j (D.cell j.castSucc).lowerStart := by
  dsimp only [AuxiliaryCell.lowerStart, tiedCell]
  rw [← Option.elim_comp (D.tiedExitIndex j),
    D.tiedExitIndex_add_one j (D.cell j.castSucc).entry_ne_exit]

theorem tiedCell_upperEnd :
    (D.tiedCell j h).upperEnd = D.tiedEntryIndex j (D.cell j.succ).upperEnd := by
  dsimp only [AuxiliaryCell.upperEnd, tiedCell]
  rw [← Option.elim_comp (D.tiedEntryIndex j),
    D.tiedEntryIndex_add_one j (D.cell j.succ).entry_ne_exit.symm]

theorem oppositeAngle_tiedCell_entry :
    oppositeAngle (D.tiedCell j h).θ (D.tiedCell j h).entry =
      oppositeAngle (D.cell j.castSucc).θ (D.cell j.castSucc).entry :=
  D.oppositeAngle_tiedExitIndex j (D.cell j.castSucc).entry_ne_exit

theorem oppositeAngle_tiedCell_exit :
    oppositeAngle (D.tiedCell j h).θ (D.tiedCell j h).exit =
      oppositeAngle (D.cell j.succ).θ (D.cell j.succ).exit :=
  D.oppositeAngle_tiedEntryIndex j h (D.cell j.succ).entry_ne_exit.symm

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real
open scoped Fin.NatCast

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem run_steps_lt (h : a ≠ none ∨ b ≠ none) :
    C.lowerSteps < C.n ∧ C.upperSteps < C.n := by
  have ht := C.steps_total
  have hp := C.terminal_steps_pos
  cases a <;> cases b <;> simp [separatorCount] at h ht hp <;> omega

variable {m : ℕ} (f : C.Vertex → Fin (m + 1))
  (hf : ∀ s, f (C.sideStart s + 1) = f (C.sideStart s) + 1)
include hf

theorem map_lower (x : Fin (C.lowerSteps + 1)) :
    f (C.lower x) = f C.lowerStart + (x.val : Fin (m + 1)) := by
  induction x using Fin.induction with
  | zero => simp
  | succ x ih =>
    have hs := hf (.inl x)
    rw [C.sideStart_lower] at hs
    rw [C.lower_step, hs, ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      add_assoc]

theorem map_upper (y : Fin (C.upperSteps + 1)) :
    f (C.upper y) = f C.entry - (y.val : Fin (m + 1)) := by
  induction y using Fin.induction with
  | zero => simp
  | succ y ih =>
    have hs := hf (.inr y)
    rw [C.sideStart_upper, C.upper_step, ih, Fin.val_castSucc] at hs
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, eq_sub_iff_add_eq]
    exact hs.symm

end AuxiliaryCell

namespace RunGluing

variable {a b c : ℕ} (e : c = a + b)

def leftIndex (x : Fin (a + 1)) : Fin (c + 1) := ⟨x.val, by omega⟩

def rightIndex (y : Fin (b + 1)) : Fin (c + 1) := ⟨a + y.val, by omega⟩

@[simp] theorem val_leftIndex (x : Fin (a + 1)) : (leftIndex e x).val = x.val := rfl

@[simp] theorem val_rightIndex (y : Fin (b + 1)) : (rightIndex e y).val = a + y.val := rfl

theorem ofFn_join {α : Type*} {f : Fin (c + 1) → α} {p : Fin (a + 1) → α} {q : Fin (b + 1) → α}
    (hl : ∀ x, f (leftIndex e x) = p x) (hr : ∀ y, f (rightIndex e y) = q y) :
    List.ofFn f = (List.ofFn p).dropLast ++ List.ofFn q := by
  subst c
  rw [List.ofFn_succ_last (f := p), List.dropLast_concat,
    List.ofFn_add (n := a) (m := b + 1) (f := f)]
  exact congrArg₂ List.append (congrArg List.ofFn (funext fun i => hl i.castSucc))
    (congrArg List.ofFn (funext hr))

end RunGluing

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n) (j : Fin n)

theorem tiedExitIndex_sideStart (s : (D.cell j.castSucc).Step) :
    D.tiedExitIndex j ((D.cell j.castSucc).sideStart s + 1) =
      D.tiedExitIndex j ((D.cell j.castSucc).sideStart s) + 1 := by
  apply D.tiedExitIndex_add_one
  have hs := ((D.cell j.castSucc).mem_range_sideStart _).mp ⟨s, rfl⟩
  exact hs.2.resolve_left ((D.exit_none_iff _).not.mpr j.castSucc_ne_last)

theorem tiedEntryIndex_sideStart (s : (D.cell j.succ).Step) :
    D.tiedEntryIndex j ((D.cell j.succ).sideStart s + 1) =
      D.tiedEntryIndex j ((D.cell j.succ).sideStart s) + 1 := by
  apply D.tiedEntryIndex_add_one
  have hs := ((D.cell j.succ).mem_range_sideStart _).mp ⟨s, rfl⟩
  exact hs.1.resolve_left ((D.entry_none_iff _).not.mpr j.succ_ne_zero)

theorem tied_lower_join :
    D.tiedExitIndex j (D.cell j.castSucc).exit =
      D.tiedEntryIndex j (D.cell j.succ).lowerStart := by
  have he : (D.cell j.succ).lowerStart = (D.cell j.succ).entry + 1 := by
    simp only [AuxiliaryCell.lowerStart, ← Fin.succ_castSucc, D.d_internal, Option.elim_some]
  rw [he, D.tiedExitIndex_exit, D.tiedEntryIndex_entry_add_one]

theorem tied_upper_join :
    D.tiedExitIndex j (D.cell j.castSucc).upperEnd =
      D.tiedEntryIndex j (D.cell j.succ).entry := by
  have he : (D.cell j.castSucc).upperEnd = (D.cell j.castSucc).exit + 1 := by
    simp only [AuxiliaryCell.upperEnd, D.d_internal, Option.elim_some]
  rw [he, D.tiedExitIndex_exit_add_one, D.tiedEntryIndex_entry]

variable (h : D.exitAngle j + D.entryAngle j = π)

private theorem lower_right_offset (x : Fin ((D.cell j.succ).lowerSteps + 1)) :
    D.tiedEntryIndex j ((D.cell j.succ).lower x) =
      D.tiedExitIndex j (D.cell j.castSucc).lowerStart +
        (((D.cell j.castSucc).lowerSteps + x.val : ℕ) : D.TiedVertex j) := by
  rw [(D.cell j.succ).map_lower _ (D.tiedEntryIndex_sideStart j), ← D.tied_lower_join,
    ← (D.cell j.castSucc).lower_last, (D.cell j.castSucc).map_lower _ (D.tiedExitIndex_sideStart j),
    Fin.val_last, Nat.cast_add, add_assoc]

private theorem upper_right_offset (y : Fin ((D.cell j.succ).upperSteps + 1)) :
    D.tiedEntryIndex j ((D.cell j.succ).upper y) =
      D.tiedExitIndex j (D.cell j.castSucc).entry -
        (((D.cell j.castSucc).upperSteps + y.val : ℕ) : D.TiedVertex j) := by
  rw [(D.cell j.succ).map_upper _ (D.tiedEntryIndex_sideStart j), ← D.tied_upper_join,
    ← (D.cell j.castSucc).upper_last, (D.cell j.castSucc).map_upper _ (D.tiedExitIndex_sideStart j),
    Fin.val_last, Nat.cast_add, sub_add_eq_sub_sub]

theorem tied_run_bounds :
    (D.cell j.castSucc).lowerSteps + (D.cell j.succ).lowerSteps < D.tiedLast j + 1 ∧
    (D.cell j.castSucc).upperSteps + (D.cell j.succ).upperSteps < D.tiedLast j + 1 := by
  have hl := (D.cell j.castSucc).run_steps_lt
    (.inr ((D.exit_none_iff _).not.mpr j.castSucc_ne_last))
  have hr := (D.cell j.succ).run_steps_lt
    (.inl ((D.entry_none_iff _).not.mpr j.succ_ne_zero))
  rw [D.tiedLast_add_one]
  exact ⟨Nat.add_lt_add hl.1 hr.1, Nat.add_lt_add hl.2 hr.2⟩

theorem tiedCell_lowerSteps :
    (D.tiedCell j h).lowerSteps = (D.cell j.castSucc).lowerSteps + (D.cell j.succ).lowerSteps := by
  have he := D.lower_right_offset j (Fin.last _)
  rw [AuxiliaryCell.lower_last, Fin.val_last] at he
  rw [AuxiliaryCell.lowerSteps, D.tiedCell_exit, D.tiedCell_lowerStart]
  dsimp only [tiedCell]
  rw [BoundaryRun.steps, he, add_sub_cancel_left]
  exact Fin.val_cast_of_lt (D.tied_run_bounds j).1

theorem tiedCell_upperSteps :
    (D.tiedCell j h).upperSteps = (D.cell j.castSucc).upperSteps + (D.cell j.succ).upperSteps := by
  have he := D.upper_right_offset j (Fin.last _)
  rw [AuxiliaryCell.upper_last, Fin.val_last] at he
  rw [AuxiliaryCell.upperSteps, D.tiedCell_upperEnd, D.tiedCell_entry]
  dsimp only [tiedCell]
  rw [BoundaryRun.steps, he, sub_sub_cancel]
  exact Fin.val_cast_of_lt (D.tied_run_bounds j).2

open RunGluing

theorem tiedCell_lower_left (x : Fin ((D.cell j.castSucc).lowerSteps + 1)) :
    (D.tiedCell j h).lower (leftIndex (D.tiedCell_lowerSteps j h) x) =
      D.tiedExitIndex j ((D.cell j.castSucc).lower x) := by
  rw [AuxiliaryCell.lower, BoundaryRun.forward, val_leftIndex, D.tiedCell_lowerStart]
  exact ((D.cell j.castSucc).map_lower _ (D.tiedExitIndex_sideStart j) x).symm

theorem tiedCell_lower_right (x : Fin ((D.cell j.succ).lowerSteps + 1)) :
    (D.tiedCell j h).lower (rightIndex (D.tiedCell_lowerSteps j h) x) =
      D.tiedEntryIndex j ((D.cell j.succ).lower x) := by
  rw [AuxiliaryCell.lower, BoundaryRun.forward, val_rightIndex, D.tiedCell_lowerStart]
  exact (D.lower_right_offset j x).symm

theorem tiedCell_upper_left (y : Fin ((D.cell j.castSucc).upperSteps + 1)) :
    (D.tiedCell j h).upper (leftIndex (D.tiedCell_upperSteps j h) y) =
      D.tiedExitIndex j ((D.cell j.castSucc).upper y) := by
  rw [AuxiliaryCell.upper, BoundaryRun.backward, val_leftIndex, D.tiedCell_entry]
  exact ((D.cell j.castSucc).map_upper _ (D.tiedExitIndex_sideStart j) y).symm

theorem tiedCell_upper_right (y : Fin ((D.cell j.succ).upperSteps + 1)) :
    (D.tiedCell j h).upper (rightIndex (D.tiedCell_upperSteps j h) y) =
      D.tiedEntryIndex j ((D.cell j.succ).upper y) := by
  rw [AuxiliaryCell.upper, BoundaryRun.backward, val_rightIndex, D.tiedCell_entry]
  exact (D.upper_right_offset j y).symm

theorem tiedCell_lowerPoint_left (x : Fin ((D.cell j.castSucc).lowerSteps + 1)) :
    (D.tiedCell j h).lowerPoint (leftIndex (D.tiedCell_lowerSteps j h) x) =
      (D.cell j.castSucc).lowerPoint x := by
  rw [AuxiliaryCell.lowerPoint, D.tiedCell_lower_left]
  exact D.tiedVertex_exitIndex j _

theorem tiedCell_lowerPoint_right (x : Fin ((D.cell j.succ).lowerSteps + 1)) :
    (D.tiedCell j h).lowerPoint (rightIndex (D.tiedCell_lowerSteps j h) x) =
      (D.cell j.succ).lowerPoint x := by
  rw [AuxiliaryCell.lowerPoint, D.tiedCell_lower_right]
  exact D.tiedVertex_entryIndex j h _

theorem tiedCell_upperPoint_left (y : Fin ((D.cell j.castSucc).upperSteps + 1)) :
    (D.tiedCell j h).upperPoint (leftIndex (D.tiedCell_upperSteps j h) y) =
      (D.cell j.castSucc).upperPoint y := by
  rw [AuxiliaryCell.upperPoint, D.tiedCell_upper_left]
  exact D.tiedVertex_exitIndex j _

theorem tiedCell_upperPoint_right (y : Fin ((D.cell j.succ).upperSteps + 1)) :
    (D.tiedCell j h).upperPoint (rightIndex (D.tiedCell_upperSteps j h) y) =
      (D.cell j.succ).upperPoint y := by
  rw [AuxiliaryCell.upperPoint, D.tiedCell_upper_right]
  exact D.tiedVertex_entryIndex j h _

theorem tiedCell_lowerPoint_ofFn :
    List.ofFn (D.tiedCell j h).lowerPoint =
      (List.ofFn (D.cell j.castSucc).lowerPoint).dropLast ++
        List.ofFn (D.cell j.succ).lowerPoint :=
  ofFn_join (D.tiedCell_lowerSteps j h) (D.tiedCell_lowerPoint_left j h)
    (D.tiedCell_lowerPoint_right j h)

theorem tiedCell_upperPoint_ofFn :
    List.ofFn (D.tiedCell j h).upperPoint =
      (List.ofFn (D.cell j.castSucc).upperPoint).dropLast ++
        List.ofFn (D.cell j.succ).upperPoint :=
  ofFn_join (D.tiedCell_upperSteps j h) (D.tiedCell_upperPoint_left j h)
    (D.tiedCell_upperPoint_right j h)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set TerminalRefinement

namespace AuxiliaryCell

variable {a b a' b' : Option Separator} (C : AuxiliaryCell a b)

def reindex (ha : a' = a) (hb : b' = b) : AuxiliaryCell a' b' :=
  { C with
    entryAt := by rw [ha]; exact C.entryAt
    exitAt := by rw [hb]; exact C.exitAt
    lt := by rw [ha, hb]; exact C.lt }

theorem apply_reindex {α : Sort*} (f : ∀ {u v}, AuxiliaryCell u v → α)
    (ha : a' = a) (hb : b' = b) : f (C.reindex ha hb) = f C := by
  subst a' b'
  rfl

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment (n + 1)) (j : Fin (n + 1))
  (h : D.exitAngle j + D.entryAngle j = π)

theorem skipCut_castSucc (i : Fin (n + 1)) :
    j.castSucc.succ.succAbove i.castSucc = (j.succ.succAbove i).castSucc := by
  rw [Fin.succ_castSucc j, Fin.castSucc_succAbove_castSucc]

theorem skipCut_succ (i : Fin (n + 1)) :
    j.castSucc.succ.succAbove i.succ = (j.castSucc.succAbove i).succ :=
  Fin.succ_succAbove_succ _ _

theorem skipCut_internal (k : Fin n) :
    j.castSucc.succ.succAbove k.castSucc.succ = (j.succAbove k).castSucc.succ := by
  rw [skipCut_succ, Fin.castSucc_succAbove_castSucc]

theorem skipCut_left :
    j.castSucc.succ.succAbove j.castSucc = j.castSucc.castSucc := by
  rw [skipCut_castSucc, Fin.succAbove_succ_self]

theorem skipCut_right :
    j.castSucc.succ.succAbove j.succ = j.succ.succ := by
  rw [skipCut_succ, Fin.succAbove_castSucc_self]

theorem sameCell_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    j.castSucc.succAbove i = j.succ.succAbove i := by
  rcases lt_or_gt_of_ne hi with hl | hr
  · rw [Fin.succAbove_castSucc_of_lt _ _ hl, Fin.succAbove_succ_of_le _ _ hl.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ hr.le, Fin.succAbove_succ_of_lt _ _ hr]

theorem skipCut_succ_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    j.castSucc.succ.succAbove i.succ = (j.succ.succAbove i).succ := by
  rw [skipCut_succ, sameCell_of_ne j hi]

def tiedDevelopment : AuxiliaryDevelopment n where
  d a := D.d (j.castSucc.succ.succAbove a)
  none_iff a := by
    rw [D.none_iff, Fin.succAbove_eq_zero_iff j.castSucc.succ_ne_zero,
      Fin.succ_castSucc j, Fin.succAbove_eq_last_iff j.succ.castSucc_ne_last]
  cell i :=
    if hi : i = j then
      (D.tiedCell j h).reindex (congrArg D.d (by rw [hi, skipCut_left]))
        (congrArg D.d (by rw [hi, skipCut_right]))
    else
      (D.cell (j.succ.succAbove i)).reindex (congrArg D.d (skipCut_castSucc j i))
        (congrArg D.d (skipCut_succ_of_ne j hi))

theorem tiedDevelopment_d (a : Fin (n + 2)) :
    (D.tiedDevelopment j h).d a = D.d (j.castSucc.succ.succAbove a) := rfl

theorem tiedDevelopment_cell :
    (D.tiedDevelopment j h).cell j = (D.tiedCell j h).reindex
      (congrArg D.d (skipCut_left j)) (congrArg D.d (skipCut_right j)) := by
  simp [tiedDevelopment]

theorem tiedDevelopment_cell_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).cell i = (D.cell (j.succ.succAbove i)).reindex
      (congrArg D.d (skipCut_castSucc j i)) (congrArg D.d (skipCut_succ_of_ne j hi)) := by
  simp only [tiedDevelopment, dif_neg hi]

theorem tiedDevelopment_apply {α : Sort*} (f : ∀ {a b}, AuxiliaryCell a b → α) :
    f ((D.tiedDevelopment j h).cell j) = f (D.tiedCell j h) := by
  rw [D.tiedDevelopment_cell]
  exact AuxiliaryCell.apply_reindex _ f _ _

theorem tiedDevelopment_apply_of_ne {α : Sort*} (f : ∀ {a b}, AuxiliaryCell a b → α)
    {i : Fin (n + 1)} (hi : i ≠ j) :
    f ((D.tiedDevelopment j h).cell i) = f (D.cell (j.succ.succAbove i)) := by
  rw [D.tiedDevelopment_cell_of_ne j h hi]
  exact AuxiliaryCell.apply_reindex _ f _ _

theorem tiedDevelopment_separator (k : Fin n) :
    (D.tiedDevelopment j h).separator k = D.separator (j.succAbove k) := by
  apply Option.some.inj
  rw [← d_internal, ← D.d_internal, D.tiedDevelopment_d, skipCut_internal]

theorem tiedDevelopment_exitAngle (k : Fin n) :
    (D.tiedDevelopment j h).exitAngle k = D.exitAngle (j.succAbove k) := by
  unfold exitAngle
  rw [← Fin.castSucc_succAbove_castSucc]
  rcases eq_or_ne k.castSucc j with rfl | hk
  · rw [Fin.succAbove_castSucc_self, D.tiedDevelopment_cell]
    exact D.oppositeAngle_tiedCell_exit _ h
  · rw [sameCell_of_ne j hk, D.tiedDevelopment_cell_of_ne j h hk]
    rfl

theorem tiedDevelopment_entryAngle (k : Fin n) :
    (D.tiedDevelopment j h).entryAngle k = D.entryAngle (j.succAbove k) := by
  unfold entryAngle
  rw [← Fin.succ_succAbove_succ]
  rcases eq_or_ne k.succ j with rfl | hk
  · rw [Fin.succAbove_succ_self, D.tiedDevelopment_cell]
    exact D.oppositeAngle_tiedCell_entry _ h
  · rw [D.tiedDevelopment_cell_of_ne j h hk]
    rfl

theorem tiedDevelopment_hinges_iff (P : Separator → ℝ → ℝ → Prop) :
    (∀ k, P ((D.tiedDevelopment j h).separator k) ((D.tiedDevelopment j h).exitAngle k)
      ((D.tiedDevelopment j h).entryAngle k)) ↔
    ∀ i, i ≠ j → P (D.separator i) (D.exitAngle i) (D.entryAngle i) := by
  simp only [D.tiedDevelopment_separator, D.tiedDevelopment_exitAngle, D.tiedDevelopment_entryAngle]
  refine ⟨fun hp i hi => ?_, fun hp k => hp _ (Fin.succAbove_ne j k)⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
  exact hp k

theorem tiedDevelopment_legal_iff :
    (∀ k, (D.tiedDevelopment j h).exitAngle k + (D.tiedDevelopment j h).entryAngle k ≤ π) ↔
      ∀ i, D.exitAngle i + D.entryAngle i ≤ π := by
  refine (D.tiedDevelopment_hinges_iff j h (fun _ x y => x + y ≤ π)).trans ?_
  refine ⟨fun hp i => ?_, fun hp i _ => hp i⟩
  rcases eq_or_ne i j with rfl | hi
  · exact h.le
  · exact hp i hi

theorem tiedDevelopment_lowerSteps :
    (D.tiedDevelopment j h).boundary.lowerSteps j =
      D.boundary.lowerSteps j.castSucc + D.boundary.lowerSteps j.succ :=
  (D.tiedDevelopment_apply j h AuxiliaryCell.lowerSteps).trans (D.tiedCell_lowerSteps j h)

theorem tiedDevelopment_upperSteps :
    (D.tiedDevelopment j h).boundary.upperSteps j =
      D.boundary.upperSteps j.castSucc + D.boundary.upperSteps j.succ :=
  (D.tiedDevelopment_apply j h AuxiliaryCell.upperSteps).trans (D.tiedCell_upperSteps j h)

theorem tiedDevelopment_lowerSteps_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).boundary.lowerSteps i = D.boundary.lowerSteps (j.succ.succAbove i) :=
  D.tiedDevelopment_apply_of_ne j h AuxiliaryCell.lowerSteps hi

theorem tiedDevelopment_upperSteps_of_ne {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).boundary.upperSteps i = D.boundary.upperSteps (j.succ.succAbove i) :=
  D.tiedDevelopment_apply_of_ne j h AuxiliaryCell.upperSteps hi

theorem tiedDevelopment_contractNth {α : Type*} (f : ∀ {a b}, AuxiliaryCell a b → α)
    (op : α → α → α)
    (hf : f (D.tiedCell j h) = op (f (D.cell j.castSucc)) (f (D.cell j.succ))) :
    (fun i => f ((D.tiedDevelopment j h).cell i)) =
      Fin.contractNth j.castSucc op (fun i => f (D.cell i)) := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    exact (D.tiedDevelopment_apply _ h f).trans hf
  · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun he => hi (Fin.ext he.symm)),
      sameCell_of_ne j hi]
    exact D.tiedDevelopment_apply_of_ne j h f hi

theorem tiedDevelopment_lowerSteps_eq_contractNth :
    (D.tiedDevelopment j h).boundary.lowerSteps =
      Fin.contractNth j.castSucc (· + ·) D.boundary.lowerSteps :=
  D.tiedDevelopment_contractNth j h AuxiliaryCell.lowerSteps (· + ·) (D.tiedCell_lowerSteps j h)

theorem tiedDevelopment_upperSteps_eq_contractNth :
    (D.tiedDevelopment j h).boundary.upperSteps =
      Fin.contractNth j.castSucc (· + ·) D.boundary.upperSteps :=
  D.tiedDevelopment_contractNth j h AuxiliaryCell.upperSteps (· + ·) (D.tiedCell_upperSteps j h)

theorem tiedDevelopment_lowerPoints :
    (fun i => List.ofFn ((D.tiedDevelopment j h).cell i).lowerPoint) =
      Fin.contractNth j.castSucc (fun p q : List ℂ => p.dropLast ++ q)
        (fun i => List.ofFn (D.cell i).lowerPoint) :=
  D.tiedDevelopment_contractNth j h (fun C => List.ofFn C.lowerPoint)
    (fun p q => p.dropLast ++ q) (D.tiedCell_lowerPoint_ofFn j h)

theorem tiedDevelopment_upperPoints :
    (fun i => List.ofFn ((D.tiedDevelopment j h).cell i).upperPoint) =
      Fin.contractNth j.castSucc (fun p q : List ℂ => p.dropLast ++ q)
        (fun i => List.ofFn (D.cell i).upperPoint) :=
  D.tiedDevelopment_contractNth j h (fun C => List.ofFn C.upperPoint)
    (fun p q => p.dropLast ++ q) (D.tiedCell_upperPoint_ofFn j h)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

namespace RunGluing

variable {k n : ℕ} {α : Type*}

def rows (r : Fin k → ℕ) (f : Fin ((∑ i, r i) + 1) → α) (i : Fin k) : List α :=
  List.ofFn fun x => f (index r i x)

theorem rows_injective (r : Fin k → ℕ) (hk : 0 < k) :
    Function.Injective (rows (α := α) r) := by
  intro f g he
  funext z
  obtain ⟨i, x, rfl⟩ := exists_index r hk z
  exact congrFun (List.ofFn_injective (congrFun he i)) x

variable {r : Fin (n + 2) → ℕ} {s : Fin (n + 1) → ℕ} (j : Fin (n + 1))
  (hs : s = Fin.contractNth j.castSucc (· + ·) r)
include hs

theorem total_of_contractNth : (∑ i, s i) = ∑ i, r i := by
  rw [← partialSum_last, ← partialSum_last, hs, Fin.partialSum_contractNth,
    Function.comp_apply, Fin.succ_castSucc j, Fin.succAbove_ne_last_last j.succ.castSucc_ne_last]

theorem cast_cut_of_contractNth (a : Fin (n + 2)) :
    (cut s a).cast (congrArg Nat.succ (total_of_contractNth j hs)) =
      cut r (j.castSucc.succ.succAbove a) := by
  apply Fin.ext
  change Fin.partialSum s a = Fin.partialSum r _
  rw [hs]
  exact congrFun (Fin.partialSum_contractNth r j.castSucc) a

theorem rows_of_contractNth (f : Fin ((∑ i, r i) + 1) → α) :
    rows s (f ∘ Fin.cast (congrArg Nat.succ (total_of_contractNth j hs))) =
      Fin.contractNth j.castSucc (fun p q : List α => p.dropLast ++ q) (rows r f) := by
  funext i
  have hstart := congrArg Fin.val (cast_cut_of_contractNth j hs i.castSucc)
  rw [Fin.val_cast, AuxiliaryDevelopment.skipCut_castSucc] at hstart
  rcases eq_or_ne i j with rfl | hi
  · have he : s i = r i.castSucc + r i.succ := by
      rw [hs, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    rw [Fin.succAbove_succ_self] at hstart
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    apply ofFn_join he
    · intro x
      exact congrArg f (Fin.ext (congrArg (· + x.val) hstart))
    · intro y
      apply congrArg f
      simp only [Fin.ext_iff, Fin.val_cast, index, val_rightIndex, hstart,
        ← Fin.succ_castSucc i, val_cut_succ, add_assoc]
  · have hne : j.castSucc.val ≠ i.val := fun e => hi (Fin.ext e.symm)
    have he : s i = r (j.succ.succAbove i) := by
      rw [hs, Fin.contractNth_apply_of_ne _ _ _ _ hne, AuxiliaryDevelopment.sameCell_of_ne j hi]
    rw [Fin.contractNth_apply_of_ne _ _ _ _ hne, AuxiliaryDevelopment.sameCell_of_ne j hi,
      rows, rows, List.ofFn_congr (congrArg Nat.succ he)]
    exact congrArg List.ofFn (funext fun x => congrArg f (Fin.ext (congrArg (· + x.val) hstart)))

end RunGluing

namespace AuxiliaryDevelopment

open Real RunGluing

variable {n : ℕ}

instance instNeZeroBoundarySize (D : AuxiliaryDevelopment n) :
    NeZero (D.boundary.L + D.boundary.U) := D.boundary.instNeZeroSize

theorem rows_develop_lower (D : AuxiliaryDevelopment n) :
    rows D.boundary.lowerSteps (D.develop ∘ D.boundary.lower) =
      fun i => List.ofFn (D.cell i).lowerPoint :=
  funext fun i => congrArg List.ofFn (funext (D.develop_lower i))

theorem rows_develop_upper (D : AuxiliaryDevelopment n) :
    rows D.boundary.upperSteps (D.develop ∘ D.boundary.upper) =
      fun i => List.ofFn (D.cell i).upperPoint :=
  funext fun i => congrArg List.ofFn (funext (D.develop_upper i))

variable (D : AuxiliaryDevelopment (n + 1)) (j : Fin (n + 1))
  (h : D.exitAngle j + D.entryAngle j = π)

theorem tiedDevelopment_L :
    (D.tiedDevelopment j h).boundary.L = D.boundary.L :=
  total_of_contractNth j (D.tiedDevelopment_lowerSteps_eq_contractNth j h)

theorem tiedDevelopment_U :
    (D.tiedDevelopment j h).boundary.U = D.boundary.U :=
  total_of_contractNth j (D.tiedDevelopment_upperSteps_eq_contractNth j h)

theorem tiedDevelopment_size :
    (D.tiedDevelopment j h).boundary.L + (D.tiedDevelopment j h).boundary.U =
      D.boundary.L + D.boundary.U :=
  congrArg₂ (· + ·) (D.tiedDevelopment_L j h) (D.tiedDevelopment_U j h)

def tiedBoundary : (D.tiedDevelopment j h).boundary.Vertex ≃o D.boundary.Vertex :=
  Fin.castOrderIso (D.tiedDevelopment_size j h)

@[simp] theorem tiedBoundary_val (z : (D.tiedDevelopment j h).boundary.Vertex) :
    (D.tiedBoundary j h z).val = z.val := rfl

private theorem castOrderIso_add_one {a b : ℕ} [NeZero a] [NeZero b] (e : a = b) (x : Fin a) :
    Fin.castOrderIso e (x + 1) = Fin.castOrderIso e x + 1 := by
  subst b
  rfl

@[simp] theorem tiedBoundary_add_one (z : (D.tiedDevelopment j h).boundary.Vertex) :
    D.tiedBoundary j h (z + 1) = D.tiedBoundary j h z + 1 :=
  castOrderIso_add_one (D.tiedDevelopment_size j h) z

theorem tiedBoundary_lower (x : Fin ((D.tiedDevelopment j h).boundary.L + 1)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.lower x) =
      D.boundary.lower (x.cast (congrArg Nat.succ (D.tiedDevelopment_L j h))) :=
  Fin.ext rfl

theorem tiedBoundary_upper (y : Fin ((D.tiedDevelopment j h).boundary.U + 1)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.upper y) =
      D.boundary.upper (y.cast (congrArg Nat.succ (D.tiedDevelopment_U j h))) := by
  apply Fin.ext
  rw [D.tiedBoundary_val, BoundaryLists.val_upper, BoundaryLists.val_upper]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_cast, D.tiedDevelopment_size]

theorem tiedBoundary_lowerCut (a : Fin (n + 2)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.lowerCut a) =
      D.boundary.lowerCut (j.castSucc.succ.succAbove a) := by
  rw [BoundaryLists.lowerCut, BoundaryLists.lowerCut, D.tiedBoundary_lower,
    cast_cut_of_contractNth j (D.tiedDevelopment_lowerSteps_eq_contractNth j h)]

theorem tiedBoundary_upperCut (a : Fin (n + 2)) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.upperCut a) =
      D.boundary.upperCut (j.castSucc.succ.succAbove a) := by
  rw [BoundaryLists.upperCut, BoundaryLists.upperCut, D.tiedBoundary_upper,
    cast_cut_of_contractNth j (D.tiedDevelopment_upperSteps_eq_contractNth j h)]

@[simp] theorem tiedBoundary_joinLower (k : Fin n) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.joinLower k) =
      D.boundary.joinLower (j.succAbove k) := by
  rw [BoundaryLists.joinLower, BoundaryLists.joinLower, D.tiedBoundary_lowerCut, skipCut_internal]

@[simp] theorem tiedBoundary_joinUpper (k : Fin n) :
    D.tiedBoundary j h ((D.tiedDevelopment j h).boundary.joinUpper k) =
      D.boundary.joinUpper (j.succAbove k) := by
  rw [BoundaryLists.joinUpper, BoundaryLists.joinUpper, D.tiedBoundary_upperCut, skipCut_internal]

@[simp] theorem develop_tiedBoundary (z : (D.tiedDevelopment j h).boundary.Vertex) :
    D.develop (D.tiedBoundary j h z) = (D.tiedDevelopment j h).develop z := by
  rcases (D.tiedDevelopment j h).boundary.vertices z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [D.tiedBoundary_lower]
    have he := rows_of_contractNth j (D.tiedDevelopment_lowerSteps_eq_contractNth j h)
      (D.develop ∘ D.boundary.lower)
    rw [D.rows_develop_lower, ← D.tiedDevelopment_lowerPoints, ← rows_develop_lower] at he
    exact congrFun (rows_injective _ (Nat.succ_pos n) he) x
  · rw [D.tiedBoundary_upper]
    have he := rows_of_contractNth j (D.tiedDevelopment_upperSteps_eq_contractNth j h)
      (D.develop ∘ D.boundary.upper)
    rw [D.rows_develop_upper, ← D.tiedDevelopment_upperPoints, ← rows_develop_upper] at he
    exact congrFun (rows_injective _ (Nat.succ_pos n) he) y

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice.BoundaryLists

variable {m n M b : ℕ}

def cellCharge (M l u : ℕ) : ℕ := 4 * M + max M l + max M u

theorem six_mul_le_cellCharge (M l u : ℕ) : 6 * M ≤ cellCharge M l u := by
  unfold cellCharge
  omega

theorem cellCharge_bounds (M l u : ℕ) :
    4 * M + (l + u) ≤ cellCharge M l u ∧ cellCharge M l u ≤ 6 * M + (l + u) := by
  unfold cellCharge
  omega

theorem cellCharge_mono {l u l' u' : ℕ} (M : ℕ) (hl : l ≤ l') (hu : u ≤ u') :
    cellCharge M l u ≤ cellCharge M l' u' :=
  add_le_add (add_le_add le_rfl (max_le_max le_rfl hl)) (max_le_max le_rfl hu)

theorem cellCharge_merge (M l u l' u' : ℕ) :
    cellCharge M (l + l') (u + u') + 4 * M ≤ cellCharge M l u + cellCharge M l' u' := by
  unfold cellCharge
  omega

variable (B : BoundaryLists n)

def chargeAt (M : ℕ) (i : Fin (n + 1)) : ℕ := cellCharge M (B.lowerSteps i) (B.upperSteps i)

def charge (M : ℕ) : ℕ := ∑ i, B.chargeAt M i

private theorem sum_cellCharge_bounds {ι : Type*} (s : Finset ι) (M : ℕ) (l u : ι → ℕ) :
    4 * M * s.card + (∑ i ∈ s, (l i + u i)) ≤ ∑ i ∈ s, cellCharge M (l i) (u i) ∧
    (∑ i ∈ s, cellCharge M (l i) (u i)) ≤ 6 * M * s.card + ∑ i ∈ s, (l i + u i) := by
  constructor
  · simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card]
      using Finset.sum_le_sum (s := s) fun i _ => (cellCharge_bounds M (l i) (u i)).1
  · simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card]
      using Finset.sum_le_sum (s := s) fun i _ => (cellCharge_bounds M (l i) (u i)).2

theorem six_mul_card_le_sum_chargeAt (M : ℕ) (s : Finset (Fin (n + 1))) :
    6 * M * s.card ≤ ∑ i ∈ s, B.chargeAt M i := by
  simpa only [chargeAt, Finset.sum_const, smul_eq_mul, Nat.mul_comm s.card] using
    Finset.sum_le_sum (s := s) fun i _ => six_mul_le_cellCharge M (B.lowerSteps i) (B.upperSteps i)

theorem charge_bounds (M : ℕ) :
    4 * M * (n + 1) + B.L + B.U ≤ B.charge M ∧ B.charge M ≤ 6 * M * (n + 1) + B.L + B.U := by
  simpa only [charge, chargeAt, L, U, Finset.card_univ, Fintype.card_fin,
    Finset.sum_add_distrib, ← add_assoc] using
    sum_cellCharge_bounds .univ M B.lowerSteps B.upperSteps

theorem cells_le_steps : n + 1 ≤ B.L + B.U := by
  have h (i : Fin (n + 1)) : 1 ≤ B.lowerSteps i + B.upperSteps i := by
    have := B.advance i
    omega
  simpa [Finset.sum_add_distrib, L, U] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem steps_le_charge (M : ℕ) : B.L + B.U ≤ B.charge M := by
  have := (B.charge_bounds M).1
  omega

theorem charge_pos (M : ℕ) : 0 < B.charge M :=
  (Nat.succ_pos n).trans_le (B.cells_le_steps.trans (B.steps_le_charge M))

theorem charge_le_budget (M : ℕ) {N : ℕ} (hc : n + 1 ≤ N) (hs : B.L + B.U ≤ N) :
    B.charge M ≤ (6 * M + 1) * N := by
  rw [Nat.add_mul, one_mul]
  refine (B.charge_bounds M).2.trans ?_
  rw [add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) hs

theorem charge_eq_of_reserved (C : BoundaryLists n)
    (hl : ∀ i, B.lowerSteps i ≤ C.lowerSteps i ∧ C.lowerSteps i ≤ max M (B.lowerSteps i))
    (hu : ∀ i, B.upperSteps i ≤ C.upperSteps i ∧ C.upperSteps i ≤ max M (B.upperSteps i)) :
    C.charge M = B.charge M := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hl i
  have := hu i
  unfold chargeAt cellCharge
  omega

theorem charge_add_le_of_merge (A : BoundaryLists (n + 1)) (C : BoundaryLists n)
    (M : ℕ) (i : Fin (n + 1))
    (hl : C.lowerSteps i = A.lowerSteps i.castSucc + A.lowerSteps i.succ)
    (hu : C.upperSteps i = A.upperSteps i.castSucc + A.upperSteps i.succ)
    (hrest : ∀ j ≠ i, C.chargeAt M j ≤ A.chargeAt M (i.succ.succAbove j)) :
    C.charge M + 4 * M ≤ A.charge M := by
  have hpair : C.chargeAt M i + 4 * M ≤ A.chargeAt M i.castSucc + A.chargeAt M i.succ := by
    unfold chargeAt
    rw [hl, hu]
    exact cellCharge_merge _ _ _ _ _
  have hother := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    hrest _ (Fin.succAbove_ne i j)
  rw [charge, charge, Fin.sum_univ_succAbove (C.chargeAt M) i,
    Fin.sum_univ_succAbove (A.chargeAt M) i.succ,
    Fin.sum_univ_succAbove (fun j => A.chargeAt M (i.succ.succAbove j)) i,
    Fin.succAbove_succ_self]
  omega

theorem sum_chargeAt_add_le_charge (M : ℕ) (e : Fin (m + 1) ↪ Fin (n + 1)) :
    (∑ i, B.chargeAt M (e i)) + 6 * M * (n - m) ≤ B.charge M := by
  let s := Finset.univ.map e
  have hc : sᶜ.card = n - m := by simp [s, Finset.card_compl]
  have h := B.six_mul_card_le_sum_chargeAt M sᶜ
  rw [hc] at h
  exact (add_le_add (Finset.sum_map .univ e (B.chargeAt M)).symm.le h).trans_eq
    (Finset.sum_add_sum_compl s (B.chargeAt M))

theorem charge_add_le_of_contraction (C : BoundaryLists m) (M : ℕ)
    (e : Fin (m + 1) ↪ Fin (n + 1))
    (hl : ∀ i, C.lowerSteps i ≤ B.lowerSteps (e i))
    (hu : ∀ i, C.upperSteps i ≤ B.upperSteps (e i)) :
    C.charge M + 6 * M * (n - m) ≤ B.charge M :=
  (add_le_add (Finset.sum_le_sum fun i _ => cellCharge_mono M (hl i) (hu i)) le_rfl).trans
    (B.sum_chargeAt_add_le_charge M e)

private theorem repartition {ι : Type*} {s : Finset ι} (hs : s.card ≤ 2) (M : ℕ)
    (l u l' u' : ι → ℕ)
    (h : (∑ i ∈ s, (l' i + u' i)) ≤ (∑ i ∈ s, (l i + u i)) + 2) :
    (∑ i ∈ s, cellCharge M (l' i) (u' i)) ≤
      (∑ i ∈ s, cellCharge M (l i) (u i)) + 4 * M + 2 := by
  have h₁ := (sum_cellCharge_bounds s M l u).1
  have h₂ := (sum_cellCharge_bounds s M l' u').2
  have h₃ := Nat.mul_le_mul_left M hs
  rw [Nat.mul_assoc] at h₁ h₂
  omega

theorem charge_lt_of_proper_block (C : BoundaryLists m) (hM : 3 ≤ M) (hm : m < n)
    (e : Fin (m + 1) ↪ Fin (n + 1)) (ends : Finset (Fin (m + 1))) (he : ends.card ≤ 2)
    (hsteps : (∑ i ∈ ends, (C.lowerSteps i + C.upperSteps i)) ≤
      (∑ i ∈ ends, (B.lowerSteps (e i) + B.upperSteps (e i))) + 2)
    (hrest : ∀ i ∉ ends, C.chargeAt M i ≤ B.chargeAt M (e i)) :
    C.charge M < B.charge M := by
  have hend : (∑ i ∈ ends, C.chargeAt M i) ≤
      (∑ i ∈ ends, B.chargeAt M (e i)) + 4 * M + 2 :=
    repartition he M (B.lowerSteps ∘ e) (B.upperSteps ∘ e) C.lowerSteps C.upperSteps hsteps
  have hmid := Finset.sum_le_sum (s := endsᶜ) fun i hi => hrest i (Finset.mem_compl.mp hi)
  have hsave := B.sum_chargeAt_add_le_charge M e
  have hgap : 6 * M ≤ 6 * M * (n - m) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hm)
  rw [← Finset.sum_add_sum_compl ends] at hsave
  rw [charge, ← Finset.sum_add_sum_compl ends]
  omega

theorem finite_charge_le (n M b : ℕ) :
    {C : BoundaryLists n | C.charge M ≤ b}.Finite := by
  have hf : {r : Fin (n + 1) → ℕ | ∀ i, r i ∈ Set.Iic b}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Iic b
  refine (hf.prod hf).of_injOn (f := fun C => (C.lowerSteps, C.upperSteps)) ?_ ?_
  · intro C hC
    have h := (C.steps_le_charge M).trans hC
    have hl : C.L ≤ b := (Nat.le_add_right _ _).trans h
    have hu : C.U ≤ b := (Nat.le_add_left _ _).trans h
    exact ⟨fun i => (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hl,
      fun i => (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hu⟩
  · rintro ⟨l, u, _, _, _⟩ _ ⟨l', u', _, _, _⟩ _ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

theorem finite_types (M b : ℕ) :
    {p : Σ n, BoundaryLists n | p.2.charge M ≤ b}.Finite := by
  refine (Set.Finite.biUnion (t:=fun n => Sigma.mk n '' {C : BoundaryLists n | C.charge M ≤ b}) (Set.finite_Iio b) (fun n _ =>
    (finite_charge_le n M b).image (Sigma.mk n))).subset ?_
  rintro ⟨n,C⟩ hc
  exact Set.mem_biUnion (show n ∈ Set.Iio b from
    C.cells_le_steps.trans ((C.steps_le_charge M).trans hc)) ⟨C,hc,rfl⟩

theorem exists_fixed_type_subseq (F : ℕ → Σ n, BoundaryLists n)
    (hF : ∀ j, (F j).2.charge M ≤ b) :
    ∃ (n : ℕ) (C : BoundaryLists n) (φ : ℕ ↪o ℕ),
      C.charge M ≤ b ∧ ∀ j, F (φ j) = ⟨n, C⟩ := by
  classical
  let T := {p : Σ n, BoundaryLists n | p.2.charge M ≤ b}
  have : Finite T := (finite_types M b).to_subtype
  let f : ℕ → T := fun j => ⟨F j, hF j⟩
  obtain ⟨p, hi⟩ := Finite.exists_infinite_fiber f
  refine ⟨p.val.1, p.val.2, Nat.orderEmbeddingOfSet (f ⁻¹' {p}), p.property, fun j => ?_⟩
  exact congrArg Subtype.val (show f _ = p from (Nat.Subtype.ofNat (f ⁻¹' {p}) j).property)

end DelaunayDirect.SaturatedPrice.BoundaryLists

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real SimpleGraph

variable {n : ℕ} (D : AuxiliaryDevelopment (n + 1)) (j : Fin (n + 1))
  (h : D.exitAngle j + D.entryAngle j = π)

@[simp] theorem map_tiedBoundary_boundarySide (z : (D.tiedDevelopment j h).boundary.Vertex) :
    Sym2.map (D.tiedBoundary j h) ((D.tiedDevelopment j h).boundary.boundarySide z) =
      D.boundary.boundarySide (D.tiedBoundary j h z) := by
  rw [BoundaryLists.boundarySide, Sym2.map_mk, D.tiedBoundary_add_one]
  rfl

@[simp] theorem map_tiedBoundary_joiningSide (k : Fin n) :
    Sym2.map (D.tiedBoundary j h) ((D.tiedDevelopment j h).boundary.joiningSide k) =
      D.boundary.joiningSide (j.succAbove k) := by
  rw [BoundaryLists.joiningSide, Sym2.map_mk, D.tiedBoundary_joinLower, D.tiedBoundary_joinUpper]
  rfl

theorem image_edges_tiedBoundary :
    (D.tiedDevelopment j h).boundary.edges.image (Sym2.map (D.tiedBoundary j h)) =
      D.boundary.edges.erase (D.boundary.joiningSide j) := by
  ext a
  rw [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases ((D.tiedDevelopment j h).boundary.mem_edges_iff b).mp hb with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [D.map_tiedBoundary_boundarySide]
      exact ⟨D.boundary.boundarySide_ne_joiningSide _ _, D.boundary.boundarySide_mem_edges _⟩
    · rw [D.map_tiedBoundary_joiningSide]
      exact ⟨D.boundary.joiningSide_injective.ne (Fin.succAbove_ne j k),
        D.boundary.joiningSide_mem_edges _⟩
  · rintro ⟨hne, ha⟩
    rcases (D.boundary.mem_edges_iff a).mp ha with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨x, rfl⟩ := (D.tiedBoundary j h).surjective z
      exact ⟨_, (D.tiedDevelopment j h).boundary.boundarySide_mem_edges x,
        D.map_tiedBoundary_boundarySide j h x⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from
        fun he => hne (congrArg D.boundary.joiningSide he))
      exact ⟨_, (D.tiedDevelopment j h).boundary.joiningSide_mem_edges k,
        D.map_tiedBoundary_joiningSide j h k⟩

theorem tiedDevelopment_mem_edges_iff (a : Sym2 (D.tiedDevelopment j h).boundary.Vertex) :
    a ∈ (D.tiedDevelopment j h).boundary.edges ↔
      Sym2.map (D.tiedBoundary j h) a ∈ D.boundary.edges ∧
      Sym2.map (D.tiedBoundary j h) a ≠ D.boundary.joiningSide j := by
  rw [← (Sym2.map.injective (D.tiedBoundary j h).injective).mem_finset_image,
    D.image_edges_tiedBoundary, Finset.mem_erase, and_comm]

theorem tiedDevelopment_adj_iff (x y : (D.tiedDevelopment j h).boundary.Vertex) :
    (D.tiedDevelopment j h).boundary.H.Adj x y ↔
      D.boundary.H.Adj (D.tiedBoundary j h x) (D.tiedBoundary j h y) ∧
      s(D.tiedBoundary j h x, D.tiedBoundary j h y) ≠ D.boundary.joiningSide j := by
  rw [BoundaryLists.adj_iff, D.tiedDevelopment_mem_edges_iff, Sym2.map_mk, D.boundary.adj_iff]

theorem tiedDevelopment_sideAdmissible_iff (f : D.boundary.Vertex → ℝ) :
    (D.tiedDevelopment j h).boundary.SideAdmissible (D.tiedDevelopment j h).develop
      (f ∘ D.tiedBoundary j h) ↔
    ∀ ⦃x y⦄, D.boundary.H.Adj x y → s(x, y) ≠ D.boundary.joiningSide j →
      |f x - f y| ≤ dist (D.develop x) (D.develop y) := by
  constructor
  · intro hf x y hxy hne
    obtain ⟨u, rfl⟩ := (D.tiedBoundary j h).surjective x
    obtain ⟨v, rfl⟩ := (D.tiedBoundary j h).surjective y
    rw [D.develop_tiedBoundary, D.develop_tiedBoundary]
    exact hf ((D.tiedDevelopment_adj_iff j h u v).mpr ⟨hxy, hne⟩)
  · intro hf x y hxy
    obtain ⟨ha, hne⟩ := (D.tiedDevelopment_adj_iff j h x y).mp hxy
    simpa only [Function.comp_apply, D.develop_tiedBoundary] using hf ha hne

theorem sideAdmissible_tiedBoundary_iff (f : D.boundary.Vertex → ℝ) :
    D.boundary.SideAdmissible D.develop f ↔
      (D.tiedDevelopment j h).boundary.SideAdmissible (D.tiedDevelopment j h).develop
        (f ∘ D.tiedBoundary j h) ∧
      |f (D.boundary.joinLower j) - f (D.boundary.joinUpper j)| ≤
        dist (D.separator j).L (D.separator j).U := by
  rw [D.tiedDevelopment_sideAdmissible_iff, ← D.develop_joinLower, ← D.develop_joinUpper]
  refine ⟨fun hf => ⟨fun _ _ ha _ => hf ha, hf (D.boundary.adj_join j)⟩, ?_⟩
  rintro ⟨hf, hj⟩ x y ha
  rcases eq_or_ne s(x, y) (D.boundary.joiningSide j) with he | hne
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hj
    · rwa [abs_sub_comm, _root_.dist_comm]
  · exact hf ha hne

theorem sideAdmissible_tiedBoundary {f : D.boundary.Vertex → ℝ}
    (hf : D.boundary.SideAdmissible D.develop f) :
    (D.tiedDevelopment j h).boundary.SideAdmissible (D.tiedDevelopment j h).develop
      (f ∘ D.tiedBoundary j h) :=
  ((D.sideAdmissible_tiedBoundary_iff j h f).mp hf).1

theorem d_H_le_tiedDevelopment (x y : (D.tiedDevelopment j h).boundary.Vertex) :
    D.boundary.d_H D.develop (D.tiedBoundary j h x) (D.tiedBoundary j h y) ≤
      (D.tiedDevelopment j h).boundary.d_H (D.tiedDevelopment j h).develop x y := by
  rw [D.boundary.d_H_le_iff_labels]
  exact fun _ hf => (D.sideAdmissible_tiedBoundary j h hf).le_d_H x y

theorem tiedDevelopment_chargeAt_of_ne (M : ℕ) {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).boundary.chargeAt M i =
      D.boundary.chargeAt M (j.succ.succAbove i) := by
  rw [BoundaryLists.chargeAt, D.tiedDevelopment_lowerSteps_of_ne j h hi,
    D.tiedDevelopment_upperSteps_of_ne j h hi]
  rfl

theorem charge_tiedDevelopment_add_le (M : ℕ) :
    (D.tiedDevelopment j h).boundary.charge M + 4 * M ≤ D.boundary.charge M :=
  D.boundary.charge_add_le_of_merge (D.tiedDevelopment j h).boundary M j
    (D.tiedDevelopment_lowerSteps j h) (D.tiedDevelopment_upperSteps j h)
    fun _ hi => (D.tiedDevelopment_chargeAt_of_ne j h M hi).le

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real Set

inductive TieSuppression :
    {n : ℕ} → AuxiliaryDevelopment n → {m : ℕ} → AuxiliaryTest m → Type
  | refl {n : ℕ} (T : AuxiliaryTest n) : TieSuppression T.toAuxiliaryDevelopment T
  | merge {n : ℕ} {D : AuxiliaryDevelopment (n + 1)} {m : ℕ} {T : AuxiliaryTest m}
      (j : Fin (n + 1)) (h : D.exitAngle j + D.entryAngle j = π)
      (rest : TieSuppression (D.tiedDevelopment j h) T) : TieSuppression D T

variable {n m : ℕ} {D : AuxiliaryDevelopment n} {T : AuxiliaryTest m}

namespace TieSuppression

variable (s : TieSuppression D T)

def hinge : Fin m ↪o Fin n := by
  induction s with
  | refl => exact OrderEmbedding.id _
  | merge j _ _ ih => exact ih.comp (Fin.succAboveOrderEmb j)

include s

theorem le : m ≤ n := by
  simpa only [ncard_range_of_injective s.hinge.injective, Nat.card_fin] using
    ncard_le_card (range s.hinge)

theorem eq_iff_strictlyLegal : m = n ↔ D.StrictlyLegal := by
  induction s with
  | refl T => exact iff_of_true rfl T.strictlyLegal
  | merge j h q _ =>
    exact iff_of_false (Nat.lt_succ_of_le q.le).ne (fun hs => (hs j).ne h)

theorem lower_total : T.boundary.L = D.boundary.L := by
  induction s with
  | refl => rfl
  | @merge _ E _ _ j h _ ih => exact ih.trans (E.tiedDevelopment_L j h)

def vertex : T.boundary.Vertex ≃o D.boundary.Vertex := by
  induction s with
  | refl => exact OrderIso.refl _
  | @merge _ E _ _ j h _ ih => exact ih.trans (E.tiedBoundary j h)

@[simp] theorem vertex_source : s.vertex T.boundary.source = D.boundary.source :=
  Fin.ext (Fin.coe_orderIso_apply s.vertex _)

@[simp] theorem vertex_target : s.vertex T.boundary.target = D.boundary.target :=
  Fin.ext ((Fin.coe_orderIso_apply s.vertex _).trans s.lower_total)

theorem d_H_le (x y : T.boundary.Vertex) :
    D.boundary.d_H D.develop (s.vertex x) (s.vertex y) ≤ T.boundary.d_H T.develop x y := by
  induction s with
  | refl => exact le_rfl
  | @merge _ E _ _ j h q ih =>
    exact (E.d_H_le_tiedDevelopment j h (q.vertex x) (q.vertex y)).trans (ih x y)

theorem terminalDistance_le : D.boundary.terminalDistance D.develop ≤ T.distance := by
  simpa only [AuxiliaryTest.distance, BoundaryLists.terminalDistance, s.vertex_source,
    s.vertex_target] using s.d_H_le T.boundary.source T.boundary.target

theorem charge_add_le (M : ℕ) :
    T.boundary.charge M + 4 * M * (n - m) ≤ D.boundary.charge M := by
  induction s with
  | refl => simp
  | @merge _ E _ _ j h q ih =>
    rw [Nat.succ_sub q.le, Nat.mul_succ, ← add_assoc]
    exact (Nat.add_le_add_right ih _).trans (E.charge_tiedDevelopment_add_le j h M)

theorem charge_le (M : ℕ) : T.boundary.charge M ≤ D.boundary.charge M :=
  (Nat.le_add_right _ _).trans (s.charge_add_le M)

end TieSuppression

def suppressStrict (D : AuxiliaryDevelopment n) (h : D.StrictlyLegal) :
    TieSuppression D ⟨D, h⟩ := .refl ⟨D, h⟩

def suppressSingleton (D : AuxiliaryDevelopment 0) :
    TieSuppression D (.singleton D) := .refl (.singleton D)

theorem exists_tieSuppression (D : AuxiliaryDevelopment n)
    (h : ∀ i, D.exitAngle i + D.entryAngle i ≤ π) :
    ∃ m ≤ n, ∃ T : AuxiliaryTest m, Nonempty (TieSuppression D T) := by
  induction n with
  | zero => exact ⟨0, le_rfl, .singleton D, ⟨D.suppressSingleton⟩⟩
  | succ n ih =>
    by_cases hs : D.StrictlyLegal
    · exact ⟨_, le_rfl, ⟨D, hs⟩, ⟨D.suppressStrict hs⟩⟩
    obtain ⟨j, hj⟩ := not_forall.mp hs
    have he := le_antisymm (h j) (le_of_not_gt hj)
    obtain ⟨m, hm, T, ⟨q⟩⟩ := ih _ ((D.tiedDevelopment_legal_iff j he).mpr h)
    exact ⟨m, hm.trans (Nat.le_succ _), T, ⟨.merge j he q⟩⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set

variable {M b B n N : ℕ} {r U : ℝ}

def auxiliaryDistances (M b : ℕ) : Set ℝ :=
  insert 1 {d | ∃ (n : ℕ) (T : AuxiliaryTest n), T.boundary.charge M ≤ b ∧ T.distance = d}

def auxiliarySupremum (M b : ℕ) : ℝ := sSup (auxiliaryDistances M b)

@[simp] theorem one_mem_auxiliaryDistances (M b : ℕ) : 1 ∈ auxiliaryDistances M b :=
  .inl rfl

theorem auxiliaryDistances_nonempty (M b : ℕ) : (auxiliaryDistances M b).Nonempty :=
  ⟨1, one_mem_auxiliaryDistances M b⟩

theorem AuxiliaryTest.distance_mem_auxiliaryDistances (T : AuxiliaryTest n)
    (h : T.boundary.charge M ≤ b) : T.distance ∈ auxiliaryDistances M b :=
  .inr ⟨n, T, h, rfl⟩

@[simp] theorem auxiliaryDistances_zero (M : ℕ) : auxiliaryDistances M 0 = {1} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (one_mem_auxiliaryDistances M 0))
  rintro _ (rfl | ⟨_, T, h, _⟩)
  · exact rfl
  · exact absurd h (T.boundary.charge_pos M).not_ge

@[simp] theorem auxiliarySupremum_zero (M : ℕ) : auxiliarySupremum M 0 = 1 := by
  rw [auxiliarySupremum, auxiliaryDistances_zero, csSup_singleton]

theorem auxiliaryDistances_mono (M : ℕ) : Monotone (auxiliaryDistances M) := by
  rintro b B hb _ (rfl | ⟨_, T, h, rfl⟩)
  · exact one_mem_auxiliaryDistances M B
  · exact T.distance_mem_auxiliaryDistances (h.trans hb)

theorem mem_upperBounds_auxiliaryDistances_iff :
    U ∈ upperBounds (auxiliaryDistances M b) ↔
      1 ≤ U ∧ ∀ {n : ℕ} (T : AuxiliaryTest n), T.boundary.charge M ≤ b → T.distance ≤ U := by
  constructor
  · intro h
    exact ⟨h (one_mem_auxiliaryDistances M b), fun T hT =>
      h (T.distance_mem_auxiliaryDistances hT)⟩
  · rintro ⟨h₁, h⟩ _ (rfl | ⟨_, T, hT, rfl⟩)
    · exact h₁
    · exact h T hT

theorem isLUB_auxiliarySupremum (hb : BddAbove (auxiliaryDistances M b)) :
    IsLUB (auxiliaryDistances M b) (auxiliarySupremum M b) :=
  isLUB_csSup (auxiliaryDistances_nonempty M b) hb

theorem one_le_auxiliarySupremum (hb : BddAbove (auxiliaryDistances M b)) :
    1 ≤ auxiliarySupremum M b :=
  le_csSup hb (one_mem_auxiliaryDistances M b)

theorem AuxiliaryTest.distance_le_auxiliarySupremum (T : AuxiliaryTest n)
    (h : T.boundary.charge M ≤ b) (hb : BddAbove (auxiliaryDistances M b)) :
    T.distance ≤ auxiliarySupremum M b :=
  le_csSup hb (T.distance_mem_auxiliaryDistances h)

theorem auxiliarySupremum_mono (h : b ≤ B) (hB : BddAbove (auxiliaryDistances M B)) :
    auxiliarySupremum M b ≤ auxiliarySupremum M B :=
  csSup_le_csSup hB (auxiliaryDistances_nonempty M b) (auxiliaryDistances_mono M h)

theorem exists_test_of_lt_auxiliarySupremum (hr : 1 ≤ r) (hlt : r < auxiliarySupremum M b) :
    ∃ (n : ℕ) (T : AuxiliaryTest n), T.boundary.charge M ≤ b ∧ r < T.distance := by
  obtain ⟨d, hd, hrd⟩ := exists_lt_of_lt_csSup (auxiliaryDistances_nonempty M b) hlt
  rcases hd with rfl | ⟨n, T, hT, rfl⟩
  · exact absurd hrd hr.not_gt
  · exact ⟨n, T, hT, hrd⟩

theorem isLUB_testDistances_ge (hb : BddAbove (auxiliaryDistances M b))
    (hr : 1 ≤ r) (hlt : r < auxiliarySupremum M b) :
    IsLUB {d | ∃ (n : ℕ) (T : AuxiliaryTest n),
      T.boundary.charge M ≤ b ∧ r ≤ T.distance ∧ T.distance = d} (auxiliarySupremum M b) := by
  obtain ⟨n, T, hT, ht⟩ := exists_test_of_lt_auxiliarySupremum hr hlt
  refine (isLUB_auxiliarySupremum hb).of_isCofinalFor ?_ ?_
  · rintro _ ⟨_, A, hA, _, rfl⟩
    exact A.distance_mem_auxiliaryDistances hA
  · intro d hd
    rcases le_or_gt d r with h | h
    · exact ⟨_, ⟨n, T, hT, ht.le, rfl⟩, h.trans ht.le⟩
    rcases hd with rfl | ⟨m, A, hA, rfl⟩
    · exact absurd h hr.not_gt
    · exact ⟨_, ⟨m, A, hA, h.le, rfl⟩, le_rfl⟩

def AuxiliaryDevelopment.WeaklyLegal (D : AuxiliaryDevelopment n) : Prop :=
  ∀ i, D.exitAngle i + D.entryAngle i ≤ π

def weaklyLegalDistances (M b : ℕ) : Set ℝ :=
  insert 1 {d | ∃ (n : ℕ) (D : AuxiliaryDevelopment n), D.WeaklyLegal ∧
    D.boundary.charge M ≤ b ∧ D.boundary.terminalDistance D.develop = d}

theorem auxiliaryDistances_subset_weaklyLegalDistances (M b : ℕ) :
    auxiliaryDistances M b ⊆ weaklyLegalDistances M b := by
  rintro _ (rfl | ⟨n, T, hT, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨n, T.toAuxiliaryDevelopment, fun i => (T.strictlyLegal i).le, hT, rfl⟩

theorem isCofinalFor_auxiliaryDistances (M b : ℕ) :
    IsCofinalFor (weaklyLegalDistances M b) (auxiliaryDistances M b) := by
  rintro _ (rfl | ⟨_, D, h, hD, rfl⟩)
  · exact ⟨1, one_mem_auxiliaryDistances M b, le_rfl⟩
  · obtain ⟨_, _, T, ⟨s⟩⟩ := D.exists_tieSuppression h
    exact ⟨_, T.distance_mem_auxiliaryDistances ((s.charge_le M).trans hD), s.terminalDistance_le⟩

theorem upperBounds_weaklyLegalDistances (M b : ℕ) :
    upperBounds (weaklyLegalDistances M b) = upperBounds (auxiliaryDistances M b) :=
  Set.Subset.antisymm (upperBounds_mono_set (auxiliaryDistances_subset_weaklyLegalDistances M b))
    (upperBounds_mono_of_isCofinalFor (isCofinalFor_auxiliaryDistances M b))

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem terminalDistance_le_auxiliarySupremum (h : D.WeaklyLegal)
    (hD : D.boundary.charge M ≤ b) (hb : BddAbove (auxiliaryDistances M b)) :
    D.boundary.terminalDistance D.develop ≤ auxiliarySupremum M b := by
  have hu := (isLUB_auxiliarySupremum hb).1
  rw [← upperBounds_weaklyLegalDistances] at hu
  exact hu (.inr ⟨n, D, h, hD, rfl⟩)

theorem terminalDistance_le_auxiliarySupremum_of_size (h : D.WeaklyLegal)
    (hs : D.boundary.L + D.boundary.U ≤ N)
    (hb : BddAbove (auxiliaryDistances M ((6 * M + 1) * N))) :
    D.boundary.terminalDistance D.develop ≤ auxiliarySupremum M ((6 * M + 1) * N) :=
  D.terminalDistance_le_auxiliarySupremum h
    (D.boundary.charge_le_budget M (D.boundary.cells_le_steps.trans hs) hs) hb

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set EuclideanGeometry DevelopedTriangle SegmentNormalization

variable {S T : ℂ} {n : ℕ}

structure TrianglePath (S T : ℂ) (n : ℕ) where
  ne : S ≠ T
  face : Fin (n + 1) → Affine.Triangle ℝ ℂ
  start : Fin 3
  finish : Fin 3
  source : (face 0).points start = S
  target : (face (Fin.last n)).points finish = T
  exitOrder : Fin n → Equiv.Perm (Fin 3)
  entryOrder : Fin n → Equiv.Perm (Fin 3)
  shared : ∀ j k, k ≠ 2 →
    (face j.succ).points (entryOrder j k) = (face j.castSucc).points (exitOrder j k)
  u : Fin n → ℝ
  ordered : StrictMono u
  crossing : ∀ j, TransverseCrossing S T ((face j.castSucc).points (exitOrder j 0))
    ((face j.castSucc).points (exitOrder j 1)) (u j)

namespace TrianglePath

variable (P : TrianglePath S T n)

def hingeAngle (t : Affine.Triangle ℝ ℂ) (e : Equiv.Perm (Fin 3)) : ℝ :=
  ∠ (t.points (e 0)) (t.points (e 2)) (t.points (e 1))

def Legal : Prop := ∀ j, hingeAngle (P.face j.castSucc) (P.exitOrder j) +
  hingeAngle (P.face j.succ) (P.entryOrder j) ≤ π

theorem shared_pair (j : Fin n) :
    s((P.face j.succ).points (P.entryOrder j 0), (P.face j.succ).points (P.entryOrder j 1)) =
    s((P.face j.castSucc).points (P.exitOrder j 0),
      (P.face j.castSucc).points (P.exitOrder j 1)) := by
  rw [P.shared j 0 (by decide), P.shared j 1 (by decide)]

def cut : Fin (n + 2) → Option Separator :=
  Fin.cons (α := fun _ => Option Separator) none
    (Fin.snoc (α := fun _ => Option Separator) (fun j => some (P.crossing j).separator) none)

@[simp] theorem cut_zero : P.cut 0 = none := by rw [cut, Fin.cons_zero]

@[simp] theorem cut_last : P.cut (Fin.last _) = none := by
  rw [cut, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem cut_internal (j : Fin n) :
    P.cut j.castSucc.succ = some (P.crossing j).separator := by
  rw [cut, Fin.cons_succ, Fin.snoc_castSucc]

theorem cut_none_iff (a : Fin (n + 2)) :
    P.cut a = none ↔ a = 0 ∨ a = Fin.last _ := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast j => simp only [P.cut_internal, Fin.succ_ne_zero, Fin.succ_eq_last_succ,
        Fin.castSucc_ne_last, reduceCtorEq, or_self]

theorem cut_lt (i : Fin (n + 1)) :
    (P.cut i.castSucc).elim 0 Separator.u < (P.cut i.succ).elim 1 Separator.u := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, P.cut_zero, Option.elim_none]
    cases P.cut (0 : Fin (n + 1)).succ with
    | none => exact zero_lt_one
    | some d => exact d.interior.1
  | succ j =>
    rw [← Fin.succ_castSucc, P.cut_internal, Option.elim_some, TransverseCrossing.separator_u]
    rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨k, hk⟩ | hk
    · rw [hk, P.cut_internal, Option.elim_some, TransverseCrossing.separator_u]
      exact P.ordered (Fin.succ_le_castSucc_iff.mp hk.le)
    · rw [hk, Fin.succ_last, P.cut_last, Option.elim_none]
      exact (P.crossing j).interior.2

def entry (i : Fin (n + 1)) : Incidence (P.face i) S T S (P.cut i.castSucc) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, P.cut_zero]
    exact .terminal P.start P.source
  | succ j =>
    rw [← Fin.succ_castSucc, P.cut_internal]
    exact .crossed (P.crossing j) _ _ (P.shared_pair j)

def exit (i : Fin (n + 1)) : Incidence (P.face i) S T T (P.cut i.succ) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, P.cut_last]
    exact .terminal P.finish P.target
  | cast j =>
    rw [P.cut_internal]
    exact .crossed (P.crossing j) (P.exitOrder j 0) (P.exitOrder j 1) rfl

def development : AuxiliaryDevelopment n where
  d := P.cut
  none_iff := P.cut_none_iff
  cell i := DevelopedTriangle.cell (P.face i) P.ne (P.entry i) (P.exit i) (P.cut_lt i)

theorem cell_vertex (i : Fin (n + 1)) (r : Fin 3) :
    (P.development.cell i).vertex r = toUnit S T ((P.face i).points (perm (P.face i) r)) :=
  DevelopedTriangle.cell_vertex _ P.ne (P.entry i) (P.exit i) (P.cut_lt i) r

theorem exitAngle (j : Fin n) :
    P.development.exitAngle j = hingeAngle (P.face j.castSucc) (P.exitOrder j) :=
  (P.exit j.castSucc).oppositeAngle_of_crossing (P.crossing j) (P.cut_internal j)
    (i := P.exitOrder j 0) (j := P.exitOrder j 1) (k := P.exitOrder j 2) rfl
    ((P.exitOrder j).injective.ne (by decide)) ((P.exitOrder j).injective.ne (by decide))

theorem entryAngle (j : Fin n) :
    P.development.entryAngle j = hingeAngle (P.face j.succ) (P.entryOrder j) :=
  (P.entry j.succ).oppositeAngle_of_crossing (P.crossing j) (P.cut_internal j)
    (P.shared_pair j) (k := P.entryOrder j 2)
    ((P.entryOrder j).injective.ne (by decide)) ((P.entryOrder j).injective.ne (by decide))

theorem weaklyLegal_iff : P.development.WeaklyLegal ↔ P.Legal := by
  simp only [AuxiliaryDevelopment.WeaklyLegal, P.exitAngle, P.entryAngle, Legal]

theorem Legal.weaklyLegal {P : TrianglePath S T n} (h : P.Legal) :
    P.development.WeaklyLegal :=
  P.weaklyLegal_iff.mpr h

def vertex (i : Fin (n + 1)) (k : Fin 3) : P.development.boundary.Vertex :=
  P.development.vertexMap i ((perm (P.face i)).symm k)

theorem vertex_injective (i : Fin (n + 1)) : Function.Injective (P.vertex i) :=
  (P.development.vertexMap_injective i).comp (perm (P.face i)).symm.injective

@[simp] theorem vertex_perm (i : Fin (n + 1)) (r : Fin 3) :
    P.vertex i (perm (P.face i) r) = P.development.vertexMap i r := by
  rw [vertex, Equiv.symm_apply_apply]

theorem exists_vertex (x : P.development.boundary.Vertex) : ∃ i k, P.vertex i k = x := by
  obtain ⟨i, r, hr⟩ := P.development.exists_vertexMap x
  exact ⟨i, perm (P.face i) r, (P.vertex_perm i r).trans hr⟩

@[simp] theorem develop_vertex (i : Fin (n + 1)) (k : Fin 3) :
    P.development.develop (P.vertex i k) = toUnit S T ((P.face i).points k) := by
  refine (P.development.develop_vertexMap i _).trans
    ((P.cell_vertex i ((perm (P.face i)).symm k)).trans ?_)
  rw [Equiv.apply_symm_apply]

@[simp] theorem vertex_start : P.vertex 0 P.start = P.development.boundary.source := by
  rw [← (P.entry 0).original_terminal P.development.d_zero P.source, P.vertex_perm]
  exact P.development.vertexMap_source

@[simp] theorem vertex_finish :
    P.vertex (Fin.last n) P.finish = P.development.boundary.target := by
  rw [← (P.exit (Fin.last n)).original_terminal P.development.d_last P.target, P.vertex_perm]
  exact P.development.vertexMap_target

theorem vertex_exit_pair (j : Fin n) :
    s(P.vertex j.castSucc (P.exitOrder j 0), P.vertex j.castSucc (P.exitOrder j 1)) =
      P.development.boundary.joiningSide j := by
  rw [← Sym2.map_mk (P.vertex j.castSucc),
    ← (P.exit j.castSucc).original_pair (P.crossing j) (P.cut_internal j)
      (i := P.exitOrder j 0) (j := P.exitOrder j 1) rfl,
    Sym2.map_mk, P.vertex_perm, P.vertex_perm]
  exact P.development.sideMap_exit j

theorem vertex_entry_pair (j : Fin n) :
    s(P.vertex j.succ (P.entryOrder j 0), P.vertex j.succ (P.entryOrder j 1)) =
      P.development.boundary.joiningSide j := by
  rw [← Sym2.map_mk (P.vertex j.succ),
    ← (P.entry j.succ).original_pair (P.crossing j) (P.cut_internal j) (P.shared_pair j),
    Sym2.map_mk, P.vertex_perm, P.vertex_perm]
  exact P.development.sideMap_entry j

theorem vertex_shared (j : Fin n) (k : Fin 3) (hk : k ≠ 2) :
    P.vertex j.succ (P.entryOrder j k) = P.vertex j.castSucc (P.exitOrder j k) := by
  have h := (P.vertex_entry_pair j).trans (P.vertex_exit_pair j).symm
  rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨hs, _⟩
  · have hcase : k = 0 ∨ k = 1 := by omega
    rcases hcase with rfl | rfl
    · exact h₀
    · exact h₁
  · have he := congrArg P.development.develop hs
    rw [P.develop_vertex, P.develop_vertex, P.shared j 0 (by decide)] at he
    have hne := (P.exitOrder j).injective.ne (by decide : (0 : Fin 3) ≠ 1)
    exact (hne ((P.face j.castSucc).independent.injective (toUnit_injective P.ne he))).elim

end TrianglePath

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem sum_separatorCount :
    ∑ i : Fin (n + 1), AuxiliaryCell.separatorCount (D.d i.castSucc) (D.d i.succ) = 2 * n := by
  simp only [AuxiliaryCell.separatorCount, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (D.d i.succ).isSome.toNat)]
  simp only [Fin.castSucc_zero, Fin.succ_last, ← Fin.succ_castSucc, D.d_zero, D.d_last,
    D.d_internal]
  simp [two_mul]

theorem sum_cell_sizes :
    ∑ i, ((D.cell i).n + 1) = D.boundary.L + D.boundary.U + 2 * n := by
  simp only [← AuxiliaryCell.steps_total, Finset.sum_add_distrib, D.sum_separatorCount]

theorem size_of_triangles (ht : ∀ i, (D.cell i).n = 2) :
    D.boundary.L + D.boundary.U = n + 3 := by
  have h := D.sum_cell_sizes
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

end AuxiliaryDevelopment

theorem TrianglePath.boundary_size (P : TrianglePath S T n) :
    P.development.boundary.L + P.development.boundary.U = n + 3 :=
  P.development.size_of_triangles fun _ => rfl

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.TrianglePath

open Set DevelopedTriangle

variable {S T : ℂ} {n : ℕ} (P : TrianglePath S T n)

theorem entry_mem_previous_iff (j : Fin n) (k : Fin 3) :
    P.vertex j.succ (P.entryOrder j k) ∈ ⋃ i < j.succ, range (P.vertex i) ↔ k ≠ 2 := by
  constructor
  · intro h
    obtain ⟨i, hi, l, hl⟩ := mem_iUnion₂.mp h
    have hmem := P.development.mem_joiningSide_of_mem_ranges hi
      (z := P.vertex j.succ (P.entryOrder j k))
      ⟨(perm (P.face i)).symm l, hl⟩ ⟨_, rfl⟩
    rw [← P.vertex_entry_pair, Sym2.mem_iff, (P.vertex_injective _).eq_iff,
      (P.vertex_injective _).eq_iff, (P.entryOrder j).injective.eq_iff,
      (P.entryOrder j).injective.eq_iff] at hmem
    omega
  · intro hk
    rw [P.vertex_shared j k hk]
    exact mem_iUnion₂_of_mem j.castSucc_lt_succ (mem_range_self _)

variable {α β : Type*}

def Compatible (v : Fin (n + 1) → Fin 3 → α) : Prop :=
  ∀ j k, k ≠ 2 → v j.succ (P.entryOrder j k) = v j.castSucc (P.exitOrder j k)

variable {P} {v : Fin (n + 1) → Fin 3 → α}

private theorem Compatible.eq_of_vertex_eq_of_le (hv : P.Compatible v)
    {i j : Fin (n + 1)} {k l : Fin 3} (hij : i ≤ j) (he : P.vertex i k = P.vertex j l) :
    v i k = v j l := by
  induction j using Fin.induction generalizing l with
  | zero =>
    obtain rfl := le_antisymm hij (Fin.zero_le i)
    exact congrArg (v 0) (P.vertex_injective 0 he)
  | succ j ih =>
    rcases hij.lt_or_eq with hlt | rfl
    · obtain ⟨r, rfl⟩ := (P.entryOrder j).surjective l
      have hr := (P.entry_mem_previous_iff j r).mp (mem_iUnion₂_of_mem hlt ⟨k, he⟩)
      rw [P.vertex_shared j r hr] at he
      exact (ih (Fin.le_castSucc_iff.mpr hlt) he).trans (hv j r hr).symm
    · exact congrArg (v _) (P.vertex_injective _ he)

theorem Compatible.eq_of_vertex_eq (hv : P.Compatible v)
    {i j : Fin (n + 1)} {k l : Fin 3} (he : P.vertex i k = P.vertex j l) :
    v i k = v j l := by
  rcases le_total i j with hij | hji
  · exact hv.eq_of_vertex_eq_of_le hij he
  · exact (hv.eq_of_vertex_eq_of_le hji he.symm).symm

theorem compatible_iff_existsUnique (P : TrianglePath S T n) (v : Fin (n + 1) → Fin 3 → α) :
    P.Compatible v ↔ ∃! f : P.development.boundary.Vertex → α, ∀ i k, f (P.vertex i k) = v i k := by
  constructor
  · intro hv
    choose i k hi using P.exists_vertex
    refine ⟨fun x => v (i x) (k x), fun _ _ => hv.eq_of_vertex_eq (hi _), ?_⟩
    intro f hf
    funext x
    exact (congrArg f (hi x).symm).trans (hf _ _)
  · rintro ⟨f, hf, _⟩ j k hk
    rw [← hf, ← hf, P.vertex_shared j k hk]

def Compatible.glue (hv : P.Compatible v) : P.development.boundary.Vertex → α :=
  ((P.compatible_iff_existsUnique v).mp hv).exists.choose

@[simp] theorem Compatible.glue_vertex (hv : P.Compatible v) (i : Fin (n + 1)) (k : Fin 3) :
    hv.glue (P.vertex i k) = v i k :=
  ((P.compatible_iff_existsUnique v).mp hv).exists.choose_spec i k

@[simp] theorem Compatible.glue_source (hv : P.Compatible v) :
    hv.glue P.development.boundary.source = v 0 P.start := by
  rw [← P.vertex_start, hv.glue_vertex]

@[simp] theorem Compatible.glue_target (hv : P.Compatible v) :
    hv.glue P.development.boundary.target = v (Fin.last n) P.finish := by
  rw [← P.vertex_finish, hv.glue_vertex]

variable (P)

def EdgeBounds (h : Fin (n + 1) → Fin 3 → ℝ) : Prop :=
  ∀ i k l, k ≠ l → |h i l - h i k| ≤ dist ((P.face i).points k) ((P.face i).points l)

variable {P} {h : Fin (n + 1) → Fin 3 → ℝ}

theorem labels_on_cell {g : P.development.boundary.Vertex → ℝ}
    (hg : ∀ i k, g (P.vertex i k) = h i k / dist S T) (i : Fin (n + 1)) :
    g ∘ P.development.vertexMap i = labels (P.face i) S T (h i) := by
  funext r
  exact (congrArg g (P.vertex_perm i r).symm).trans (hg i _)

theorem sideAdmissible_iff_of_vertex {g : P.development.boundary.Vertex → ℝ}
    (hg : ∀ i k, g (P.vertex i k) = h i k / dist S T) :
    P.development.boundary.SideAdmissible P.development.develop g ↔ P.EdgeBounds h := by
  rw [P.development.sideAdmissible_iff]
  refine forall_congr' fun i => ?_
  rw [labels_on_cell hg i]
  exact normalized_sideBounds_iff (P.face i) P.ne (h i)

end DelaunayDirect.SaturatedPrice.TrianglePath

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

variable {V : Type*} {p q : V} {S T : ℂ} {n N : ℕ}

structure DevelopedGraph (V : Type*) where
  graph : SimpleGraph V
  point : V → ℂ
  connected : graph.Connected

namespace DevelopedGraph

variable (G : DevelopedGraph V) {x y : V}

def edgeLength : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => dist (G.point x) (G.point y), fun _ _ => _root_.dist_comm _ _⟩

@[simp] theorem edgeLength_mk (x y : V) :
    G.edgeLength s(x, y) = dist (G.point x) (G.point y) := rfl

def walkLength (w : G.graph.Walk x y) : ℝ := (w.edges.map G.edgeLength).sum

def d_G (x y : V) : ℝ := sInf (Set.range fun w : G.graph.Walk x y => G.walkLength w)

def Admissible (h : V → ℝ) : Prop :=
  ∀ ⦃x y⦄, G.graph.Adj x y → |h x - h y| ≤ dist (G.point x) (G.point y)

theorem Admissible.le_walkLength {G : DevelopedGraph V} {h : V → ℝ}
    (hh : G.Admissible h) (w : G.graph.Walk x y) : |h x - h y| ≤ G.walkLength w := by
  induction w with
  | nil => simp [walkLength]
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem dist_le_walkLength (w : G.graph.Walk x y) :
    dist (G.point x) (G.point y) ≤ G.walkLength w := by
  have hh : G.Admissible (fun z => dist (G.point z) (G.point y)) :=
    fun _ _ _ => abs_dist_sub_le _ _ _
  simpa only [_root_.dist_self, sub_zero, abs_of_nonneg dist_nonneg] using hh.le_walkLength w

theorem d_G_le_walkLength (w : G.graph.Walk x y) : G.d_G x y ≤ G.walkLength w := by
  refine csInf_le ⟨dist (G.point x) (G.point y), ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact G.dist_le_walkLength v

theorem le_d_G_iff {a : ℝ} : a ≤ G.d_G x y ↔ ∀ w : G.graph.Walk x y, a ≤ G.walkLength w := by
  obtain ⟨w⟩ := G.connected x y
  refine ⟨fun h v => h.trans (G.d_G_le_walkLength v), fun h => le_csInf ⟨_, w, rfl⟩ ?_⟩
  rintro _ ⟨v, rfl⟩
  exact h v

theorem dist_le_d_G (x y : V) : dist (G.point x) (G.point y) ≤ G.d_G x y :=
  G.le_d_G_iff.mpr G.dist_le_walkLength

theorem d_G_nonneg (x y : V) : 0 ≤ G.d_G x y :=
  dist_nonneg.trans (G.dist_le_d_G x y)

@[simp] theorem d_G_self (x : V) : G.d_G x x = 0 :=
  le_antisymm (G.d_G_le_walkLength (.nil : G.graph.Walk x x)) (G.d_G_nonneg x x)

theorem d_G_eq_dist_of_adj (e : G.graph.Adj x y) :
    G.d_G x y = dist (G.point x) (G.point y) := by
  refine le_antisymm ?_ (G.dist_le_d_G x y)
  simpa [walkLength] using G.d_G_le_walkLength e.toWalk

theorem d_G_sub_le_of_adj (p : V) (e : G.graph.Adj x y) :
    G.d_G p y - G.d_G p x ≤ dist (G.point x) (G.point y) := by
  rw [sub_le_comm, G.le_d_G_iff]
  intro w
  rw [sub_le_iff_le_add]
  simpa [walkLength, Walk.edges_append] using G.d_G_le_walkLength (w.append e.toWalk)

theorem admissible_d_G (p : V) : G.Admissible (G.d_G p) := by
  intro x y e
  refine abs_sub_le_iff.mpr ⟨?_, G.d_G_sub_le_of_adj p e⟩
  rw [_root_.dist_comm]
  exact G.d_G_sub_le_of_adj p e.symm

def score (p q : V) : ℝ := G.d_G p q / dist (G.point p) (G.point q)

theorem score_eq_one_of_adj (hne : G.point p ≠ G.point q) (e : G.graph.Adj p q) :
    G.score p q = 1 := by
  rw [score, G.d_G_eq_dist_of_adj e, div_self (dist_pos.mpr hne).ne']

end DevelopedGraph

namespace TrianglePath

structure InGraph (P : TrianglePath S T n) (G : DevelopedGraph V) (p q : V) where
  index : Fin (n + 1) → Fin 3 → V
  compatible : P.Compatible index
  point : ∀ i k, G.point (index i k) = (P.face i).points k
  edge : ∀ i k l, k ≠ l → G.graph.Adj (index i k) (index i l)
  start : index 0 P.start = p
  finish : index (Fin.last n) P.finish = q

namespace InGraph

variable {G : DevelopedGraph V}

section
variable {P : TrianglePath S T n} (I : P.InGraph G p q)
include I

theorem source : G.point p = S := by rw [← I.start, I.point, P.source]

theorem target : G.point q = T := by rw [← I.finish, I.point, P.target]

theorem edgeBounds {h : V → ℝ} (hh : G.Admissible h) :
    P.EdgeBounds (fun i k => h (I.index i k)) := by
  intro i k l hkl
  rw [abs_sub_comm, ← I.point, ← I.point]
  exact hh (I.edge i k l hkl)

theorem sideAdmissible {h : V → ℝ} (hh : G.Admissible h) :
    P.development.boundary.SideAdmissible P.development.develop
      (fun x => h (I.compatible.glue x) / dist S T) := by
  refine (sideAdmissible_iff_of_vertex ?_).mpr (I.edgeBounds hh)
  intro i k
  rw [I.compatible.glue_vertex]

theorem d_G_div_le_d_H (x y : P.development.boundary.Vertex) :
    G.d_G (I.compatible.glue x) (I.compatible.glue y) / dist S T ≤
      P.development.boundary.d_H P.development.develop x y := by
  have hd := (I.sideAdmissible (G.admissible_d_G (I.compatible.glue x))).le_d_H x y
  simpa only [G.d_G_self, zero_div, zero_sub, abs_neg, abs_div,
    abs_of_nonneg (G.d_G_nonneg _ _), abs_of_nonneg dist_nonneg] using hd

theorem d_G_div_le_terminalDistance :
    G.d_G p q / dist S T ≤ P.development.boundary.terminalDistance P.development.develop := by
  simpa only [I.compatible.glue_source, I.compatible.glue_target, I.start, I.finish,
    BoundaryLists.terminalDistance] using
    I.d_G_div_le_d_H P.development.boundary.source P.development.boundary.target

theorem score_le_terminalDistance :
    G.score p q ≤ P.development.boundary.terminalDistance P.development.develop := by
  rw [DevelopedGraph.score, I.source, I.target]
  exact I.d_G_div_le_terminalDistance

end

end InGraph

end TrianglePath

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ) {a b x y z : B.Vertex}

variable {B p} in
theorem SideAdmissible.sub_eq_walkLength_of_isSubwalk {h : B.Vertex → ℝ}
    (hh : B.SideAdmissible p h) {w : B.H.Walk a b} {v : B.H.Walk x y}
    (hw : h b - h a = B.walkLength p w) (hv : v.IsSubwalk w) :
    h y - h x = B.walkLength p v := by
  obtain ⟨l, r, rfl⟩ := hv
  rw [walkLength_append, walkLength_append] at hw
  refine le_antisymm (abs_sub_le_iff.mp (hh.le_walkLength v)).2 ?_
  linarith only [hw, (abs_sub_le_iff.mp (hh.le_walkLength l)).2,
    (abs_sub_le_iff.mp (hh.le_walkLength r)).2]

variable {w : B.H.Walk B.source z}

theorem sourceLabel_sub_of_isSubwalk (hw : B.walkLength p w = B.sourceLabel p z)
    {v : B.H.Walk x y} (hv : v.IsSubwalk w) :
    B.sourceLabel p y - B.sourceLabel p x = B.walkLength p v :=
  (B.sourceLabel_admissible p).sub_eq_walkLength_of_isSubwalk
    (by rw [sourceLabel_source, sub_zero, hw]) hv

theorem sourceLabel_sub_of_mem_darts (hw : B.walkLength p w = B.sourceLabel p z)
    {d : B.H.Dart} (hd : d ∈ w.darts) :
    B.sourceLabel p d.snd - B.sourceLabel p d.fst = B.edgeLength p d.edge := by
  have h := B.sourceLabel_sub_of_isSubwalk p hw
    ((w.isSubwalk_toWalk_adj_iff_mem_darts).mpr hd)
  simpa only [Adj.toWalk, walkLength_cons, walkLength_nil, add_zero, Dart.edge,
    edgeLength_mk] using h

theorem shortest_iff_sourceLabel_darts (w : B.H.Walk B.source z) :
    B.walkLength p w = B.sourceLabel p z ↔
      ∀ d ∈ w.darts, B.sourceLabel p d.snd - B.sourceLabel p d.fst =
        B.edgeLength p d.edge := by
  refine ⟨fun hw _ hd => B.sourceLabel_sub_of_mem_darts p hw hd, ?_⟩
  suffices ∀ {x y} (v : B.H.Walk x y),
      (∀ d ∈ v.darts, B.sourceLabel p d.snd - B.sourceLabel p d.fst =
        B.edgeLength p d.edge) →
      B.walkLength p v = B.sourceLabel p y - B.sourceLabel p x by
    simpa only [sourceLabel_source, sub_zero] using this w
  intro x y v
  induction v with
  | nil => simp
  | @cons a b c e v ih =>
    intro h
    have he : B.sourceLabel p b - B.sourceLabel p a = dist (p a) (p b) :=
      h ⟨(a, b), e⟩ List.mem_cons_self
    rw [walkLength_cons, ← he, ih (fun d hd => h d (List.mem_cons_of_mem _ hd)),
      add_comm, sub_add_sub_cancel]

theorem sourceLabel_tight_of_mem_edges (hw : B.walkLength p w = B.sourceLabel p z)
    (he : s(x, y) ∈ w.edges) :
    |B.sourceLabel p x - B.sourceLabel p y| = dist (p x) (p y) := by
  rcases (Walk.isSubwalk_toWalk_iff_mem_edges (w.adj_of_mem_edges he)).mpr he with h | h
  · rw [abs_sub_comm, B.sourceLabel_sub_of_isSubwalk p hw h]
    simp [Adj.toWalk, abs_of_nonneg dist_nonneg]
  · rw [B.sourceLabel_sub_of_isSubwalk p hw h, _root_.dist_comm (p x)]
    simp [Adj.toWalk, abs_of_nonneg dist_nonneg]

def Forward (d : B.H.Dart) : Prop :=
  toLex (B.sourceLabel p d.fst, d.fst) < toLex (B.sourceLabel p d.snd, d.snd)

theorem forward_iff (d : B.H.Dart) :
    B.Forward p d ↔ B.sourceLabel p d.fst < B.sourceLabel p d.snd ∨
      B.sourceLabel p d.fst = B.sourceLabel p d.snd ∧ d.fst < d.snd :=
  Prod.Lex.toLex_lt_toLex

theorem forward_symm_iff (d : B.H.Dart) : B.Forward p d.symm ↔ ¬ B.Forward p d := by
  unfold Forward
  refine ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) ?_⟩
  exact fun he => d.snd_ne_fst (congrArg (fun t : ℝ ×ₗ B.Vertex => (ofLex t).2) he)

theorem existsUnique_forward (e : B.H.edgeSet) :
    ∃! d : B.H.Dart, d.edge = e.val ∧ B.Forward p d := by
  apply existsUnique_of_exists_of_unique
  · obtain ⟨⟨x, y⟩, hxy⟩ := e
    let d : B.H.Dart := ⟨(x, y), hxy⟩
    by_cases hd : B.Forward p d
    · exact ⟨d, rfl, hd⟩
    · exact ⟨d.symm, d.edge_symm, (B.forward_symm_iff p d).mpr hd⟩
  · rintro d f ⟨hd, h⟩ ⟨hf, h'⟩
    rcases (dart_edge_eq_iff d f).mp (hd.trans hf.symm) with he | rfl
    · exact he
    · exact ((B.forward_symm_iff p f).mp h h').elim

def orient (e : B.H.edgeSet) : B.H.Dart := (B.existsUnique_forward p e).choose

theorem orient_eq_iff (e : B.H.edgeSet) (d : B.H.Dart) :
    B.orient p e = d ↔ d.edge = e.val ∧ B.Forward p d :=
  (B.existsUnique_forward p e).choose_eq_iff

@[simp] theorem edge_orient (e : B.H.edgeSet) : (B.orient p e).edge = e.val :=
  ((B.orient_eq_iff p e _).mp rfl).1

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n) {x y : D.boundary.Vertex}
  {w : D.boundary.H.Walk D.boundary.source x} {d : D.boundary.H.Dart}

theorem sourceLabel_lt_of_mem_darts
    (hw : D.boundary.walkLength D.develop w = D.boundary.sourceLabel D.develop x)
    (hd : d ∈ w.darts) :
    D.boundary.sourceLabel D.develop d.fst < D.boundary.sourceLabel D.develop d.snd :=
  sub_pos.mp ((D.edgeLength_pos d.edge_mem).trans_eq
    (D.boundary.sourceLabel_sub_of_mem_darts D.develop hw hd).symm)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Matrix Module SimpleGraph

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

def flowIncidence : Matrix B.Vertex B.H.edgeSet ℝ :=
  Matrix.of fun x e =>
    (if x = (B.orient p e).fst then 1 else 0) - (if x = (B.orient p e).snd then 1 else 0)

@[simp] theorem flowIncidence_fst (e : B.H.edgeSet) :
    B.flowIncidence p (B.orient p e).fst e = 1 := by
  simp [flowIncidence]

@[simp] theorem flowIncidence_snd (e : B.H.edgeSet) :
    B.flowIncidence p (B.orient p e).snd e = -1 := by
  simp [flowIncidence]

theorem flowIncidence_col (e : B.H.edgeSet) :
    (B.flowIncidence p).col e =
      Pi.single (B.orient p e).fst 1 - Pi.single (B.orient p e).snd 1 := by
  funext x
  simp [Matrix.col, flowIncidence, Pi.single_apply]

abbrev netOutflow : (B.H.edgeSet → ℝ) →ₗ[ℝ] (B.Vertex → ℝ) :=
  (B.flowIncidence p).mulVecLin

theorem netOutflow_single (e : B.H.edgeSet) :
    B.netOutflow p (Pi.single e 1) =
      Pi.single (B.orient p e).fst 1 - Pi.single (B.orient p e).snd 1 := by
  rw [netOutflow, mulVecLin_apply, mulVec_single_one, flowIncidence_col]

theorem transpose_flowIncidence_mulVec (h : B.Vertex → ℝ) (e : B.H.edgeSet) :
    ((B.flowIncidence p)ᵀ *ᵥ h) e = h (B.orient p e).fst - h (B.orient p e).snd := by
  rw [mulVec_apply, row_transpose, flowIncidence_col, sub_dotProduct,
    single_one_dotProduct, single_one_dotProduct]

theorem transpose_flowIncidence_mulVec_eq_zero_iff (h : B.Vertex → ℝ) :
    (B.flowIncidence p)ᵀ *ᵥ h = 0 ↔ ∀ ⦃x y⦄, B.H.Adj x y → h x = h y := by
  simp only [funext_iff, transpose_flowIncidence_mulVec, Pi.zero_apply, sub_eq_zero]
  constructor
  · intro he x y hxy
    let e : B.H.edgeSet := ⟨s(x, y), hxy⟩
    have hval := he e
    rcases Sym2.eq_iff.mp (B.edge_orient p e) with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hx, hy] at hval
      exact hval
    · rw [hy, hx] at hval
      exact hval.symm
  · exact fun ha e => ha (B.orient p e).adj

theorem mem_ker_transpose_flowIncidence_iff (h : B.Vertex → ℝ) :
    h ∈ LinearMap.ker (B.flowIncidence p)ᵀ.mulVecLin ↔ ∀ x y, h x = h y := by
  rw [LinearMap.mem_ker, mulVecLin_apply, transpose_flowIncidence_mulVec_eq_zero_iff]
  constructor
  · intro ha x y
    obtain ⟨w⟩ := B.connected x y
    induction w with
    | nil => rfl
    | cons hxy _ ih => exact (ha hxy).trans ih
  · exact fun h _ _ _ => h _ _

theorem ker_transpose_flowIncidence :
    LinearMap.ker (B.flowIncidence p)ᵀ.mulVecLin = ℝ ∙ (1 : B.Vertex → ℝ) := by
  ext h
  rw [mem_ker_transpose_flowIncidence_iff, Submodule.mem_span_singleton]
  constructor
  · intro hc
    exact ⟨h B.source, funext fun x => by simp [hc B.source x]⟩
  · rintro ⟨c, rfl⟩ x y
    simp

theorem rank_flowIncidence_add_one : (B.flowIncidence p).rank + 1 = B.L + B.U := by
  have h := (B.flowIncidence p)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_transpose, ker_transpose_flowIncidence,
    finrank_span_singleton one_ne_zero, finrank_pi, Fintype.card_fin] at h
  exact h

theorem sum_netOutflow (f : B.H.edgeSet → ℝ) : ∑ x, B.netOutflow p f x = 0 := by
  have h : (B.flowIncidence p)ᵀ *ᵥ (1 : B.Vertex → ℝ) = 0 :=
    (B.transpose_flowIncidence_mulVec_eq_zero_iff p _).mpr fun _ _ _ => rfl
  rw [← one_dotProduct, netOutflow, mulVecLin_apply, ← dotProduct_transpose_mulVec,
    h, dotProduct_zero]

theorem mem_range_netOutflow_iff (b : B.Vertex → ℝ) :
    b ∈ LinearMap.range (B.netOutflow p) ↔ ∑ x, b x = 0 := by
  let σ := dotProductEquiv ℝ B.Vertex 1
  have hσ : σ ≠ 0 := (dotProductEquiv ℝ B.Vertex).map_ne_zero_iff.mpr one_ne_zero
  have hs (v : B.Vertex → ℝ) : σ v = ∑ x, v x := one_dotProduct v
  have hr : LinearMap.range (B.netOutflow p) = LinearMap.ker σ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨f, rfl⟩
      rw [LinearMap.mem_ker, hs, sum_netOutflow]
    · apply Nat.add_right_cancel (m := 1)
      rw [Dual.finrank_ker_add_one_of_ne_zero hσ, finrank_pi, Fintype.card_fin,
        netOutflow, ← Matrix.rank, rank_flowIncidence_add_one]
  rw [hr, LinearMap.mem_ker, hs]

def circulations : Submodule ℝ (B.H.edgeSet → ℝ) := LinearMap.ker (B.netOutflow p)

theorem finrank_circulations (hs : n = 0 → 3 ≤ B.L + B.U) :
    finrank ℝ (B.circulations p) = n + 1 := by
  have h := (B.netOutflow p).finrank_range_add_finrank_ker
  rw [← circulations, netOutflow, ← Matrix.rank, finrank_pi,
    SimpleGraph.card_edgeSet, edgeFinset_H, card_edges _ hs] at h
  rw [add_comm n 1, ← Nat.add_left_cancel_iff (n := (B.flowIncidence p).rank),
    h, ← add_assoc, rank_flowIncidence_add_one]

end BoundaryLists

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Module

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

def unitFlows : AffineSubspace ℝ (B.H.edgeSet → ℝ) :=
  AffineSubspace.comap (B.netOutflow p).toAffineMap
    (affineSpan ℝ {Pi.single B.source 1 - Pi.single B.target 1})

theorem mem_unitFlows_iff (f : B.H.edgeSet → ℝ) :
    f ∈ B.unitFlows p ↔ B.netOutflow p f = Pi.single B.source 1 - Pi.single B.target 1 := by
  rw [unitFlows, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton,
    LinearMap.coe_toAffineMap]

theorem unitFlows_nonempty : (B.unitFlows p : Set (B.H.edgeSet → ℝ)).Nonempty := by
  have hb : Pi.single B.source 1 - Pi.single B.target 1 ∈ LinearMap.range (B.netOutflow p) := by
    rw [mem_range_netOutflow_iff]
    simp [Pi.single_apply, Finset.sum_sub_distrib]
  obtain ⟨f, hf⟩ := hb
  exact ⟨f, (B.mem_unitFlows_iff p f).mpr hf⟩

theorem unitFlows_ne_bot : B.unitFlows p ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot _).mp (B.unitFlows_nonempty p)

theorem direction_unitFlows : (B.unitFlows p).direction = B.circulations p := by
  obtain ⟨f,hf⟩ := B.unitFlows_nonempty p
  change f ∈ B.unitFlows p at hf
  ext c
  rw [← AffineSubspace.vadd_mem_iff_mem_direction c hf, vadd_eq_add,
    B.mem_unitFlows_iff, map_add, (B.mem_unitFlows_iff p f).mp hf, add_eq_right,
    circulations, LinearMap.mem_ker]

variable {f : B.H.edgeSet → ℝ}

theorem add_mem_unitFlows_iff (hf : f ∈ B.unitFlows p) (c : B.H.edgeSet → ℝ) :
    f + c ∈ B.unitFlows p ↔ c ∈ B.circulations p := by
  rw [add_comm, ← direction_unitFlows]
  exact AffineSubspace.vadd_mem_iff_mem_direction c hf

theorem sub_mem_circulations_iff (hf : f ∈ B.unitFlows p) (g : B.H.edgeSet → ℝ) :
    g - f ∈ B.circulations p ↔ g ∈ B.unitFlows p := by
  rw [← direction_unitFlows]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hf g

theorem unitFlows_apply_surjective_iff (e : B.H.edgeSet) :
    (∀ a : ℝ, ∃ g ∈ B.unitFlows p, g e = a) ↔ ∃ c ∈ B.circulations p, c e ≠ 0 := by
  obtain ⟨f, hf⟩ := B.unitFlows_nonempty p
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := h (f e + 1)
    exact ⟨g - f, (B.sub_mem_circulations_iff p hf g).mpr hg, by simp [he]⟩
  · rintro ⟨c, hc, hne⟩ a
    refine ⟨f + ((a - f e) / c e) • c, (B.add_mem_unitFlows_iff p hf _).mpr
      ((B.circulations p).smul_mem _ hc), ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne, add_sub_cancel]

theorem finrank_direction_unitFlows (hs : n = 0 → 3 ≤ B.L + B.U) :
    finrank ℝ (B.unitFlows p).direction = n + 1 := by
  rw [direction_unitFlows, B.finrank_circulations p hs]

end BoundaryLists

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) {x y : B.Vertex}

def pathVector (P : B.H.Path x y) (e : B.H.edgeSet) : ℝ :=
  if e.val ∈ P.val.edges then 1 else 0

theorem pathVector_eq_one_iff (P : B.H.Path x y) (e : B.H.edgeSet) :
    B.pathVector P e = 1 ↔ e.val ∈ P.val.edges := by
  simp [pathVector]

theorem pathVector_eq_zero_iff (P : B.H.Path x y) (e : B.H.edgeSet) :
    B.pathVector P e = 0 ↔ e.val ∉ P.val.edges := by
  simp [pathVector]

theorem pathVector_zero_or_one (P : B.H.Path x y) (e : B.H.edgeSet) :
    B.pathVector P e = 0 ∨ B.pathVector P e = 1 := by
  rw [pathVector_eq_zero_iff, pathVector_eq_one_iff]
  exact em' _

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem sum_pathVector_smul (P : B.H.Path x y) (w : B.H.edgeSet → E) :
    (∑ e, B.pathVector P e • w e) =
      (P.val.darts.map fun d => w ⟨d.edge, d.edge_mem⟩).sum := by
  let l := P.val.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : B.H.edgeSet)
  have hl : l.map Subtype.val = P.val.edges := by
    simp only [l, List.map_map, Function.comp_def, Walk.edges_eq_map_darts]
  have hn : l.Nodup := List.Nodup.of_map Subtype.val (hl.symm ▸ P.isTrail.edges_nodup)
  have hf : (Finset.univ.filter fun e : B.H.edgeSet => e.val ∈ P.val.edges) = l.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, ← hl,
      List.mem_map_of_injective Subtype.val_injective]
  simp only [pathVector, ite_smul, one_smul, zero_smul, ← Finset.sum_filter, hf,
    List.sum_toFinset w hn]
  simp only [l, List.map_map, Function.comp_def]

theorem sum_pathVector_smul_edges (P : B.H.Path x y) (w : Sym2 B.Vertex → E) :
    (∑ e, B.pathVector P e • w e.val) = (P.val.edges.map w).sum := by
  rw [B.sum_pathVector_smul P (fun e => w e.val), Walk.edges_eq_map_darts, List.map_map]
  rfl

variable (p : B.Vertex → ℂ)

theorem sum_pathVector_mul_edgeLength (P : B.H.Path x y) :
    (∑ e, B.pathVector P e * B.edgeLength p e.val) = B.walkLength p P.val :=
  B.sum_pathVector_smul_edges P (B.edgeLength p)

theorem sum_flowIncidence_darts (w : B.H.Walk x y)
    (h : ∀ d ∈ w.darts, B.Forward p d) :
    (w.darts.map fun d => (B.flowIncidence p).col ⟨d.edge, d.edge_mem⟩).sum =
      Pi.single x 1 - Pi.single y 1 := by
  induction w with
  | nil => simp
  | @cons a b c e v ih =>
    let d : B.H.Dart := ⟨(a, b), e⟩
    have hd : B.orient p ⟨d.edge, d.edge_mem⟩ = d :=
      (B.orient_eq_iff p _ d).mpr ⟨rfl, h d List.mem_cons_self⟩
    rw [Walk.darts_cons, List.map_cons, List.sum_cons, flowIncidence_col, hd,
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    exact sub_add_sub_cancel _ _ _

theorem netOutflow_pathVector (P : B.H.Path x y)
    (h : ∀ d ∈ P.val.darts, B.Forward p d) :
    B.netOutflow p (B.pathVector P) = Pi.single x 1 - Pi.single y 1 := by
  calc
    _ = ∑ e, B.pathVector P e • (B.flowIncidence p).col e := by
      funext a
      simp only [netOutflow, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, mul_comm]
    _ = _ := (B.sum_pathVector_smul P (B.flowIncidence p).col).trans
      (B.sum_flowIncidence_darts p P.val h)

theorem pathVector_mem_unitFlows (P : B.H.Path B.source B.target)
    (h : ∀ d ∈ P.val.darts, B.Forward p d) :
    B.pathVector P ∈ B.unitFlows p :=
  (B.mem_unitFlows_iff p _).mpr (B.netOutflow_pathVector p P h)

def shortestPathVectors : Set (B.H.edgeSet → ℝ) :=
  B.pathVector '' {P : B.H.Path B.source B.target |
    B.walkLength p P.val = B.terminalDistance p}

theorem mem_shortestPathVectors_iff (f : B.H.edgeSet → ℝ) :
    f ∈ B.shortestPathVectors p ↔ ∃ P : B.H.Path B.source B.target,
      B.walkLength p P.val = B.terminalDistance p ∧ B.pathVector P = f :=
  Iff.rfl

theorem shortestPathVectors_finite : (B.shortestPathVectors p).Finite :=
  (Set.toFinite _).image _

theorem shortestPathVectors_nonempty : (B.shortestPathVectors p).Nonempty := by
  obtain ⟨P, hP⟩ := B.exists_shortest_path p B.source B.target
  exact ⟨_, P, hP, rfl⟩

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)
  {P : D.boundary.H.Path D.boundary.source D.boundary.target}

theorem pathVector_mem_unitFlows_of_shortest
    (hP : D.boundary.walkLength D.develop P.val = D.boundary.terminalDistance D.develop) :
    D.boundary.pathVector P ∈ D.boundary.unitFlows D.develop := by
  apply D.boundary.pathVector_mem_unitFlows D.develop P
  intro d hd
  exact (D.boundary.forward_iff D.develop d).mpr (.inl (D.sourceLabel_lt_of_mem_darts hP hd))

theorem shortestPathVectors_subset_unitFlows :
    D.boundary.shortestPathVectors D.develop ⊆ D.boundary.unitFlows D.develop := by
  rintro _ ⟨P, hP, rfl⟩
  exact D.pathVector_mem_unitFlows_of_shortest hP

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Module

variable {n m : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

theorem affineSpan_shortestPathVectors_ne_bot :
    affineSpan ℝ (B.shortestPathVectors p) ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot _).mp ((B.shortestPathVectors_nonempty p).affineSpan ℝ)

structure IsShortestPathBasis (P : Fin m → B.H.Path B.source B.target) : Prop where
  shortest (i : Fin m) : B.walkLength p (P i).val = B.terminalDistance p
  independent : AffineIndependent ℝ (fun i => B.pathVector (P i))
  span_eq : affineSpan ℝ (Set.range fun i => B.pathVector (P i)) =
    affineSpan ℝ (B.shortestPathVectors p)

theorem exists_shortestPathBasis :
    ∃ (m : ℕ) (P : Fin m → B.H.Path B.source B.target), B.IsShortestPathBasis p P := by
  obtain ⟨s, hs, hspan, hi⟩ :=
    exists_affineIndependent ℝ (B.H.edgeSet → ℝ) (B.shortestPathVectors p)
  have : Finite s := ((B.shortestPathVectors_finite p).subset hs).to_subtype
  let e := (Finite.equivFin s).symm
  choose P hP hv using fun i => (B.mem_shortestPathVectors_iff p _).mp (hs (e i).property)
  have he : (fun i => B.pathVector (P i)) = Subtype.val ∘ e := funext hv
  refine ⟨_, P, hP, ?_, ?_⟩
  · rw [he]
    exact (affineIndependent_equiv e).mpr hi
  · rw [he, e.surjective.range_comp, Subtype.range_coe, hspan]

namespace IsShortestPathBasis

variable {B : BoundaryLists n} {p : B.Vertex → ℂ}
  {P : Fin m → B.H.Path B.source B.target} (h : B.IsShortestPathBasis p P)

include h

theorem one_le : 1 ≤ m := by
  have hn := (B.shortestPathVectors_nonempty p).affineSpan ℝ
  rw [← h.span_eq, affineSpan_nonempty, Set.range_nonempty_iff_nonempty] at hn
  obtain ⟨i⟩ := hn
  exact (Nat.zero_le i.val).trans_lt i.isLt

theorem card_eq :
    m = finrank ℝ (affineSpan ℝ (B.shortestPathVectors p)).direction + 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, h.one_le⟩⟩
  rw [← h.span_eq, direction_affineSpan, h.independent.finrank_vectorSpan_add_one,
    Fintype.card_fin]

variable {E A : Type*} [AddCommGroup E] [Module ℝ E] [AddTorsor E A]

theorem eqOn_affineSpan (F G : (B.H.edgeSet → ℝ) →ᵃ[ℝ] A)
    (he : ∀ i, F (B.pathVector (P i)) = G (B.pathVector (P i))) :
    Set.EqOn F G (affineSpan ℝ (B.shortestPathVectors p)) := by
  rw [← h.span_eq]
  apply AffineMap.eqOn_affineSpan
  rintro _ ⟨i, rfl⟩
  exact he i

theorem eq_of_mem (F : (B.H.edgeSet → ℝ) →ᵃ[ℝ] A) {a : A}
    (he : ∀ i, F (B.pathVector (P i)) = a)
    {f : B.H.edgeSet → ℝ} (hf : f ∈ B.shortestPathVectors p) : F f = a :=
  h.eqOn_affineSpan F (AffineMap.const ℝ _ a) he (mem_affineSpan ℝ hf)

end IsShortestPathBasis

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem affineSpan_shortestPathVectors_le_unitFlows :
    affineSpan ℝ (D.boundary.shortestPathVectors D.develop) ≤ D.boundary.unitFlows D.develop :=
  affineSpan_le_of_subset_coe D.shortestPathVectors_subset_unitFlows

theorem exists_shortestPathBasis_of_lt
    (hlt : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) <
      D.boundary.unitFlows D.develop) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧
      ∃ P : Fin m → D.boundary.H.Path D.boundary.source D.boundary.target,
        D.boundary.IsShortestPathBasis D.develop P := by
  have hd := Submodule.finrank_strictMono (AffineSubspace.direction_lt_of_nonempty hlt
    ((AffineSubspace.nonempty_iff_ne_bot _).mpr
      (D.boundary.affineSpan_shortestPathVectors_ne_bot D.develop)))
  dsimp only at hd
  rw [D.boundary.finrank_direction_unitFlows D.develop (fun _ => D.three_le_size)] at hd
  obtain ⟨m, P, hP⟩ := D.boundary.exists_shortestPathBasis D.develop
  exact ⟨m, hP.one_le, hP.card_eq.trans_le hd, P, hP⟩

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Set Topology

namespace TwoPin

def denom (α β v z : ℂ) : ℂ := β - α + v * (z - α)

def move (α β v z : ℂ) : ℂ :=
  ((β - α) * z + β * v * (z - α)) / denom α β v z

variable {α β v z : ℂ}

@[simp] theorem denom_zero (α β z : ℂ) : denom α β 0 z = β - α := by
  simp [denom]

@[simp] theorem denom_left (α β v : ℂ) : denom α β v α = β - α := by
  simp [denom]

theorem denom_right (α β v : ℂ) : denom α β v β = (1 + v) * (β - α) := by
  rw [denom, add_mul, one_mul]

theorem move_zero (h : α ≠ β) (z : ℂ) : move α β 0 z = z := by
  rw [move, denom_zero, mul_zero, zero_mul, add_zero,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.symm)]

theorem move_sub (hz : denom α β v z ≠ 0) (c : ℂ) :
    move α β v z - c =
      ((β - α) * (z - c) + v * (β - c) * (z - α)) / denom α β v z := by
  rw [move, div_sub' hz]
  congr 1
  unfold denom
  ring

theorem move_sub_self (hz : denom α β v z ≠ 0) :
    move α β v z - z = v * (β - z) * (z - α) / denom α β v z := by
  rw [move_sub hz, sub_self, mul_zero, zero_add]

theorem move_sub_left (hz : denom α β v z ≠ 0) :
    move α β v z - α = (1 + v) * (β - α) * (z - α) / denom α β v z := by
  rw [move_sub hz, add_mul (1 : ℂ), one_mul, add_mul]

theorem move_sub_right (hz : denom α β v z ≠ 0) :
    move α β v z - β = (β - α) * (z - β) / denom α β v z := by
  rw [move_sub hz, sub_self, mul_zero, zero_mul, add_zero]

theorem move_eq_self_iff (hz : denom α β v z ≠ 0) :
    move α β v z = z ↔ v = 0 ∨ z = α ∨ z = β := by
  rw [← sub_eq_zero, move_sub_self hz, div_eq_zero_iff, or_iff_left hz,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := β)]
  exact or_assoc.trans (or_congr_right or_comm)

theorem move_eq_self_iff_of_ne (hz : denom α β v z ≠ 0) (ha : z ≠ α) (hb : z ≠ β) :
    move α β v z = z ↔ v = 0 := by
  simp only [move_eq_self_iff hz, ha, hb, or_false]

theorem move_left (h : α ≠ β) (v : ℂ) : move α β v α = α :=
  (move_eq_self_iff (by simpa using sub_ne_zero.mpr h.symm)).mpr (.inr (.inl rfl))

theorem one_add_ne_zero (hv : v ≠ -1) : 1 + v ≠ 0 :=
  mt add_eq_zero_iff_neg_eq.mp hv.symm

theorem move_right (h : α ≠ β) (hv : v ≠ -1) : move α β v β = β := by
  have hd : denom α β v β ≠ 0 := by
    rw [denom_right]
    exact mul_ne_zero (one_add_ne_zero hv) (sub_ne_zero.mpr h.symm)
  exact (move_eq_self_iff hd).mpr (.inr (.inr rfl))

def invParam (v : ℂ) : ℂ := -v / (1 + v)

@[simp] theorem invParam_zero : invParam 0 = 0 := by simp [invParam]

theorem one_add_invParam (hv : v ≠ -1) : 1 + invParam v = (1 + v)⁻¹ := by
  have := one_add_ne_zero hv
  unfold invParam
  field_simp
  ring

theorem invParam_ne_neg_one (hv : v ≠ -1) : invParam v ≠ -1 := by
  rw [Ne, eq_neg_iff_add_eq_zero, add_comm, one_add_invParam hv]
  exact inv_ne_zero (one_add_ne_zero hv)

theorem invParam_invParam (hv : v ≠ -1) : invParam (invParam v) = v := by
  rw [invParam, one_add_invParam hv, div_inv_eq_mul, invParam, neg_div, neg_neg,
    div_mul_cancel₀ _ (one_add_ne_zero hv)]

theorem denom_invParam_move (hv : v ≠ -1) (hz : denom α β v z ≠ 0) :
    denom α β (invParam v) (move α β v z) = (β - α) ^ 2 / denom α β v z := by
  have := one_add_ne_zero hv
  rw [denom, move_sub_left hz, invParam]
  field_simp
  unfold denom
  ring

theorem denom_invParam_move_ne_zero (h : α ≠ β) (hv : v ≠ -1) (hz : denom α β v z ≠ 0) :
    denom α β (invParam v) (move α β v z) ≠ 0 := by
  rw [denom_invParam_move hv hz]
  exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h.symm)) hz

theorem move_invParam_move (h : α ≠ β) (hv : v ≠ -1) (hz : denom α β v z ≠ 0) :
    move α β (invParam v) (move α β v z) = z := by
  rw [← sub_left_inj (a := β), move_sub_right (denom_invParam_move_ne_zero h hv hz),
    move_sub_right hz, denom_invParam_move hv hz]
  have := sub_ne_zero.mpr h.symm
  field_simp

theorem invOn_move (h : α ≠ β) (hv : v ≠ -1) :
    InvOn (move α β (invParam v)) (move α β v)
      {z | denom α β v z ≠ 0} {z | denom α β (invParam v) z ≠ 0} := by
  refine ⟨fun _ hz => move_invParam_move h hv hz, fun z hz => ?_⟩
  simpa only [invParam_invParam hv] using move_invParam_move h (invParam_ne_neg_one hv) hz

theorem bijOn_move (h : α ≠ β) (hv : v ≠ -1) :
    BijOn (move α β v) {z | denom α β v z ≠ 0} {z | denom α β (invParam v) z ≠ 0} := by
  refine (invOn_move h hv).bijOn (fun _ hz => denom_invParam_move_ne_zero h hv hz) ?_
  intro z hz
  simpa only [mem_ofPred, invParam_invParam hv] using
    denom_invParam_move_ne_zero h (invParam_ne_neg_one hv) hz

theorem analyticAt_invParam (hv : v ≠ -1) : AnalyticAt ℂ invParam v := by
  unfold invParam
  fun_prop (disch := exact one_add_ne_zero hv)

theorem analyticAt_move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q : E → ℂ} {x : E} (hp : AnalyticAt ℂ p x) (hq : AnalyticAt ℂ q x)
    (hd : denom α β (p x) (q x) ≠ 0) :
    AnalyticAt ℂ (fun u => move α β (p u) (q u)) x := by
  unfold move denom
  fun_prop (disch := exact hd)

theorem analyticAt_move_zero (h : α ≠ β) (z : ℂ) :
    AnalyticAt ℂ (fun v => move α β v z) 0 :=
  analyticAt_move analyticAt_id analyticAt_const (by simpa using sub_ne_zero.mpr h.symm)

theorem tendsto_move (h : α ≠ β) (z : ℂ) :
    Tendsto (fun v => move α β v z) (𝓝 0) (𝓝 z) := by
  simpa only [move_zero h] using (analyticAt_move_zero h z).continuousAt.tendsto

variable {K : Set ℂ}

theorem eventually_denom_ne_zero (h : α ≠ β) (hK : IsCompact K) :
    ∀ᶠ v in 𝓝 (0 : ℂ), ∀ z ∈ K, denom α β v z ≠ 0 := by
  refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
  have hc : ContinuousAt (fun p : ℂ × ℂ => denom α β p.1 p.2) (0, z) := by
    unfold denom
    fun_prop
  exact hc.eventually_ne (by simpa using sub_ne_zero.mpr h.symm)

end TwoPin

namespace AuxiliaryCell

open TwoPin

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem eventually_twoPin {i j : C.Vertex} (hij : i ≠ j) :
    ∀ᶠ v in 𝓝 (0 : ℂ), v ≠ -1 ∧
      (∀ z ∈ Metric.sphere C.center C.radius, denom (C.vertex i) (C.vertex j) v z ≠ 0) ∧
      Function.Injective (move (C.vertex i) (C.vertex j) v ∘ C.vertex) := by
  have h := C.vertex_injective.ne hij
  filter_upwards [eventually_ne_nhds (by simp : (0 : ℂ) ≠ -1),
    eventually_denom_ne_zero h (isCompact_sphere C.center C.radius)] with v hv hd
  refine ⟨hv, hd, fun k l hkl => C.vertex_injective ((bijOn_move h hv).injOn ?_ ?_ hkl)⟩
  · exact hd _ (Metric.mem_sphere.mpr (C.dist_vertex_center k))
  · exact hd _ (Metric.mem_sphere.mpr (C.dist_vertex_center l))

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace TwoPin

def inverseScale (α β v : ℂ) : ℂ := (1 + invParam v) * (β - α)

def circleForm (α β c : ℂ) (ρ : ℝ) (v y : ℂ) : ℝ :=
  let D := denom α β (invParam v) y
  ‖inverseScale α β v * (y - α) - (c - α) * D‖ ^ 2 - ρ ^ 2 * ‖D‖ ^ 2

def circleLead (α β c v : ℂ) : ℝ :=
  let q := inverseScale α β v
  ‖q‖ ^ 2 - 2 * (q * conj ((c - α) * invParam v)).re

def imageCenter (α β c v : ℂ) : ℂ :=
  α + (circleLead α β c v)⁻¹ • (conj (inverseScale α β v) * ((β - α) * (c - α)))

def imageRadius (α β c v : ℂ) : ℝ := dist α (imageCenter α β c v)

variable {α β c v y : ℂ} {ρ : ℝ}

theorem circleForm_eq_mul (hd : denom α β (invParam v) y ≠ 0) (c : ℂ) (ρ : ℝ) :
    circleForm α β c ρ v y =
      (dist (move α β (invParam v) y) c ^ 2 - ρ ^ 2) * ‖denom α β (invParam v) y‖ ^ 2 := by
  have hm : (move α β (invParam v) y - c) * denom α β (invParam v) y =
      inverseScale α β v * (y - α) - (c - α) * denom α β (invParam v) y := by
    rw [← sub_sub_sub_cancel_right _ _ α, sub_mul, move_sub_left hd, div_mul_cancel₀ _ hd]
    rfl
  rw [dist_eq_norm, sub_mul, ← mul_pow, ← norm_mul, hm]
  rfl

private theorem expand_form (q d w a x : ℂ) :
    ‖q * x - a * (d + w * x)‖ ^ 2 - ‖a‖ ^ 2 * ‖d + w * x‖ ^ 2 =
      (‖q‖ ^ 2 - 2 * (q * conj (a * w)).re) * ‖x‖ ^ 2 -
        2 * inner ℝ (conj q * (d * a)) x := by
  have cross : q * x * conj (a * (d + w * x)) =
      x * conj (conj q * (d * a)) + ‖x‖ ^ 2 • (q * conj (a * w)) := by
    rw [Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_mul, map_add, starRingEnd_self_apply]
    ring
  rw [norm_sub_sq_real, real_inner_comm _ (q * x), Complex.inner, cross, Complex.add_re,
    Complex.smul_re, smul_eq_mul, Complex.inner, norm_mul q, norm_mul a]
  ring

theorem circleForm_expand (ha : dist α c = ρ) (β v y : ℂ) :
    circleForm α β c ρ v y = circleLead α β c v * ‖y - α‖ ^ 2 -
      2 * inner ℝ (conj (inverseScale α β v) * ((β - α) * (c - α))) (y - α) := by
  rw [← ha, _root_.dist_comm, dist_eq_norm]
  exact expand_form (inverseScale α β v) (β - α) (invParam v) (c - α) (y - α)

private theorem complete_square {L : ℝ} (hL : L ≠ 0) (α y K : ℂ) :
    L * ‖y - α‖ ^ 2 - 2 * inner ℝ K (y - α) =
      L * (dist y (α + L⁻¹ • K) ^ 2 - dist α (α + L⁻¹ • K) ^ 2) := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub, sub_add_cancel_left, norm_neg,
    norm_sub_sq_real (y - α), real_inner_comm (L⁻¹ • K), real_inner_smul_left]
  field_simp
  ring

theorem circleForm_eq_power (ha : dist α c = ρ) (hL : circleLead α β c v ≠ 0) (y : ℂ) :
    circleForm α β c ρ v y = circleLead α β c v *
      (dist y (imageCenter α β c v) ^ 2 - imageRadius α β c v ^ 2) := by
  rw [circleForm_expand ha]
  exact complete_square hL α y _

@[simp] theorem inverseScale_zero (α β : ℂ) : inverseScale α β 0 = β - α := by
  simp [inverseScale]

@[simp] theorem circleLead_zero (α β c : ℂ) : circleLead α β c 0 = ‖β - α‖ ^ 2 := by
  simp [circleLead]

theorem imageCenter_zero (h : α ≠ β) (c : ℂ) : imageCenter α β c 0 = c := by
  have hd := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))
  rw [imageCenter, circleLead_zero, inverseScale_zero, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.real_smul, inv_smul_smul₀ hd, add_sub_cancel]

theorem tendsto_circleLead (α β c : ℂ) :
    Tendsto (circleLead α β c) (𝓝 0) (𝓝 (‖β - α‖ ^ 2)) := by
  have hw := (analyticAt_invParam (by simp : (0 : ℂ) ≠ -1)).continuousAt
  rw [← circleLead_zero]
  change ContinuousAt (circleLead α β c) 0
  unfold circleLead inverseScale
  fun_prop

theorem eventually_circleLead_pos (h : α ≠ β) (c : ℂ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 0 < circleLead α β c v :=
  (tendsto_circleLead α β c).eventually
    (lt_mem_nhds (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)) 2))

theorem tendsto_imageCenter (h : α ≠ β) (c : ℂ) :
    Tendsto (imageCenter α β c) (𝓝 0) (𝓝 c) := by
  have hw := (analyticAt_invParam (by simp : (0 : ℂ) ≠ -1)).continuousAt
  have hL : ContinuousAt (circleLead α β c) 0 := by
    simpa only [ContinuousAt, circleLead_zero] using tendsto_circleLead α β c
  have h₀ := (eventually_circleLead_pos h c).self_of_nhds.ne'
  suffices hc : ContinuousAt (imageCenter α β c) 0 by
    simpa only [imageCenter_zero h] using hc.tendsto
  unfold imageCenter inverseScale
  fun_prop (disch := exact h₀)

theorem tendsto_imageRadius (h : α ≠ β) (ha : dist α c = ρ) :
    Tendsto (imageRadius α β c) (𝓝 0) (𝓝 ρ) := by
  rw [← ha]
  exact tendsto_const_nhds.dist (tendsto_imageCenter h c)

theorem circleForm_eq_zero_iff (h : α ≠ β) (hv : v ≠ -1) (hρ : 0 ≤ ρ) (c y : ℂ) :
    circleForm α β c ρ v y = 0 ↔
      denom α β (invParam v) y ≠ 0 ∧ move α β (invParam v) y ∈ sphere c ρ := by
  by_cases hd : denom α β (invParam v) y = 0
  · have hy : y ≠ α := by
      intro he
      exact sub_ne_zero.mpr h.symm (by simpa [he] using hd)
    have hq : inverseScale α β v ≠ 0 :=
      mul_ne_zero (one_add_ne_zero (invParam_ne_neg_one hv)) (sub_ne_zero.mpr h.symm)
    simp [circleForm, hd, hq, sub_ne_zero.mpr hy]
  · rw [circleForm_eq_mul hd, mul_eq_zero, or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)),
      sub_eq_zero, sq_eq_sq₀ dist_nonneg hρ, and_iff_right hd, mem_sphere]

theorem mem_imageCircle_iff (h : α ≠ β) (hv : v ≠ -1) (ha : dist α c = ρ)
    (hL : circleLead α β c v ≠ 0) (y : ℂ) :
    y ∈ sphere (imageCenter α β c v) (imageRadius α β c v) ↔
      denom α β (invParam v) y ≠ 0 ∧ move α β (invParam v) y ∈ sphere c ρ := by
  have hr : 0 ≤ imageRadius α β c v := dist_nonneg
  rw [← circleForm_eq_zero_iff h hv (dist_nonneg.trans_eq ha), circleForm_eq_power ha hL,
    mul_eq_zero, or_iff_right hL, sub_eq_zero, sq_eq_sq₀ dist_nonneg hr, mem_sphere]

theorem bijOn_move_sphere (h : α ≠ β) (hv : v ≠ -1) (ha : dist α c = ρ)
    (hL : circleLead α β c v ≠ 0) (hd : ∀ z ∈ sphere c ρ, denom α β v z ≠ 0) :
    BijOn (move α β v) (sphere c ρ) (sphere (imageCenter α β c v) (imageRadius α β c v)) := by
  refine ⟨?_, (bijOn_move h hv).injOn.mono (fun z hz => hd z hz), ?_⟩
  · intro z hz
    rw [mem_imageCircle_iff h hv ha hL]
    exact ⟨denom_invParam_move_ne_zero h hv (hd z hz), by rwa [move_invParam_move h hv (hd z hz)]⟩
  · intro y hy
    obtain ⟨hd', hz⟩ := (mem_imageCircle_iff h hv ha hL y).mp hy
    exact ⟨_, hz, (invOn_move h hv).2 hd'⟩

theorem eventually_imageCircle (h : α ≠ β) (ha : dist α c = ρ) (hρ : 0 < ρ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 0 < imageRadius α β c v ∧
      BijOn (move α β v) (sphere c ρ) (sphere (imageCenter α β c v) (imageRadius α β c v)) := by
  filter_upwards [eventually_ne_nhds (by simp : (0 : ℂ) ≠ -1),
    eventually_denom_ne_zero h (isCompact_sphere c ρ), eventually_circleLead_pos h c,
    (tendsto_imageRadius h ha).eventually (lt_mem_nhds hρ)] with v hv hd hL hr
  exact ⟨hr, bijOn_move_sphere h hv ha hL.ne' hd⟩

end TwoPin

namespace AuxiliaryCell

open TwoPin

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem eventually_imageCircle {i j : C.Vertex} (hij : i ≠ j) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 0 < imageRadius (C.vertex i) (C.vertex j) C.center v ∧
      Function.Injective (move (C.vertex i) (C.vertex j) v ∘ C.vertex) ∧
      ∀ k, dist (move (C.vertex i) (C.vertex j) v (C.vertex k))
        (imageCenter (C.vertex i) (C.vertex j) C.center v) =
          imageRadius (C.vertex i) (C.vertex j) C.center v := by
  filter_upwards [C.eventually_twoPin hij,
    TwoPin.eventually_imageCircle (C.vertex_injective.ne hij) (C.dist_vertex_center i)
      C.radius_pos] with v hp hc
  exact ⟨hc.1, hp.2.2, fun k =>
    mem_sphere.mp (hc.2.mapsTo (mem_sphere.mpr (C.dist_vertex_center k)))⟩

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect

open Filter Set Topology

namespace TerminalRefinement

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ}
  {ι : Type*} {l : Filter ι} {f : ι → Fin (n + 1) → ℝ}

theorem Ordered.eventually_of_tendsto (hθ : Ordered θ) (hf : Tendsto f l (𝓝 θ)) :
    ∀ᶠ u in l, Ordered (f u) := by
  have hs : ∀ᶠ u in l, ∀ i : Fin n, f u i.castSucc < f u i.succ :=
    eventually_all.mpr fun i => (hf.apply_nhds i.castSucc).eventually_lt
      (hf.apply_nhds i.succ) (hθ.1 i.castSucc_lt_succ)
  filter_upwards [hs, (hf.apply_nhds (Fin.last n)).eventually_lt
    ((hf.apply_nhds 0).add tendsto_const_nhds) hθ.2] with u hu hlast
  exact ⟨Fin.strictMono_iff_lt_succ.mpr hu, hlast⟩

theorem tendsto_gap (hf : Tendsto f l (𝓝 θ)) :
    Tendsto (fun u => gap (f u)) l (𝓝 (gap θ)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  unfold gap
  by_cases hi : i = Fin.last n
  · simp only [if_pos hi]
    exact ((hf.apply_nhds 0).add tendsto_const_nhds).sub (hf.apply_nhds i)
  · simp only [if_neg hi]
    exact (hf.apply_nhds (i + 1)).sub (hf.apply_nhds i)

theorem tendsto_oppositeAngle (hf : Tendsto f l (𝓝 θ)) :
    Tendsto (fun u => oppositeAngle (f u)) l (𝓝 (oppositeAngle θ)) :=
  tendsto_pi_nhds.mpr fun i => ((tendsto_gap hf).apply_nhds i).div_const 2

end TerminalRefinement

namespace SaturatedPrice.AuxiliaryCell

open TerminalRefinement TwoPin EuclideanGeometry

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def liftAngles (c : ℂ) (p : C.Vertex → ℂ) (k : C.Vertex) : ℝ :=
  C.θ k + ((p k - c) / (C.vertex k - C.center)).arg

theorem radiusVector_ne_zero (k : C.Vertex) : C.vertex k - C.center ≠ 0 :=
  sub_ne_zero.mpr (circleMap_ne_center C.radius_pos.ne')

theorem circleMap_liftAngles {c : ℂ} {ρ : ℝ} {p : C.Vertex → ℂ} (k : C.Vertex)
    (hd : dist (p k) c = ρ) : circleMap c ρ (C.liftAngles c p k) = p k := by
  let q := (p k - c) / (C.vertex k - C.center)
  have hn : ‖q‖ = ρ / C.radius := by
    dsimp only [q]
    rw [norm_div, ← dist_eq_norm, hd, ← dist_eq_norm, C.dist_vertex_center]
  rw [← sub_left_inj (a := c), circleMap_sub_center]
  calc
    _ = circleMap 0 C.radius (C.θ k) * circleMap 0 ‖q‖ q.arg := by
      rw [circleMap_zero_mul, hn, mul_div_cancel₀ _ C.radius_pos.ne']
      rfl
    _ = p k - c := by
      rw [circleMap_zero_norm_arg, ← circleMap_sub_center C.center]
      exact mul_div_cancel₀ _ (C.radiusVector_ne_zero k)

theorem tendsto_liftAngles {ι : Type*} {l : Filter ι} {c : ι → ℂ} {p : ι → C.Vertex → ℂ}
    (hc : Tendsto c l (𝓝 C.center)) (hp : Tendsto p l (𝓝 C.vertex)) :
    Tendsto (fun u => C.liftAngles (c u) (p u)) l (𝓝 C.θ) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  have hq := ((hp.apply_nhds k).sub hc).div_const (C.vertex k - C.center)
  rw [div_self (C.radiusVector_ne_zero k)] at hq
  have ha := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hq
  simpa only [liftAngles, Function.comp_apply, Complex.arg_one, add_zero] using
    (tendsto_const_nhds (x := C.θ k)).add ha

def imageVertex (i j : C.Vertex) (v : ℂ) : C.Vertex → ℂ :=
  move (C.vertex i) (C.vertex j) v ∘ C.vertex

def imageAngles (i j : C.Vertex) (v : ℂ) : C.Vertex → ℝ :=
  C.liftAngles (imageCenter (C.vertex i) (C.vertex j) C.center v) (C.imageVertex i j v)

variable {i j : C.Vertex} (hij : i ≠ j)
include hij

theorem imageVertex_zero : C.imageVertex i j 0 = C.vertex :=
  funext fun k => move_zero (C.vertex_injective.ne hij) (C.vertex k)

theorem tendsto_imageVertex : Tendsto (C.imageVertex i j) (𝓝 0) (𝓝 C.vertex) :=
  tendsto_pi_nhds.mpr fun k => tendsto_move (C.vertex_injective.ne hij) (C.vertex k)

theorem tendsto_imageAngles : Tendsto (C.imageAngles i j) (𝓝 0) (𝓝 C.θ) :=
  C.tendsto_liftAngles (tendsto_imageCenter (C.vertex_injective.ne hij) C.center)
    (C.tendsto_imageVertex hij)

theorem eventually_imageOrder :
    ∀ᶠ v in 𝓝 (0 : ℂ),
      let c := imageCenter (C.vertex i) (C.vertex j) C.center v
      let ρ := imageRadius (C.vertex i) (C.vertex j) C.center v
      0 < ρ ∧ Ordered (C.imageAngles i j v) ∧
        ∀ k, circleMap c ρ (C.imageAngles i j v k) = C.imageVertex i j v k := by
  filter_upwards [C.eventually_imageCircle hij,
    C.ordered.eventually_of_tendsto (C.tendsto_imageAngles hij)] with v hc ho
  exact ⟨hc.1, ho, fun k => C.circleMap_liftAngles k (hc.2.2 k)⟩

end SaturatedPrice.AuxiliaryCell

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Metric Set Topology TerminalRefinement

namespace TwoPin

def multiplier (α β A B : ℂ) : ℂ := (B - A) / (β - α)

def similarity (α β A B : ℂ) : ℂ →ᵃ[ℂ] ℂ :=
  AffineMap.const ℂ ℂ A + multiplier α β A B • (AffineMap.id ℂ ℂ - AffineMap.const ℂ ℂ α)

variable {α β A B : ℂ}

theorem similarity_apply (α β A B z : ℂ) :
    similarity α β A B z = A + (B - A) / (β - α) * (z - α) := rfl

theorem multiplier_ne_zero (h : α ≠ β) (h' : A ≠ B) : multiplier α β A B ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h'.symm) (sub_ne_zero.mpr h.symm)

@[simp] theorem similarity_left (α β A B : ℂ) : similarity α β A B α = A := by
  rw [similarity_apply, sub_self, mul_zero, add_zero]

theorem similarity_right (h : α ≠ β) (A B : ℂ) : similarity α β A B β = B := by
  rw [similarity_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm), add_sub_cancel]

theorem similarity_unique (h : α ≠ β) {f : ℂ →ᵃ[ℂ] ℂ} (ha : f α = A) (hb : f β = B) :
    f = similarity α β A B := by
  apply AffineMap.ext
  intro z
  have hz : AffineMap.lineMap α β ((z - α) / (β - α)) = z := by
    rw [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm),
      sub_add_cancel]
  rw [← hz, AffineMap.apply_lineMap, AffineMap.apply_lineMap, ha, hb,
    similarity_left, similarity_right h]

theorem similarity_self (h : α ≠ β) : similarity α β α β = AffineMap.id ℂ ℂ :=
  (similarity_unique h (f := AffineMap.id ℂ ℂ) rfl rfl).symm

theorem similarity_sub (α β A B z w : ℂ) :
    similarity α β A B z - similarity α β A B w = multiplier α β A B * (z - w) := by
  rw [similarity_apply, similarity_apply, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right]
  rfl

variable {n : ℕ} {θ : Fin (n + 1) → ℝ}

def rotatedLifts (m : ℂ) (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  m.arg + θ k

theorem similarity_circleMap (α β A B c : ℂ) (ρ t : ℝ) :
    similarity α β A B (circleMap c ρ t) =
      circleMap (similarity α β A B c) (‖multiplier α β A B‖ * ρ)
        ((multiplier α β A B).arg + t) := by
  rw [← sub_left_inj (a := similarity α β A B c), similarity_sub, circleMap_sub_center,
    circleMap_sub_center, ← circleMap_zero_mul, circleMap_zero_norm_arg]

theorem ordered_rotatedLifts (m : ℂ) (hθ : Ordered θ) : Ordered (rotatedLifts m θ) := by
  refine ⟨fun _ _ hij => add_lt_add_right (hθ.1 hij) _, ?_⟩
  rw [rotatedLifts, rotatedLifts, add_assoc]
  exact add_lt_add_right hθ.2 _

def variation (α β A B v z : ℂ) : ℂ := similarity α β A B (move α β v z)

theorem variation_left (h : α ≠ β) (A B v : ℂ) : variation α β A B v α = A := by
  rw [variation, move_left h, similarity_left]

theorem variation_right (h : α ≠ β) {v : ℂ} (hv : v ≠ -1) (A B : ℂ) :
    variation α β A B v β = B := by
  rw [variation, move_right h hv, similarity_right h]

theorem variation_self (h : α ≠ β) (v z : ℂ) : variation α β α β v z = move α β v z := by
  rw [variation, similarity_self h, AffineMap.id_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {f g p q : E → ℂ}

theorem analyticAt_similarity (α β : ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hq : AnalyticAt ℂ q x) :
    AnalyticAt ℂ (fun u => similarity α β (f u) (g u) (q u)) x := by
  simp only [similarity_apply]
  fun_prop

theorem analyticAt_variation (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hp : AnalyticAt ℂ p x) (hq : AnalyticAt ℂ q x) (hd : denom α β (p x) (q x) ≠ 0) :
    AnalyticAt ℂ (fun u => variation α β (f u) (g u) (p u) (q u)) x :=
  analyticAt_similarity α β hf hg (analyticAt_move hp hq hd)

variable {ι : Type*} {l : Filter ι} {a b z : ι → ℂ}

theorem tendsto_multiplier (h : α ≠ β) (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun u => multiplier α β (a u) (b u)) l (𝓝 1) := by
  simpa only [multiplier, div_self (sub_ne_zero.mpr h.symm)] using (hb.sub ha).div_const (β - α)

theorem tendsto_rotatedLifts {m : ι → ℂ} {t : ι → Fin (n + 1) → ℝ}
    (hm : Tendsto m l (𝓝 1)) (ht : Tendsto t l (𝓝 θ)) :
    Tendsto (fun u => rotatedLifts (m u) (t u)) l (𝓝 θ) := by
  have hs := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hm
  refine tendsto_pi_nhds.mpr fun k => ?_
  simpa only [rotatedLifts, Function.comp_apply, Complex.arg_one, zero_add] using
    hs.add (ht.apply_nhds k)

end TwoPin

namespace AuxiliaryCell

open TwoPin EuclideanGeometry

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def variationVertex (i j : C.Vertex) (A B v : ℂ) : C.Vertex → ℂ :=
  variation (C.vertex i) (C.vertex j) A B v ∘ C.vertex

def variationCenter (i j : C.Vertex) (A B v : ℂ) : ℂ :=
  similarity (C.vertex i) (C.vertex j) A B
    (imageCenter (C.vertex i) (C.vertex j) C.center v)

def variationRadius (i j : C.Vertex) (A B v : ℂ) : ℝ :=
  ‖multiplier (C.vertex i) (C.vertex j) A B‖ * imageRadius (C.vertex i) (C.vertex j) C.center v

def variationAngles (i j : C.Vertex) (A B v : ℂ) : C.Vertex → ℝ :=
  rotatedLifts (multiplier (C.vertex i) (C.vertex j) A B) (C.imageAngles i j v)

variable {i j : C.Vertex} (hij : i ≠ j)
include hij

theorem variationVertex_pins (A B : ℂ) {v : ℂ} (hv : v ≠ -1) :
    C.variationVertex i j A B v i = A ∧ C.variationVertex i j A B v j = B :=
  ⟨variation_left (C.vertex_injective.ne hij) A B v,
    variation_right (C.vertex_injective.ne hij) hv A B⟩

theorem variationVertex_self (v : ℂ) :
    C.variationVertex i j (C.vertex i) (C.vertex j) v = C.imageVertex i j v :=
  funext fun k => variation_self (C.vertex_injective.ne hij) v (C.vertex k)

theorem analyticAt_variationVertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B v : E → ℂ} {x : E} (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x)
    (hv : AnalyticAt ℂ v x) (h0 : v x = 0) (k : C.Vertex) :
    AnalyticAt ℂ (fun u => C.variationVertex i j (A u) (B u) (v u) k) x := by
  have hd : denom (C.vertex i) (C.vertex j) (v x) (C.vertex k) ≠ 0 := by
    rw [h0, denom_zero]
    exact sub_ne_zero.mpr (C.vertex_injective.ne hij.symm)
  exact analyticAt_variation hA hB hv analyticAt_const hd

theorem eventually_variationOrder :
    ∀ᶠ v in 𝓝 (0 : ℂ), ∀ A B : ℂ, A ≠ B →
      0 < C.variationRadius i j A B v ∧ Ordered (C.variationAngles i j A B v) ∧
        ∀ k, circleMap (C.variationCenter i j A B v) (C.variationRadius i j A B v)
          (C.variationAngles i j A B v k) = C.variationVertex i j A B v k := by
  filter_upwards [C.eventually_imageOrder hij] with v hv A B hAB
  obtain ⟨hr, ho, hp⟩ := hv
  refine ⟨mul_pos (norm_pos_iff.mpr (multiplier_ne_zero (C.vertex_injective.ne hij) hAB)) hr,
    ordered_rotatedLifts _ ho, fun k => ?_⟩
  rw [variationCenter, variationRadius, variationAngles, rotatedLifts,
    ← similarity_circleMap, hp]
  rfl

variable {ι : Type*} {l : Filter ι} {A B v : ι → ℂ}
  (hA : Tendsto A l (𝓝 (C.vertex i))) (hB : Tendsto B l (𝓝 (C.vertex j)))
  (hv : Tendsto v l (𝓝 0))
include hA hB hv

theorem tendsto_variationAngles :
    Tendsto (fun u => C.variationAngles i j (A u) (B u) (v u)) l (𝓝 C.θ) :=
  tendsto_rotatedLifts (tendsto_multiplier (C.vertex_injective.ne hij) hA hB)
    ((C.tendsto_imageAngles hij).comp hv)

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set TerminalRefinement

variable {n : ℕ} {i j k : Fin (n + 1)} {p q : Fin (n + 2) → ℂ}

def journeyLength (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc i j, dist (p k.castSucc) (p k.succ)

@[simp] theorem journeyLength_singleton (i : Fin (n + 1)) (p : Fin (n + 2) → ℂ) :
    journeyLength i i p = dist (p i.castSucc) (p i.succ) := by
  simp [journeyLength]

theorem continuous_journeyLength (i j : Fin (n + 1)) : Continuous (journeyLength i j) :=
  continuous_finsetSum _ fun k _ => (continuous_apply k.castSucc).dist (continuous_apply k.succ)

theorem journeyLength_congr (h : EqOn p q (Icc i.castSucc j.succ)) :
    journeyLength i j p = journeyLength i j q := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_Icc.mp hk
  have hl := Fin.castSucc_le_castSucc_iff.mpr hi
  have hr := Fin.succ_le_succ_iff.mpr hj
  rw [h ⟨hl, k.castSucc_le_succ.trans hr⟩, h ⟨hl.trans k.castSucc_le_succ, hr⟩]

theorem journeyLength_eq_zero_iff :
    journeyLength i j p = 0 ↔ ∀ k ∈ Icc i j, p k.castSucc = p k.succ := by
  rw [journeyLength, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => dist_nonneg)]
  simp only [Finset.mem_Icc, mem_Icc, dist_eq_zero]

theorem journeyLength_split {r : Fin n} (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (p : Fin (n + 2) → ℂ) :
    journeyLength i j p = journeyLength i r.castSucc p + journeyLength r.succ j p := by
  have hd : Disjoint (Finset.Icc i r.castSucc) (Finset.Icc r.succ j) := by
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    exact Fin.castSucc_lt_succ.not_ge
      ((Finset.mem_Icc.mp hk').1.trans (Finset.mem_Icc.mp hk).2)
  have hu : Finset.Icc i r.castSucc ∪ Finset.Icc r.succ j = Finset.Icc i j := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      at hi hj ⊢
    omega
  rw [journeyLength, journeyLength, journeyLength, ← Finset.sum_union hd, hu]

variable (D : AuxiliaryDevelopment n)

def closedCut (a : Fin (n + 2)) : Set ℂ :=
  segment ℝ (D.atCut Separator.L a) (D.atCut Separator.U a)

theorem closedCut_internal (r : Fin n) : D.closedCut r.castSucc.succ =
    segment ℝ (D.separator r).L (D.separator r).U := by
  rw [closedCut, D.atCut_internal, D.atCut_internal]

theorem isCompact_closedCut (a : Fin (n + 2)) : IsCompact (D.closedCut a) := by
  rw [closedCut, segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem closedCut_castSucc_subset (k : Fin (n + 1)) :
    D.closedCut k.castSucc ⊆ (D.cell k).hull := by
  rw [closedCut, D.atCut_castSucc, D.atCut_castSucc,
    ← (D.cell k).lowerPoint_zero, ← (D.cell k).upperPoint_zero]
  exact (convex_polygonHull _ _ _).segment_subset
    ((D.cell k).vertex_mem _) ((D.cell k).vertex_mem _)

theorem closedCut_succ_subset (k : Fin (n + 1)) :
    D.closedCut k.succ ⊆ (D.cell k).hull := by
  rw [closedCut, D.atCut_succ, D.atCut_succ,
    ← (D.cell k).lowerPoint_last, ← (D.cell k).upperPoint_last]
  exact (convex_polygonHull _ _ _).segment_subset
    ((D.cell k).vertex_mem _) ((D.cell k).vertex_mem _)

structure Journey (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop where
  le : i ≤ j
  start_mem : p i.castSucc ∈ (D.cell i).hull
  end_mem : p j.succ ∈ (D.cell j).hull
  mark_mem : ∀ a ∈ Ioo i.castSucc j.succ, p a ∈ D.closedCut a

namespace Journey

variable {D} (h : D.Journey i j p)
include h

theorem endpoints_mem (hk : k ∈ Icc i j) :
    p k.castSucc ∈ (D.cell k).hull ∧ p k.succ ∈ (D.cell k).hull := by
  constructor
  · rcases hk.1.eq_or_lt with rfl | hlt
    · exact h.start_mem
    · exact D.closedCut_castSucc_subset k (h.mark_mem _
        ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, Fin.castSucc_lt_succ_iff.mpr hk.2⟩)
  · rcases hk.2.eq_or_lt with rfl | hlt
    · exact h.end_mem
    · exact D.closedCut_succ_subset k (h.mark_mem _
        ⟨Fin.castSucc_lt_succ_iff.mpr hk.1, Fin.succ_lt_succ_iff.mpr hlt⟩)

theorem restrict {l r : Fin (n + 1)} (hil : i ≤ l) (hlr : l ≤ r) (hrj : r ≤ j) :
    D.Journey l r p :=
  ⟨hlr, (h.endpoints_mem ⟨hil, hlr.trans hrj⟩).1, (h.endpoints_mem ⟨hil.trans hlr, hrj⟩).2,
    fun a ha => h.mark_mem a (Ioo_subset_Ioo (Fin.castSucc_le_castSucc_iff.mpr hil)
      (Fin.succ_le_succ_iff.mpr hrj) ha)⟩

theorem split {r : Fin n} (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    D.Journey i r.castSucc p ∧ D.Journey r.succ j p ∧
      journeyLength i j p = journeyLength i r.castSucc p + journeyLength r.succ j p :=
  ⟨h.restrict le_rfl hi (r.castSucc_le_succ.trans hj),
    h.restrict (hi.trans r.castSucc_le_succ) hj le_rfl, journeyLength_split hi hj p⟩

end Journey

def journeyMarks (i j : Fin (n + 1)) (X Y : ℂ) : Set (Fin (n + 2) → ℂ) :=
  Set.pi univ fun a => if a ≤ i.castSucc then {X} else
    if j.succ ≤ a then {Y} else D.closedCut a

theorem isCompact_journeyMarks (i j : Fin (n + 1)) (X Y : ℂ) :
    IsCompact (D.journeyMarks i j X Y) := by
  apply isCompact_univ_pi
  intro a
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_singleton
  · exact D.isCompact_closedCut a

theorem journeyMarks_nonempty (i j : Fin (n + 1)) (X Y : ℂ) :
    (D.journeyMarks i j X Y).Nonempty := by
  apply univ_pi_nonempty_iff.mpr
  intro a
  split_ifs
  · exact singleton_nonempty _
  · exact singleton_nonempty _
  · exact ⟨_, left_mem_segment ℝ _ _⟩

theorem exists_isMinOn_journeyLength (i j : Fin (n + 1)) (X Y : ℂ) :
    ∃ p ∈ D.journeyMarks i j X Y, IsMinOn (journeyLength i j) (D.journeyMarks i j X Y) p :=
  (D.isCompact_journeyMarks i j X Y).exists_isMinOn (D.journeyMarks_nonempty i j X Y)
    (continuous_journeyLength i j).continuousOn

theorem journeyMarks_spec {D : AuxiliaryDevelopment n} {X Y : ℂ} (hij : i ≤ j)
    (hp : p ∈ D.journeyMarks i j X Y) :
    p i.castSucc = X ∧ p j.succ = Y ∧ ∀ a ∈ Ioo i.castSucc j.succ, p a ∈ D.closedCut a := by
  have h := Fin.castSucc_lt_succ_iff.mpr hij
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · simpa only [ite_true, le_refl, mem_singleton_iff] using hp i.castSucc (mem_univ _)
  · simpa only [if_neg h.not_ge, ite_true, le_refl, mem_singleton_iff] using
      hp j.succ (mem_univ _)
  · simpa only [if_neg ha.1.not_ge, if_neg ha.2.not_ge] using hp a (mem_univ _)

theorem journey_of_mem_journeyMarks (hij : i ≤ j) {X Y : ℂ} (hx : X ∈ (D.cell i).hull)
    (hy : Y ∈ (D.cell j).hull) (hp : p ∈ D.journeyMarks i j X Y) :
    D.Journey i j p := by
  obtain ⟨hs, ht, ha⟩ := journeyMarks_spec hij hp
  exact ⟨hij, hs.symm ▸ hx, ht.symm ▸ hy, ha⟩

theorem Journey.exists_mem_journeyMarks {D : AuxiliaryDevelopment n} (h : D.Journey i j p) :
    ∃ q ∈ D.journeyMarks i j (p i.castSucc) (p j.succ), EqOn q p (Icc i.castSucc j.succ) := by
  refine ⟨fun a => if a ≤ i.castSucc then p i.castSucc else
      if j.succ ≤ a then p j.succ else p a, ?_, ?_⟩
  · intro a _
    dsimp only
    split_ifs with hl hr
    · exact mem_singleton _
    · exact mem_singleton _
    · exact h.mark_mem a ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩
  · intro a ha
    dsimp only
    split_ifs with hl hr
    · exact congrArg p (ha.1.antisymm hl)
    · exact congrArg p (hr.antisymm ha.2)
    · rfl

structure ShortestJourney (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop
    extends D.Journey i j p where
  minimal : ∀ {q}, D.Journey i j q → q i.castSucc = p i.castSucc → q j.succ = p j.succ →
    journeyLength i j p ≤ journeyLength i j q

theorem exists_shortestJourney (hij : i ≤ j) {X Y : ℂ} (hx : X ∈ (D.cell i).hull)
    (hy : Y ∈ (D.cell j).hull) :
    ∃ p, D.ShortestJourney i j p ∧ p i.castSucc = X ∧ p j.succ = Y := by
  obtain ⟨p, hp, hm⟩ := D.exists_isMinOn_journeyLength i j X Y
  obtain ⟨hs, ht, _⟩ := journeyMarks_spec hij hp
  refine ⟨p, ⟨D.journey_of_mem_journeyMarks hij hx hy hp, ?_⟩, hs, ht⟩
  intro q hq h₁ h₂
  obtain ⟨r, hr, he⟩ := hq.exists_mem_journeyMarks
  rw [h₁, h₂, hs, ht] at hr
  exact (isMinOn_iff.mp hm r hr).trans_eq (journeyLength_congr he)

theorem Journey.exists_shortest_le {D : AuxiliaryDevelopment n} (h : D.Journey i j p) :
    ∃ q, D.ShortestJourney i j q ∧ q i.castSucc = p i.castSucc ∧ q j.succ = p j.succ ∧
      journeyLength i j q ≤ journeyLength i j p := by
  obtain ⟨q, hq, hs, ht⟩ := D.exists_shortestJourney h.le h.start_mem h.end_mem
  exact ⟨q, hq, hs, ht, hq.minimal h hs.symm ht.symm⟩

theorem ShortestJourney.restrict {D : AuxiliaryDevelopment n} (h : D.ShortestJourney i j p)
    {l r : Fin (n + 1)} (hil : i ≤ l) (hlr : l ≤ r) (hrj : r ≤ j) :
    D.ShortestJourney l r p := by
  refine ⟨h.toJourney.restrict hil hlr hrj, ?_⟩
  intro q hq hl hr
  let u (a : Fin (n + 2)) := if a ∈ Ioo l.castSucc r.succ then q a else p a
  have hout (a) (ha : a ≤ l.castSucc ∨ r.succ ≤ a) : u a = p a :=
    if_neg fun hb => ha.elim (not_le.mpr hb.1) (not_le.mpr hb.2)
  have hin : EqOn u q (Icc l.castSucc r.succ) := by
    intro a ha
    rcases ha.1.eq_or_lt with rfl | h₁
    · exact (hout _ (.inl le_rfl)).trans hl.symm
    rcases ha.2.eq_or_lt with rfl | h₂
    · exact (hout _ (.inr le_rfl)).trans hr.symm
    exact if_pos (show a ∈ Ioo l.castSucc r.succ from ⟨h₁, h₂⟩)
  have hs := hout _ (.inl (Fin.castSucc_le_castSucc_iff.mpr hil))
  have ht := hout _ (.inr (Fin.succ_le_succ_iff.mpr hrj))
  have hu : D.Journey i j u := by
    refine ⟨h.le, hs.symm ▸ h.start_mem, ht.symm ▸ h.end_mem, fun a ha => ?_⟩
    exact iteInduction (fun hb => hq.mark_mem a hb) (fun _ => h.mark_mem a ha)
  have he : journeyLength l r u - journeyLength l r p =
      journeyLength i j u - journeyLength i j p := by
    unfold journeyLength
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_subset (Finset.Icc_subset_Icc hil hrj) fun k _ hk => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hkl | hrk
    · have he := Fin.succ_le_castSucc_iff.mpr hkl
      rw [hout _ (.inl (k.castSucc_le_succ.trans he)), hout _ (.inl he), sub_self]
    · have he := Fin.succ_le_castSucc_iff.mpr hrk
      rw [hout _ (.inr he), hout _ (.inr (he.trans k.castSucc_le_succ)), sub_self]
  rw [journeyLength_congr hin] at he
  exact sub_nonneg.mp (he.trans_ge (sub_nonneg.mpr (h.minimal hu hs ht)))

abbrev fullJourneys := D.journeyMarks 0 (Fin.last n) 0 1

theorem mem_fullJourneys_iff : p ∈ D.fullJourneys ↔
    p 0 = 0 ∧ p (Fin.last _) = 1 ∧ ∀ r : Fin n, p r.castSucc.succ ∈
      segment ℝ (D.separator r).L (D.separator r).U := by
  constructor
  · intro hp
    obtain ⟨hs, ht, ha⟩ := journeyMarks_spec (Fin.zero_le (Fin.last n)) hp
    refine ⟨hs, ht, fun r => ?_⟩
    rw [← D.closedCut_internal]
    exact ha _ ⟨r.castSucc.succ_pos, r.succ.castSucc_lt_last⟩
  · rintro ⟨hs, ht, ha⟩ a _
    change p a ∈ if a ≤ 0 then ({0} : Set ℂ) else
      if Fin.last (n + 1) ≤ a then {1} else D.closedCut a
    split_ifs with hl hr
    · rw [hl.antisymm (Fin.zero_le a), mem_singleton_iff, hs]
    · rw [a.le_last.antisymm hr, mem_singleton_iff, ht]
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨k, rfl⟩
      · exact (hl le_rfl).elim
      rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
      · rw [D.closedCut_internal]
        exact ha r
      · exact (hr le_rfl).elim

theorem journey_of_mem_fullJourneys (hp : p ∈ D.fullJourneys) :
    D.Journey 0 (Fin.last n) p := by
  refine D.journey_of_mem_journeyMarks (Fin.zero_le _) ?_ ?_ hp
  · simpa only [Fin.castSucc_zero, D.mark_zero, Complex.ofReal_zero] using
      D.segment_subset 0 (left_mem_segment ℝ _ _)
  · simpa only [Fin.succ_last, D.mark_last, Complex.ofReal_one] using
      D.segment_subset (Fin.last n) (right_mem_segment ℝ _ _)

def axisMarks (a : Fin (n + 2)) : ℂ := D.mark a

theorem axisMarks_mem_fullJourneys : D.axisMarks ∈ D.fullJourneys := by
  rw [D.mem_fullJourneys_iff]
  refine ⟨by simp [axisMarks], by simp [axisMarks], fun r => ?_⟩
  rw [axisMarks, D.mark_internal]
  exact openSegment_subset_segment ℝ _ _ (D.separator r).onSide

theorem journeyLength_axisMarks :
    journeyLength 0 (Fin.last n) D.axisMarks = 1 := by
  have hall : Finset.Icc 0 (Fin.last n) = Finset.univ :=
    Finset.eq_univ_of_forall fun k => Finset.mem_Icc.mpr ⟨Fin.zero_le _, k.le_last⟩
  rw [journeyLength, hall]
  exact D.sum_lengths

theorem exists_shortest_split_of_endpoint (hp : p ∈ D.fullJourneys) {r : Fin n}
    (hv : p r.castSucc.succ = (D.separator r).L ∨ p r.castSucc.succ = (D.separator r).U) :
    ∃ v ∈ D.boundary.joiningSide r, p r.castSucc.succ = D.develop v ∧
      ∃ q s, D.ShortestJourney 0 r.castSucc q ∧ D.ShortestJourney r.succ (Fin.last n) s ∧
        q 0 = 0 ∧ q r.castSucc.succ = D.develop v ∧ s r.succ.castSucc = D.develop v ∧
        s (Fin.last _) = 1 ∧ journeyLength 0 r.castSucc q + journeyLength r.succ (Fin.last n) s ≤
          journeyLength 0 (Fin.last n) p := by
  obtain ⟨v, he, hv⟩ : ∃ v ∈ D.boundary.joiningSide r, p r.castSucc.succ = D.develop v := by
    rcases hv with hl | hu
    · exact ⟨_, Sym2.mem_mk_left _ _, hl.trans (D.develop_joinLower r).symm⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, hu.trans (D.develop_joinUpper r).symm⟩
  obtain ⟨hx, hy, _⟩ := D.mem_fullJourneys_iff.mp hp
  obtain ⟨hl, hr, hsum⟩ := (D.journey_of_mem_fullJourneys hp).split
    (Fin.zero_le r.castSucc) r.succ.le_last
  obtain ⟨q, hq, hq₀, hq₁, h₁⟩ := hl.exists_shortest_le
  obtain ⟨s, hs, hs₀, hs₁, h₂⟩ := hr.exists_shortest_le
  exact ⟨v, he, hv, q, s, hq, hs, hq₀.trans hx, hq₁.trans hv, hs₀.trans hv, hs₁.trans hy,
    (add_le_add h₁ h₂).trans_eq hsum.symm⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set AffineMap TerminalRefinement

variable {A B X Y Z : ℂ}

theorem isMinOn_line_of_openSegment {f : ℂ → ℝ} (hf : ConvexOn ℝ univ f)
    (hz : Z ∈ openSegment ℝ A B) (hm : IsMinOn f (segment ℝ A B) Z) :
    IsMinOn f (line[ℝ, A, B] : Set ℂ) Z := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have h : IsMinOn (f ∘ lineMap A B) (Icc (0 : ℝ) 1) t :=
    fun _ hu => hm (lineMap_mem_segment ℝ A B hu)
  have hc : ConvexOn ℝ univ (f ∘ lineMap A B) := hf.comp_affineMap _
  have hall := IsMinOn.of_isLocalMin_of_convex_univ (h.isLocalMin (Icc_mem_nhds ht.1 ht.2)) hc
  refine isMinOn_iff.mpr fun W hw => ?_
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw
  exact hall u

theorem isMinOn_line_dist_add_dist_iff (hop : line[ℝ, A, B].WOppSide X Y) :
    IsMinOn (fun W => dist X W + dist W Y) (line[ℝ, A, B] : Set ℂ) Z ↔ Wbtw ℝ X Z Y := by
  constructor
  · intro hm
    obtain ⟨W, hw, hb⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.mp hop
    exact dist_add_dist_eq_iff.mp (le_antisymm
      ((isMinOn_iff.mp hm W hw).trans_eq hb.dist_add_dist) (dist_triangle _ _ _))
  · exact fun hb => isMinOn_iff.mpr fun W _ => hb.dist_add_dist.trans_le (dist_triangle X W Y)

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ}

theorem journeyLength_pair (r : Fin n) (p : Fin (n + 2) → ℂ) :
    journeyLength r.castSucc r.succ p =
      dist (p r.castSucc.castSucc) (p r.castSucc.succ) +
      dist (p r.castSucc.succ) (p r.succ.succ) := by
  rw [journeyLength_split (r := r) le_rfl le_rfl, journeyLength_singleton,
    journeyLength_singleton, Fin.succ_castSucc]

theorem internal_cut_mem (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    r.castSucc.succ ∈ Ioo i.castSucc j.succ :=
  ⟨Fin.castSucc_lt_succ_iff.mpr hi, Fin.castSucc_lt_succ_iff.mpr hj⟩

namespace Journey

variable (h : D.Journey i j p) (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
include h hi hj

theorem mem_separator :
    p r.castSucc.succ ∈ segment ℝ (D.separator r).L (D.separator r).U := by
  rw [← D.closedCut_internal]
  exact h.mark_mem _ (internal_cut_mem hi hj)

theorem mem_openSeparator_of_ne (hl : p r.castSucc.succ ≠ (D.separator r).L)
    (hu : p r.castSucc.succ ≠ (D.separator r).U) :
    p r.castSucc.succ ∈ openSegment ℝ (D.separator r).L (D.separator r).U :=
  mem_openSegment_of_ne_left_right hl.symm hu.symm (h.mem_separator hi hj)

theorem update_mark (hz : Z ∈ segment ℝ (D.separator r).L (D.separator r).U) :
    D.Journey i j (Function.update p r.castSucc.succ Z) := by
  have hc := internal_cut_mem hi hj
  refine ⟨h.le, ?_, ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne hc.1.ne]
    exact h.start_mem
  · rw [Function.update_of_ne hc.2.ne']
    exact h.end_mem
  · by_cases he : a = r.castSucc.succ
    · subst a
      rwa [Function.update_self, D.closedCut_internal]
    · rw [Function.update_of_ne he]
      exact h.mark_mem a ha

end Journey

namespace ShortestJourney

variable (h : D.ShortestJourney i j p) (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
include h hi hj

theorem isMinOn_separator :
    IsMinOn (fun Z => dist (p r.castSucc.castSucc) Z + dist Z (p r.succ.succ))
      (segment ℝ (D.separator r).L (D.separator r).U) (p r.castSucc.succ) := by
  refine isMinOn_iff.mpr fun Z hz => ?_
  have hp := h.restrict hi r.castSucc_le_succ hj
  have hq := hp.toJourney.update_mark le_rfl le_rfl hz
  have hc := internal_cut_mem (r := r) le_rfl le_rfl
  have hm := hp.minimal hq (Function.update_of_ne hc.1.ne _ _)
    (Function.update_of_ne hc.2.ne' _ _)
  rwa [journeyLength_pair, journeyLength_pair, Function.update_self,
    Function.update_of_ne hc.1.ne, Function.update_of_ne hc.2.ne'] at hm

variable (hz : p r.castSucc.succ ∈ openSegment ℝ (D.separator r).L (D.separator r).U)
include hz

theorem isMinOn_separator_line :
    IsMinOn (fun Z => dist (p r.castSucc.castSucc) Z + dist Z (p r.succ.succ))
      (line[ℝ, (D.separator r).L, (D.separator r).U] : Set ℂ) (p r.castSucc.succ) := by
  refine isMinOn_line_of_openSegment ?_ hz (h.isMinOn_separator hi hj)
  simp_rw [_root_.dist_comm (p r.castSucc.castSucc)]
  exact (convexOn_univ_dist _).add (convexOn_univ_dist _)

theorem wbtw_of_openSegment :
    Wbtw ℝ (p r.castSucc.castSucc) (p r.castSucc.succ) (p r.succ.succ) := by
  have hp := h.restrict hi r.castSucc_le_succ hj
  exact (isMinOn_line_dist_add_dist_iff (D.wOppSide_hulls r hp.start_mem hp.end_mem)).mp
    (h.isMinOn_separator_line hi hj hz)

end ShortestJourney

theorem segment_subset_separator_iff (D : AuxiliaryDevelopment n) (r : Fin n)
    (hx : X ∈ (D.cell r.castSucc).hull) (hy : Y ∈ (D.cell r.succ).hull) :
    segment ℝ X Y ⊆ segment ℝ (D.separator r).L (D.separator r).U ↔
      transitDet (Y - X) ((D.separator r).U - (D.separator r).L) = 0 := by
  have area (A B : ℂ) : transitDet (Y - X) (B - A) = sideDet A B X - sideDet A B Y := by
    simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
    ring
  rw [area, sub_eq_zero]
  constructor
  · intro hs
    have zero {W : ℂ} (hw : W ∈ segment ℝ X Y) :=
      sideDet_eq_zero_of_mem_line (mem_segment_iff_wbtw.mp (hs hw)).mem_affineSpan
    exact (zero (left_mem_segment ℝ X Y)).trans (zero (right_mem_segment ℝ X Y)).symm
  · intro he
    have hzero := le_antisymm (he.trans_le (D.sideDet_nonpos_of_mem_entry_cell r hy))
      (D.sideDet_nonneg_of_mem_exit_cell r hx)
    have hl := (D.separator r).mem_line_iff_sideDet_eq_zero.mpr hzero
    have hr := (D.separator r).mem_line_iff_sideDet_eq_zero.mpr (he.symm.trans hzero)
    apply (convex_segment _ _).segment_subset
    · rw [← (D.exit_endpoints r).1, ← (D.exit_endpoints r).2] at hl ⊢
      exact (D.cell r.castSucc).mem_side_of_mem_line _ hx hl
    · rw [AffineSubspace.affineSpan_pair_comm] at hr
      rw [segment_symm]
      rw [← (D.entry_endpoints r).1, ← (D.entry_endpoints r).2] at hr ⊢
      exact (D.cell r.succ).mem_side_of_mem_line _ hy hr

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect

open Set AffineMap

namespace TerminalRefinement.Ordered

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ} {i j : Fin (n + 1)}
  (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hn : 3 ≤ n + 1) (hij : i ≠ j)
include hθ hρ hn hij

theorem sideDet_pos_of_mem_openSide {X : ℂ}
    (hx : X ∈ openSegment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1)))) :
    0 < sideDet (circleMap c ρ (θ j)) (circleMap c ρ (θ (j + 1))) X := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [sideDet_lineMap]
  have h k := hθ.sideDet_nonneg c hρ j (vertex_mem_polygonHull c ρ θ k)
  by_cases he : i = j + 1
  · have hne : i + 1 ≠ j := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_add_one, Fin.val_last] at he ⊢
      split_ifs at * <;> omega
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (h i))
      (mul_pos ht.1 (hθ.sideDet_pos c hρ hne (fun e => hij (add_right_cancel e))))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hθ.sideDet_pos c hρ hij he))
      (mul_nonneg ht.1.le (h (i + 1)))

theorem openSide_disjoint_side :
    Disjoint (openSegment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))))
      (segment ℝ (circleMap c ρ (θ j)) (circleMap c ρ (θ (j + 1)))) := by
  refine Set.disjoint_left.mpr fun X hx hy => ?_
  exact (hθ.sideDet_pos_of_mem_openSide c hρ hn hij hx).ne'
    (sideDet_eq_zero_of_mem_line (mem_segment_iff_wbtw.mp hy).mem_affineSpan)

end TerminalRefinement.Ordered

namespace SaturatedPrice.AuxiliaryDevelopment

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k l : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {a b c : Fin (n + 2)}

def InteriorMarks (D : AuxiliaryDevelopment n) (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop :=
  ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j →
    p r.castSucc.succ ∈ openSegment ℝ (D.separator r).L (D.separator r).U

theorem Journey.interiorMarks_iff (h : D.Journey i j p) :
    D.InteriorMarks i j p ↔ ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j →
      p r.castSucc.succ ≠ (D.separator r).L ∧ p r.castSucc.succ ≠ (D.separator r).U := by
  constructor
  · intro ho r hi hj
    have hz := ho r hi hj
    rw [openSegment_eq_image_lineMap] at hz
    exact (sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hz, (D.separator r).ne⟩).2
  · intro hn r hi hj
    exact h.mem_openSeparator_of_ne hi hj (hn r hi hj).1 (hn r hi hj).2

namespace InteriorMarks

variable (ho : D.InteriorMarks i j p)
include ho

theorem mem_open_entry (hi : i < k) (hj : k ≤ j) :
    p k.castSucc ∈ openSegment ℝ ((D.cell k).vertex (D.cell k).entry)
      ((D.cell k).vertex ((D.cell k).entry + 1)) := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · exact (hi.not_ge (Fin.zero_le _)).elim
  rw [(D.entry_endpoints r).1, (D.entry_endpoints r).2, openSegment_symm]
  exact ho r (Fin.le_castSucc_iff.mpr hi) hj

theorem mem_open_exit (hi : i ≤ k) (hj : k < j) :
    p k.succ ∈ openSegment ℝ ((D.cell k).vertex (D.cell k).exit)
      ((D.cell k).vertex ((D.cell k).exit + 1)) := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · rw [(D.exit_endpoints r).1, (D.exit_endpoints r).2]
    exact ho r hi (Fin.castSucc_lt_iff_succ_le.mp hj)
  · exact (hj.not_ge j.le_last).elim

theorem piece_pos (hi : i < k) (hj : k < j) : 0 < dist (p k.castSucc) (p k.succ) := by
  have hd := (D.cell k).ordered.openSide_disjoint_side (D.cell k).center (D.cell k).radius_pos
    (D.cell k).size (D.cell k).entry_ne_exit
  refine dist_pos.mpr fun he => ?_
  have hx := ho.mem_open_entry hi hj.le
  rw [he] at hx
  exact Set.disjoint_left.mp hd hx (openSegment_subset_segment ℝ _ _ (ho.mem_open_exit hi.le hj))

end InteriorMarks

namespace ShortestJourney

variable (h : D.ShortestJourney i j p) (ho : D.InteriorMarks i j p)
include h ho

theorem wbtw_piece (hi : i ≤ k) (hj : k ≤ j) :
    Wbtw ℝ (p i.castSucc) (p k.castSucc) (p k.succ) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl := hi.antisymm (Fin.zero_le _)
    exact wbtw_self_left _ _ _
  | succ r ih =>
    rcases hi.eq_or_lt with rfl | hlt
    · exact wbtw_self_left _ _ _
    have hr := Fin.le_castSucc_iff.mpr hlt
    have hb := h.wbtw_of_openSegment hr hj (ho r hr hj)
    rcases hr.eq_or_lt with he | hmid
    · rw [he]
      exact hb
    have hrj := r.castSucc_lt_succ.trans_le hj
    exact (ih hr hrj.le).trans_expand_right hb (dist_pos.mp (ho.piece_pos hmid hrj))

theorem wbtw_from_start (ha : i.castSucc ≤ a) (hab : a ≤ b) (hb : b ≤ j.succ) :
    Wbtw ℝ (p i.castSucc) (p a) (p b) := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := hab.antisymm (Fin.zero_le _)
    exact wbtw_self_right _ _ _
  | succ k ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact wbtw_self_right _ _ _
    have hak := Fin.le_castSucc_iff.mpr hlt
    have hk := Fin.castSucc_le_castSucc_iff.mp (ha.trans hak)
    exact (h.wbtw_piece ho hk (Fin.succ_le_succ_iff.mp hb)).trans_left
      (ih hak (k.castSucc_le_succ.trans hb))

theorem wbtw_of_le (ha : i.castSucc ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ j.succ) :
    Wbtw ℝ (p a) (p b) (p c) :=
  (h.wbtw_from_start ho (ha.trans hab) hbc hc).trans_left_right
    (h.wbtw_from_start ho ha hab (hbc.trans hc))

theorem journeyLength_subblock_eq_dist (hik : i ≤ k) (hkl : k ≤ l) (hlj : l ≤ j) :
    journeyLength k l p = dist (p k.castSucc) (p l.succ) := by
  have ht := Fin.sum_Icc_sub hkl (fun a => dist (p k.castSucc) (p a))
  rw [_root_.dist_self, sub_zero] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hkm, hml⟩ := Finset.mem_Icc.mp hm
  have hb := h.wbtw_of_le ho (Fin.castSucc_le_castSucc_iff.mpr hik)
    (Fin.castSucc_le_castSucc_iff.mpr hkm) m.castSucc_le_succ
    (Fin.succ_le_succ_iff.mpr (hml.trans hlj))
  rw [← hb.dist_add_dist, add_sub_cancel_left]

theorem journeyLength_eq_dist :
    journeyLength i j p = dist (p i.castSucc) (p j.succ) :=
  h.journeyLength_subblock_eq_dist ho le_rfl h.le le_rfl

end ShortestJourney

def journeyFraction (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) (a : Fin (n + 2)) : ℝ :=
  dist (p i.castSucc) (p a) / dist (p i.castSucc) (p j.succ)

namespace ShortestJourney

variable (h : D.ShortestJourney i j p) (ho : D.InteriorMarks i j p)
include h ho

theorem journeyFraction_spec (ha : a ∈ Icc i.castSucc j.succ) :
    journeyFraction i j p a ∈ Icc (0 : ℝ) 1 ∧
      lineMap (p i.castSucc) (p j.succ) (journeyFraction i j p a) = p a := by
  have hb := h.wbtw_from_start ho ha.1 ha.2 le_rfl
  by_cases he : p i.castSucc = p j.succ
  · rw [he, wbtw_self_iff] at hb
    simp [journeyFraction, he, hb]
  obtain ⟨t, ht, ht'⟩ := hb
  have hf : journeyFraction i j p a = t := by
    rw [journeyFraction, ← ht', dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1,
      mul_div_cancel_right₀ _ (dist_pos.mpr he).ne']
  rw [hf]
  exact ⟨ht, ht'⟩

theorem monotoneOn_journeyFraction :
    MonotoneOn (journeyFraction i j p) (Icc i.castSucc j.succ) := by
  intro a ha b hb hab
  have he := (h.wbtw_from_start ho ha.1 hab hb.2).dist_add_dist
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right dist_nonneg).trans_eq he) dist_nonneg

theorem journeyFraction_lt_iff (ha : i.castSucc ≤ a) (hab : a ≤ b) (hb : b ≤ j.succ) :
    journeyFraction i j p a < journeyFraction i j p b ↔ p a ≠ p b := by
  have ha' : a ∈ Icc i.castSucc j.succ := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc i.castSucc j.succ := ⟨ha.trans hab, hb⟩
  rw [(h.monotoneOn_journeyFraction ho ha' hb' hab).lt_iff_ne]
  refine not_congr ⟨fun he => ?_, fun he => ?_⟩
  · rw [← (h.journeyFraction_spec ho ha').2, ← (h.journeyFraction_spec ho hb').2, he]
  · rw [journeyFraction, journeyFraction, he]

end ShortestJourney

end SaturatedPrice.AuxiliaryDevelopment

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem vertex_mem_segment_iff (k : C.Vertex) {X Y : ℂ} (hx : X ∈ C.hull) (hy : Y ∈ C.hull) :
    C.vertex k ∈ segment ℝ X Y ↔ C.vertex k = X ∨ C.vertex k = Y := by
  constructor
  · intro hm
    by_contra he
    have hs : Sbtw ℝ X (C.vertex k) Y := ⟨mem_segment_iff_wbtw.mp hm, not_or.mp he⟩
    have hle := max_le (Metric.mem_closedBall.mp (C.hull_subset_closedBall hx))
      (Metric.mem_closedBall.mp (C.hull_subset_closedBall hy))
    exact ((hs.dist_lt_max_dist C.center).trans_le hle).ne (C.dist_vertex_center k)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

theorem vertex_notMem_openSide (k s : C.Vertex) :
    C.vertex k ∉ openSegment ℝ (C.vertex s) (C.vertex (s + 1)) := by
  rw [openSegment_eq_image_lineMap]
  intro hk
  have hs := sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hk, C.side_endpoints_ne s⟩
  exact (not_or.mpr hs.2) ((C.vertex_mem_segment_iff k (C.vertex_mem _) (C.vertex_mem _)).mp
    hs.wbtw.mem_segment)

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} {C : ℝ}

theorem injOn_develop_cell (D : AuxiliaryDevelopment n) (i : Fin (n + 1)) :
    InjOn D.develop (range (D.vertexMap i)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
  rw [D.develop_vertexMap, D.develop_vertexMap] at he
  rw [(D.cell i).vertex_injective he]

theorem existsUnique_contact_vertex (D : AuxiliaryDevelopment n) {Z : ℂ}
    (hz : Z = (D.separator r).L ∨ Z = (D.separator r).U) :
    ∃! v, v ∈ range (D.vertexMap r.castSucc) ∩ range (D.vertexMap r.succ) ∧
      Z = D.develop v := by
  obtain ⟨v, hv, he⟩ : ∃ v ∈ range (D.vertexMap r.castSucc) ∩ range (D.vertexMap r.succ),
      Z = D.develop v := by
    rw [D.inter_adjacent]
    rcases hz with hl | hu
    · exact ⟨_, Sym2.mem_mk_left _ _, hl.trans (D.develop_joinLower r).symm⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, hu.trans (D.develop_joinUpper r).symm⟩
  exact ⟨v, ⟨hv, he⟩, fun w hw => D.injOn_develop_cell _ hw.1.1 hv.1 (hw.2.symm.trans he)⟩

structure ShortestCornerJourney (D : AuxiliaryDevelopment n) (i j : Fin (n + 1))
    (p : Fin (n + 2) → ℂ) (x y : D.boundary.Vertex) : Prop extends D.ShortestJourney i j p where
  start_incident : x ∈ range (D.vertexMap i)
  end_incident : y ∈ range (D.vertexMap j)
  start_eq : p i.castSucc = D.develop x
  end_eq : p j.succ = D.develop y

theorem exists_shortestCorner_split_of_endpoint (D : AuxiliaryDevelopment n)
    (hp : p ∈ D.fullJourneys)
    (hv : p r.castSucc.succ = (D.separator r).L ∨ p r.castSucc.succ = (D.separator r).U) :
    ∃ v ∈ D.boundary.joiningSide r, p r.castSucc.succ = D.develop v ∧
      ∃ q s, D.ShortestCornerJourney 0 r.castSucc q D.boundary.source v ∧
        D.ShortestCornerJourney r.succ (Fin.last n) s v D.boundary.target ∧
        journeyLength 0 r.castSucc q + journeyLength r.succ (Fin.last n) s ≤
          journeyLength 0 (Fin.last n) p := by
  obtain ⟨v, hmem, he, q, s, hq, hs, h₀, h₁, h₂, h₃, hle⟩ :=
    D.exists_shortest_split_of_endpoint hp hv
  have hi : v ∈ range (D.vertexMap r.castSucc) ∩ range (D.vertexMap r.succ) := by
    rw [D.inter_adjacent]
    exact hmem
  exact ⟨v, hmem, he, q, s,
    ⟨hq, ⟨_, D.vertexMap_source⟩, hi.1, h₀.trans D.develop_source.symm, h₁⟩,
    ⟨hs, hi.2, ⟨_, D.vertexMap_target⟩, h₂, h₃.trans D.develop_target.symm⟩, hle⟩

namespace ShortestCornerJourney

variable (h : D.ShortestCornerJourney i j p x y)
include h

theorem split_of_endpoint (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (hv : p r.castSucc.succ = (D.separator r).L ∨ p r.castSucc.succ = (D.separator r).U) :
    ∃ v ∈ D.boundary.joiningSide r, D.ShortestCornerJourney i r.castSucc p x v ∧
      D.ShortestCornerJourney r.succ j p v y ∧
      journeyLength i j p = journeyLength i r.castSucc p + journeyLength r.succ j p := by
  obtain ⟨v, ⟨hm, he⟩, _⟩ := D.existsUnique_contact_vertex hv
  have hl := h.toShortestJourney.restrict le_rfl hi (r.castSucc_le_succ.trans hj)
  have hr := h.toShortestJourney.restrict (hi.trans r.castSucc_le_succ) hj le_rfl
  exact ⟨v, D.mem_joiningSide_of_mem_ranges r.castSucc_lt_succ hm.1 hm.2,
    ⟨hl, h.start_incident, hm.1, h.start_eq, he⟩,
    ⟨hr, hm.2, h.end_incident, he, h.end_eq⟩, journeyLength_split hi hj p⟩

theorem d_H_le_of_interiorMarks
    (bound : ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → ∀ ⦃u v : D.boundary.Vertex⦄,
      D.ShortestCornerJourney k l p u v → D.InteriorMarks k l p →
        D.boundary.d_H D.develop u v ≤ C * journeyLength k l p) :
    D.boundary.d_H D.develop x y ≤ C * journeyLength i j p := by
  suffices aux : ∀ m : ℕ, ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → l.val - k.val = m →
      ∀ ⦃u v : D.boundary.Vertex⦄, D.ShortestCornerJourney k l p u v →
        D.boundary.d_H D.develop u v ≤ C * journeyLength k l p from
    aux _ le_rfl le_rfl rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k l hik hlj hm u v g
    by_cases ho : D.InteriorMarks k l p
    · exact bound hik hlj g ho
    rw [g.toJourney.interiorMarks_iff] at ho
    simp only [not_forall, not_and_or, ne_eq, not_not] at ho
    obtain ⟨r, hk, hl, hv⟩ := ho
    obtain ⟨w, _, gl, gr, he⟩ := g.split_of_endpoint hk hl hv
    have hlt := r.castSucc_lt_succ
    rw [he, mul_add]
    refine (D.boundary.d_H_triangle D.develop u w v).trans (add_le_add ?_ ?_)
    · exact ih _ (show r.castSucc.val - k.val < m by omega)
        hik (hlt.le.trans (hl.trans hlj)) rfl gl
    · exact ih _ (show l.val - r.succ.val < m by omega)
        ((hik.trans hk).trans hlt.le) hlj rfl gr

variable (ho : D.InteriorMarks i j p)
include ho

theorem piece_pos_of_lt (hlt : i < j) (hk : k ∈ Icc i j) :
    0 < dist (p k.castSucc) (p k.succ) := by
  rcases hk.1.eq_or_lt with rfl | hi
  · obtain ⟨a, ha⟩ := h.start_incident
    have he := h.start_eq
    rw [← ha, D.develop_vertexMap] at he
    refine dist_pos.mpr fun hz => ?_
    have hm := ho.mem_open_exit le_rfl hlt
    rw [← hz, he] at hm
    exact (D.cell i).vertex_notMem_openSide _ _ hm
  rcases hk.2.eq_or_lt with rfl | hj
  · obtain ⟨b, hb⟩ := h.end_incident
    have he := h.end_eq
    rw [← hb, D.develop_vertexMap] at he
    refine dist_pos.mpr fun hz => ?_
    have hm := ho.mem_open_entry hlt le_rfl
    rw [hz, he] at hm
    exact (D.cell k).vertex_notMem_openSide _ _ hm
  exact ho.piece_pos hi hj

theorem endpoints_eq_iff : p i.castSucc = p j.succ ↔ i = j ∧ x = y := by
  constructor
  · intro he
    rcases h.le.eq_or_lt with rfl | hlt
    · exact ⟨rfl, D.injOn_develop_cell i h.start_incident h.end_incident
        (h.start_eq.symm.trans (he.trans h.end_eq))⟩
    have hz := (h.toShortestJourney.journeyLength_eq_dist ho).trans (dist_eq_zero.mpr he)
    have hi : i ∈ Icc i j := ⟨le_rfl, h.le⟩
    exact (dist_pos.mp (h.piece_pos_of_lt ho hlt hi) (journeyLength_eq_zero_iff.mp hz i hi)).elim
  · rintro ⟨rfl, rfl⟩
    exact h.start_eq.trans h.end_eq.symm

theorem piece_pos (hne : p i.castSucc ≠ p j.succ) (hk : k ∈ Icc i j) :
    0 < dist (p k.castSucc) (p k.succ) := by
  rcases h.le.eq_or_lt with rfl | hlt
  · obtain rfl := hk.1.antisymm hk.2
    exact dist_pos.mpr hne
  exact h.piece_pos_of_lt ho hlt hk

theorem strictMonoOn_journeyFraction (hne : p i.castSucc ≠ p j.succ) :
    StrictMonoOn (journeyFraction i j p) (Icc i.castSucc j.succ) := by
  intro a ha b hb hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨k, rfl⟩ | rfl
  · have hkb := Fin.castSucc_lt_iff_succ_le.mp hab
    have hj := hkb.trans hb.2
    have hk : k ∈ Icc i j :=
      ⟨Fin.castSucc_le_castSucc_iff.mp ha.1, Fin.succ_le_succ_iff.mp hj⟩
    have hstep := (h.toShortestJourney.journeyFraction_lt_iff ho ha.1
      k.castSucc_le_succ hj).mpr (dist_pos.mp (h.piece_pos ho hne hk))
    exact hstep.trans_le (h.toShortestJourney.monotoneOn_journeyFraction ho
      ⟨ha.1.trans k.castSucc_le_succ, hj⟩ hb hkb)
  · exact (hab.not_ge b.le_last).elim

theorem journeyFraction_mem_Ioo (hne : p i.castSucc ≠ p j.succ)
    {a : Fin (n + 2)} (ha : a ∈ Ioo i.castSucc j.succ) :
    journeyFraction i j p a ∈ Ioo (0 : ℝ) 1 := by
  have hs := h.strictMonoOn_journeyFraction ho hne
  have hab := (Fin.castSucc_lt_succ_iff.mpr h.le).le
  have hl := hs (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ha) ha.1
  have hr := hs (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr hab) ha.2
  simpa only [journeyFraction, _root_.dist_self, zero_div, div_self (dist_pos.mpr hne).ne', mem_Ioo]
    using And.intro hl hr

omit ho in
theorem d_H_le_of_nonconstant_portions
    (bound : ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → ∀ ⦃u v : D.boundary.Vertex⦄,
      D.ShortestCornerJourney k l p u v → D.InteriorMarks k l p → p k.castSucc ≠ p l.succ →
        D.boundary.d_H D.develop u v ≤ C * dist (p k.castSucc) (p l.succ)) :
    D.boundary.d_H D.develop x y ≤ C * journeyLength i j p := by
  apply h.d_H_le_of_interiorMarks
  intro k l hik hlj u v g hm
  rw [g.toShortestJourney.journeyLength_eq_dist hm]
  by_cases he : p k.castSucc = p l.succ
  · rw [((g.endpoints_eq_iff hm).mp he).2, D.boundary.d_H_self, he, _root_.dist_self, mul_zero]
  exact bound hik hlj g hm he

end ShortestCornerJourney

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set AffineMap TerminalRefinement

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex}

theorem ShortestJourney.transitDet_sub (h : D.ShortestJourney i j p)
    (ho : D.InteriorMarks i j p) {a b : Fin (n + 2)}
    (ha : a ∈ Icc i.castSucc j.succ) (hb : b ∈ Icc i.castSucc j.succ) (V : ℂ) :
    transitDet (p b - p a) V =
      (journeyFraction i j p b - journeyFraction i j p a) *
        transitDet (p j.succ - p i.castSucc) V := by
  rw [← (h.journeyFraction_spec ho hb).2, ← (h.journeyFraction_spec ho ha).2,
    lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul]
  simp only [transitDet, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_assoc, mul_sub]

theorem ShortestJourney.neighbors_along_of_parallel (h : D.ShortestJourney i j p)
    (ho : D.InteriorMarks i j p) (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (ht : transitDet (p j.succ - p i.castSucc) ((D.separator r).U - (D.separator r).L) = 0) :
    segment ℝ (p r.castSucc.castSucc) (p r.succ.succ) ⊆
      segment ℝ (D.separator r).L (D.separator r).U := by
  have hp := h.restrict hi r.castSucc_le_succ hj
  have hl := Fin.castSucc_le_castSucc_iff.mpr hi
  have hr := Fin.succ_le_succ_iff.mpr hj
  have hm := (Fin.castSucc_lt_succ_iff.mpr r.castSucc_le_succ).le
  rw [D.segment_subset_separator_iff r hp.start_mem hp.end_mem,
    h.transitDet_sub ho ⟨hl, hm.trans hr⟩ ⟨hl.trans hm, hr⟩, ht, mul_zero]

theorem InteriorMarks.end_cells_of_along (ho : D.InteriorMarks i j p)
    (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (hs : segment ℝ (p r.castSucc.castSucc) (p r.succ.succ) ⊆
      segment ℝ (D.separator r).L (D.separator r).U) :
    i = r.castSucc ∧ j = r.succ := by
  constructor
  · refine hi.eq_or_lt.resolve_right fun hlt => ?_
    have hx := hs (left_mem_segment ℝ _ _)
    rw [← (D.exit_endpoints r).1, ← (D.exit_endpoints r).2] at hx
    let A := D.cell r.castSucc
    exact Set.disjoint_left.mp
      (A.ordered.openSide_disjoint_side A.center A.radius_pos A.size A.entry_ne_exit)
      (ho.mem_open_entry hlt (r.castSucc_le_succ.trans hj)) hx
  · symm
    refine hj.eq_or_lt.resolve_right fun hlt => ?_
    have hy := hs (right_mem_segment ℝ _ _)
    rw [segment_symm, ← (D.entry_endpoints r).1, ← (D.entry_endpoints r).2] at hy
    let B := D.cell r.succ
    exact Set.disjoint_left.mp
      (B.ordered.openSide_disjoint_side B.center B.radius_pos B.size B.entry_ne_exit.symm)
      (ho.mem_open_exit (hi.trans r.castSucc_le_succ) hlt) hy

theorem mem_sideMap_iff (hx : x ∈ range (D.vertexMap k)) (a : (D.cell k).Vertex) :
    x ∈ D.sideMap k a ↔
      D.develop x ∈ segment ℝ ((D.cell k).vertex a) ((D.cell k).vertex (a + 1)) := by
  obtain ⟨b, rfl⟩ := hx
  rw [sideMap, Sym2.mem_iff, D.develop_vertexMap,
    (D.cell k).vertex_mem_segment_iff b ((D.cell k).vertex_mem _) ((D.cell k).vertex_mem _)]
  simp only [(D.vertexMap_injective k).eq_iff, (D.cell k).vertex_injective.eq_iff]

namespace ShortestCornerJourney

variable (h : D.ShortestCornerJourney i j p x y)
include h

theorem segment_eq_of_joiningSide (he : s(x, y) = D.boundary.joiningSide r) :
    segment ℝ (p i.castSucc) (p j.succ) = segment ℝ (D.separator r).L (D.separator r).U := by
  rw [h.start_eq, h.end_eq, segment_eq_of_pair D.develop he,
    D.develop_joinLower, D.develop_joinUpper]

variable (ho : D.InteriorMarks i j p)
include ho

theorem d_H_eq_journeyLength_of_joiningSide (he : s(x, y) = D.boundary.joiningSide r) :
    D.boundary.d_H D.develop x y = journeyLength i j p := by
  have hadj := (D.boundary.adj_iff x y).mpr (he ▸ D.boundary.joiningSide_mem_edges r)
  rw [D.boundary.d_H_eq_dist_of_adj D.develop hadj, h.toShortestJourney.journeyLength_eq_dist ho,
    h.start_eq, h.end_eq]

variable (hne : p i.castSucc ≠ p j.succ)
include hne

theorem tangency_iff (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    transitDet (p j.succ - p i.castSucc) ((D.separator r).U - (D.separator r).L) = 0 ↔
      i = r.castSucc ∧ j = r.succ ∧ s(x, y) = D.boundary.joiningSide r := by
  constructor
  · intro ht
    have hs := h.toShortestJourney.neighbors_along_of_parallel ho hi hj ht
    obtain ⟨rfl, rfl⟩ := ho.end_cells_of_along hi hj hs
    have hxy : x ≠ y := fun e =>
      hne (h.start_eq.trans ((congrArg D.develop e).trans h.end_eq.symm))
    refine ⟨rfl, rfl, ((Sym2.mem_and_mem_iff hxy).mp ⟨?_, ?_⟩).symm⟩
    · rw [← D.sideMap_exit, mem_sideMap_iff h.start_incident, (D.exit_endpoints r).1,
        (D.exit_endpoints r).2, ← h.start_eq]
      exact hs (left_mem_segment ℝ _ _)
    · rw [← D.sideMap_entry, mem_sideMap_iff h.end_incident, (D.entry_endpoints r).1,
        (D.entry_endpoints r).2, segment_symm, ← h.end_eq]
      exact hs (right_mem_segment ℝ _ _)
  · rintro ⟨rfl, rfl, he⟩
    exact (D.segment_subset_separator_iff r h.start_mem h.end_mem).mp
      (h.segment_eq_of_joiningSide he).subset

end ShortestCornerJourney

def TransverseMarks (D : AuxiliaryDevelopment n) (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop :=
  ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j →
    TransverseCrossing (p i.castSucc) (p j.succ) (D.separator r).L (D.separator r).U
      (journeyFraction i j p r.castSucc.succ)

namespace ShortestCornerJourney

variable (h : D.ShortestCornerJourney i j p x y) (ho : D.InteriorMarks i j p)
  (hne : p i.castSucc ≠ p j.succ)
include h ho hne

theorem transverseCrossing_iff (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    TransverseCrossing (p i.castSucc) (p j.succ) (D.separator r).L (D.separator r).U
      (journeyFraction i j p r.castSucc.succ) ↔
      ¬ (i = r.castSucc ∧ j = r.succ ∧ s(x, y) = D.boundary.joiningSide r) := by
  rw [← h.tangency_iff ho hne hi hj]
  have ha := internal_cut_mem hi hj
  refine ⟨fun hc => hc.transverse, fun hd => ⟨h.journeyFraction_mem_Ioo ho hne ha, ?_, hd⟩⟩
  rw [(h.toShortestJourney.journeyFraction_spec ho (Ioo_subset_Icc_self ha)).2]
  exact ho r hi hj

theorem tangency_or_transverse :
    (∃ r : Fin n, i = r.castSucc ∧ j = r.succ ∧ s(x, y) = D.boundary.joiningSide r ∧
      segment ℝ (p i.castSucc) (p j.succ) = segment ℝ (D.separator r).L (D.separator r).U ∧
      D.boundary.d_H D.develop x y = journeyLength i j p) ∨
    (StrictMonoOn (journeyFraction i j p) (Icc i.castSucc j.succ) ∧ D.TransverseMarks i j p) := by
  by_cases ht : D.TransverseMarks i j p
  · exact Or.inr ⟨h.strictMonoOn_journeyFraction ho hne, ht⟩
  simp only [TransverseMarks, not_forall] at ht
  obtain ⟨r, hi, hj, hc⟩ := ht
  rw [h.transverseCrossing_iff ho hne hi hj, not_not] at hc
  obtain ⟨hl, hr, he⟩ := hc
  exact Or.inl ⟨r, hl, hr, he, h.segment_eq_of_joiningSide he,
    h.d_H_eq_journeyLength_of_joiningSide ho he⟩

omit ho hne in
theorem d_H_le_of_transverse_portions {C : ℝ} (hC : 1 ≤ C)
    (bound : ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → ∀ ⦃u v : D.boundary.Vertex⦄,
      D.ShortestCornerJourney k l p u v → D.InteriorMarks k l p → p k.castSucc ≠ p l.succ →
        D.TransverseMarks k l p →
          D.boundary.d_H D.develop u v ≤ C * dist (p k.castSucc) (p l.succ)) :
    D.boundary.d_H D.develop x y ≤ C * journeyLength i j p := by
  apply h.d_H_le_of_nonconstant_portions
  intro k l hik hlj u v g hm hn
  rcases g.tangency_or_transverse hm hn with ⟨_, _, _, _, _, hd⟩ | ⟨_, ht⟩
  · rw [hd, g.toShortestJourney.journeyLength_eq_dist hm]
    exact le_mul_of_one_le_left dist_nonneg hC
  · exact bound hik hlj g hm hn ht

end ShortestCornerJourney

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set TerminalRefinement SegmentNormalization

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex}

structure TransversePortion (D : AuxiliaryDevelopment n) (i j : Fin (n + 1))
    (p : Fin (n + 2) → ℂ) (x y : D.boundary.Vertex) : Prop
    extends D.ShortestCornerJourney i j p x y where
  interiorMarks : D.InteriorMarks i j p
  ne : p i.castSucc ≠ p j.succ
  transverse : D.TransverseMarks i j p

namespace TransversePortion

variable (P : D.TransversePortion i j p x y)

def cut (a : Fin (n + 2)) : Option Separator :=
  if ha : a ∈ Ioo i.castSucc j.succ then
    have hl : i.val < a.val := ha.1
    have hr : a.val < j.val + 1 := ha.2
    let r : Fin n := ⟨a.val - 1, by omega⟩
    some (P.transverse r (by simp only [Fin.le_def, Fin.val_castSucc, r]; omega)
      (by simp only [Fin.le_def, Fin.val_succ, r]; omega)).separator
  else none

theorem cut_none_iff (a : Fin (n + 2)) :
    P.cut a = none ↔ a ∉ Ioo i.castSucc j.succ := by
  unfold cut
  split <;> simp [*]

@[simp] theorem cut_start : P.cut i.castSucc = none := by simp [P.cut_none_iff]

@[simp] theorem cut_end : P.cut j.succ = none := by simp [P.cut_none_iff]

theorem cut_internal (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    P.cut r.castSucc.succ = some (P.transverse r hi hj).separator := by
  rw [cut, dif_pos (internal_cut_mem hi hj)]

theorem entry_u (hk : k ∈ Icc i j) :
    (P.cut k.castSucc).elim 0 Separator.u = journeyFraction i j p k.castSucc := by
  rcases hk.1.eq_or_lt with rfl | hi
  · simp [journeyFraction]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · exact (hi.not_ge (Fin.zero_le _)).elim
  rw [← Fin.succ_castSucc, P.cut_internal (Fin.le_castSucc_iff.mpr hi) hk.2,
    Option.elim_some, TransverseCrossing.separator_u]

theorem exit_u (hk : k ∈ Icc i j) :
    (P.cut k.succ).elim 1 Separator.u = journeyFraction i j p k.succ := by
  rcases hk.2.eq_or_lt with rfl | hj
  · simp [journeyFraction, (dist_pos.mpr P.ne).ne']
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · rw [P.cut_internal hk.1 (Fin.castSucc_lt_iff_succ_le.mp hj),
      Option.elim_some, TransverseCrossing.separator_u]
  · exact (hj.not_ge j.le_last).elim

theorem cut_lt (hk : k ∈ Icc i j) :
    (P.cut k.castSucc).elim 0 Separator.u < (P.cut k.succ).elim 1 Separator.u := by
  rw [P.entry_u hk, P.exit_u hk]
  have hl := Fin.castSucc_le_castSucc_iff.mpr hk.1
  have hr := Fin.succ_le_succ_iff.mpr hk.2
  exact P.toShortestCornerJourney.strictMonoOn_journeyFraction P.interiorMarks P.ne
    ⟨hl, k.castSucc_le_succ.trans hr⟩ ⟨hl.trans k.castSucc_le_succ, hr⟩ k.castSucc_lt_succ

def entry (k : Fin (n + 1)) : (D.cell k).Vertex :=
  if h : k = i then
    (show ∃ a, D.vertexMap k a = x by rw [h]; exact P.start_incident).choose
  else (D.cell k).entry

def exit (k : Fin (n + 1)) : (D.cell k).Vertex :=
  if h : k = j then
    (show ∃ a, D.vertexMap k a = y by rw [h]; exact P.end_incident).choose
  else (D.cell k).exit

@[simp] theorem vertexMap_entry : D.vertexMap i (P.entry i) = x := by
  rw [entry, dif_pos rfl]
  exact (mem_range.mp P.start_incident).choose_spec

@[simp] theorem vertexMap_exit : D.vertexMap j (P.exit j) = y := by
  rw [exit, dif_pos rfl]
  exact (mem_range.mp P.end_incident).choose_spec

theorem entry_of_lt (hi : i < k) : P.entry k = (D.cell k).entry := dif_neg hi.ne'

theorem exit_of_lt (hj : k < j) : P.exit k = (D.cell k).exit := dif_neg hj.ne


theorem entryAt (hk : k ∈ Icc i j) :
    (P.cut k.castSucc).elim (toUnit (p i.castSucc) (p j.succ) ((D.cell k).vertex (P.entry k)) = 0)
      (fun d => d.IsSide (toUnit (p i.castSucc) (p j.succ) (D.cell k).center) ((D.cell k).radius / dist (p i.castSucc) (p j.succ))
        (lifts (p i.castSucc) (p j.succ) (D.cell k).θ) (P.entry k)) := by
  rcases hk.1.eq_or_lt with rfl | hi
  · rw [P.cut_start, Option.elim_none, ← D.develop_vertexMap, P.vertexMap_entry,
      ← P.start_eq, toUnit_source]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · exact (hi.not_ge (Fin.zero_le _)).elim
  rw [show P.cut r.succ.castSucc = _ from P.cut_internal (Fin.le_castSucc_iff.mpr hi) hk.2,
    Option.elim_some, P.entry_of_lt hi, TransverseCrossing.separator_isSide_iff]
  exact Sym2.eq_iff.mpr (.inr (D.entry_endpoints r))

theorem exitAt (hk : k ∈ Icc i j) :
    (P.cut k.succ).elim (toUnit (p i.castSucc) (p j.succ) ((D.cell k).vertex (P.exit k)) = 1)
      (fun d => d.IsSide (toUnit (p i.castSucc) (p j.succ) (D.cell k).center) ((D.cell k).radius / dist (p i.castSucc) (p j.succ))
        (lifts (p i.castSucc) (p j.succ) (D.cell k).θ) (P.exit k)) := by
  rcases hk.2.eq_or_lt with rfl | hj
  · rw [P.cut_end, Option.elim_none, ← D.develop_vertexMap, P.vertexMap_exit,
      ← P.end_eq, toUnit_target P.ne]
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · rw [P.cut_internal hk.1 (Fin.castSucc_lt_iff_succ_le.mp hj), Option.elim_some,
      P.exit_of_lt hj, TransverseCrossing.separator_isSide_iff]
    exact Sym2.eq_iff.mpr (.inl (D.exit_endpoints r))
  · exact (hj.not_ge j.le_last).elim

def cell (hk : k ∈ Icc i j) : AuxiliaryCell (P.cut k.castSucc) (P.cut k.succ) where
  n := (D.cell k).n
  size := (D.cell k).size
  center := toUnit (p i.castSucc) (p j.succ) (D.cell k).center
  radius := (D.cell k).radius / dist (p i.castSucc) (p j.succ)
  radius_pos := SegmentNormalization.radius_pos P.ne (D.cell k).radius_pos
  θ := lifts (p i.castSucc) (p j.succ) (D.cell k).θ
  ordered := ordered_lifts (p i.castSucc) (p j.succ) (D.cell k).ordered
  entry := P.entry k
  exit := P.exit k
  entryAt := by
    simpa only [AuxiliaryCell.vertex, toUnit_circleMap, lifts] using P.entryAt hk
  exitAt := by
    simpa only [AuxiliaryCell.vertex, toUnit_circleMap, lifts] using P.exitAt hk
  lt := P.cut_lt hk

theorem cell_oppositeAngle (hk : k ∈ Icc i j) (a : (D.cell k).Vertex) :
    oppositeAngle (P.cell hk).θ a = oppositeAngle (D.cell k).θ a :=
  oppositeAngle_lifts (p i.castSucc) (p j.succ) _ a

theorem cell_sideBounds_iff (hk : k ∈ Icc i j) (f : (D.cell k).Vertex → ℝ) :
    SideBounds (P.cell hk).radius (P.cell hk).θ (fun a => f a / dist (p i.castSucc) (p j.succ)) ↔
      SideBounds (D.cell k).radius (D.cell k).θ f :=
  sideBounds_lifts_iff P.ne _ _ f

variable (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)

theorem cell_exitAngle :
    let C := P.cell (k := r.castSucc) ⟨hi, r.castSucc_le_succ.trans hj⟩
    oppositeAngle C.θ C.exit = D.exitAngle r :=
  (P.cell_oppositeAngle ⟨hi, r.castSucc_le_succ.trans hj⟩ (P.exit r.castSucc)).trans
    (congrArg (oppositeAngle _) (P.exit_of_lt (r.castSucc_lt_succ.trans_le hj)))

theorem cell_entryAngle :
    let C := P.cell (k := r.succ) ⟨hi.trans r.castSucc_le_succ, hj⟩
    oppositeAngle C.θ C.entry = D.entryAngle r :=
  (P.cell_oppositeAngle ⟨hi.trans r.castSucc_le_succ, hj⟩ (P.entry r.succ)).trans
    (congrArg (oppositeAngle _) (P.entry_of_lt (hi.trans_lt r.castSucc_lt_succ)))

end TransversePortion

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

open Real Set TerminalRefinement SegmentNormalization

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} (P : D.TransversePortion i j p x y)


def offset (t : ℕ) : Fin (((j.val - i.val)) + t) ↪o Fin (n + t) :=
  (Fin.natAddOrderEmb i.val).comp (Fin.castLEOrderEmb (by have := P.le; omega))

@[simp] theorem offset_val (t : ℕ) (k : Fin (((j.val - i.val)) + t)) :
    (P.offset t k).val = i.val + k.val := rfl

theorem mem_range_offset (t : ℕ) (k : Fin (n + t)) :
    k ∈ range (P.offset t) ↔ i.val ≤ k.val ∧ k.val < j.val + t := by
  have := P.le
  constructor
  · rintro ⟨a, rfl⟩
    rw [P.offset_val]
    omega
  · rintro ⟨hl, hr⟩
    exact ⟨⟨k.val - i.val, by omega⟩, Fin.ext (Nat.add_sub_of_le hl)⟩

abbrev cellIndex : Fin (((j.val - i.val)) + 1) ↪o Fin (n + 1) := P.offset 1

abbrev cutIndex : Fin (((j.val - i.val)) + 2) ↪o Fin (n + 2) := P.offset 2

abbrev separatorIndex : Fin ((j.val - i.val)) ↪o Fin n := P.offset 0

theorem range_cellIndex : range P.cellIndex = Icc i j := by
  ext k
  exact (P.mem_range_offset 1 k).trans (and_congr Iff.rfl Nat.lt_succ_iff)

theorem mem_range_separatorIndex (r : Fin n) :
    r ∈ range P.separatorIndex ↔ i ≤ r.castSucc ∧ r.succ ≤ j :=
  P.mem_range_offset 0 r

theorem cellIndex_mem (k : Fin (((j.val - i.val)) + 1)) : P.cellIndex k ∈ Icc i j := by
  rw [← P.range_cellIndex]
  exact mem_range_self k

theorem separatorIndex_mem (r : Fin ((j.val - i.val))) :
    i ≤ (P.separatorIndex r).castSucc ∧ (P.separatorIndex r).succ ≤ j :=
  (P.mem_range_separatorIndex _).mp (mem_range_self r)

@[simp] theorem cellIndex_zero : P.cellIndex 0 = i := rfl

@[simp] theorem cellIndex_last : P.cellIndex (Fin.last ((j.val - i.val))) = j :=
  Fin.ext (Nat.add_sub_of_le P.le)

@[simp] theorem cutIndex_zero : P.cutIndex 0 = i.castSucc := rfl

@[simp] theorem cutIndex_last : P.cutIndex (Fin.last (((j.val - i.val)) + 1)) = j.succ :=
  congrArg Fin.succ P.cellIndex_last

@[simp] theorem cutIndex_castSucc (k : Fin (((j.val - i.val)) + 1)) :
    P.cutIndex k.castSucc = (P.cellIndex k).castSucc := rfl

@[simp] theorem cutIndex_succ (k : Fin (((j.val - i.val)) + 1)) :
    P.cutIndex k.succ = (P.cellIndex k).succ := rfl

@[simp] theorem cellIndex_castSucc (r : Fin ((j.val - i.val))) :
    P.cellIndex r.castSucc = (P.separatorIndex r).castSucc := rfl

@[simp] theorem cellIndex_succ (r : Fin ((j.val - i.val))) :
    P.cellIndex r.succ = (P.separatorIndex r).succ := rfl

theorem cut_cutIndex_none_iff (a : Fin (((j.val - i.val)) + 2)) :
    P.cut (P.cutIndex a) = none ↔ a = 0 ∨ a = Fin.last _ := by
  rw [P.cut_none_iff, mem_Ioo, ← P.cutIndex_zero, ← P.cutIndex_last,
    P.cutIndex.lt_iff_lt, P.cutIndex.lt_iff_lt, Fin.pos_iff_ne_zero, Fin.lt_last_iff_ne_last]
  simp only [not_and_or, not_not]

def development : AuxiliaryDevelopment ((j.val - i.val)) where
  d a := P.cut (P.cutIndex a)
  none_iff := P.cut_cutIndex_none_iff
  cell k := P.cell (P.cellIndex_mem k)

theorem development_sideBounds_iff (k : Fin (((j.val - i.val)) + 1)) (f : (D.cell (P.cellIndex k)).Vertex → ℝ) :
    SideBounds (P.development.cell k).radius (P.development.cell k).θ (fun a => f a / dist (p i.castSucc) (p j.succ)) ↔
      SideBounds (D.cell (P.cellIndex k)).radius (D.cell (P.cellIndex k)).θ f :=
  P.cell_sideBounds_iff (P.cellIndex_mem k) f

theorem original_source :
    D.vertexMap (P.cellIndex 0) (P.development.cell 0).entry = x := P.vertexMap_entry

theorem original_target :
    D.vertexMap (P.cellIndex (Fin.last ((j.val - i.val)))) (P.development.cell (Fin.last ((j.val - i.val)))).exit = y := by
  change D.vertexMap (P.cellIndex (Fin.last ((j.val - i.val)))) (P.exit (P.cellIndex (Fin.last ((j.val - i.val))))) = y
  rw [P.cellIndex_last, P.vertexMap_exit]

theorem exit_internal (r : Fin ((j.val - i.val))) :
    (P.development.cell r.castSucc).exit = (D.cell (P.separatorIndex r).castSucc).exit :=
  P.exit_of_lt ((P.separatorIndex r).castSucc_lt_succ.trans_le (P.separatorIndex_mem r).2)

theorem entry_internal (r : Fin ((j.val - i.val))) :
    (P.development.cell r.succ).entry = (D.cell (P.separatorIndex r).succ).entry :=
  P.entry_of_lt ((P.separatorIndex_mem r).1.trans_lt (P.separatorIndex r).castSucc_lt_succ)

theorem development_exitAngle (r : Fin ((j.val - i.val))) :
    P.development.exitAngle r = D.exitAngle (P.separatorIndex r) :=
  P.cell_exitAngle (P.separatorIndex_mem r).1 (P.separatorIndex_mem r).2

theorem development_entryAngle (r : Fin ((j.val - i.val))) :
    P.development.entryAngle r = D.entryAngle (P.separatorIndex r) :=
  P.cell_entryAngle (P.separatorIndex_mem r).1 (P.separatorIndex_mem r).2

theorem strictlyLegal_iff :
    P.development.StrictlyLegal ↔
      ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j → D.exitAngle r + D.entryAngle r < π := by
  simp only [StrictlyLegal, P.development_exitAngle, P.development_entryAngle]
  constructor
  · intro h r hi hj
    obtain ⟨q, rfl⟩ := (P.mem_range_separatorIndex r).mpr ⟨hi, hj⟩
    exact h q
  · exact fun h r => h _ (P.separatorIndex_mem r).1 (P.separatorIndex_mem r).2

theorem strictlyLegal (h : D.StrictlyLegal) : P.development.StrictlyLegal :=
  P.strictlyLegal_iff.mpr fun r _ _ => h r

def test (h : D.StrictlyLegal) : AuxiliaryTest ((j.val - i.val)) := ⟨P.development, P.strictlyLegal h⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

open Set SimpleGraph TerminalRefinement SegmentNormalization

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} (P : D.TransversePortion i j p x y)


private theorem vertexMap_eq_succ_iff (E : AuxiliaryDevelopment n)
    {k : Fin (n + 1)} {r : Fin n} (hlt : k < r.succ)
    (a : (E.cell k).Vertex) (b : (E.cell r.succ).Vertex) :
    E.vertexMap k a = E.vertexMap r.succ b ↔
      (b = (E.cell r.succ).entry ∧
        E.vertexMap k a = E.vertexMap r.castSucc ((E.cell r.castSucc).exit + 1)) ∨
      (b = (E.cell r.succ).entry + 1 ∧
        E.vertexMap k a = E.vertexMap r.castSucc (E.cell r.castSucc).exit) := by
  have hu := (E.vertexMap_entry_endpoints r).1.trans (E.vertexMap_exit_endpoints r).2.symm
  have hl := (E.vertexMap_entry_endpoints r).2.trans (E.vertexMap_exit_endpoints r).1.symm
  constructor
  · intro h
    rcases (E.vertexMap_mem_previous_iff r b).mp (mem_iUnion₂_of_mem hlt ⟨a, h⟩) with rfl | rfl
    · exact .inl ⟨rfl, h.trans hu⟩
    · exact .inr ⟨rfl, h.trans hl⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h.trans hu.symm
    · exact h.trans hl.symm

private theorem vertexMap_eq_iff_of_le {k l : Fin (((j.val - i.val)) + 1)} (hkl : k ≤ l)
    (a : (P.development.cell k).Vertex) (b : (P.development.cell l).Vertex) :
    P.development.vertexMap k a = P.development.vertexMap l b ↔
      D.vertexMap (P.cellIndex k) a = D.vertexMap (P.cellIndex l) b := by
  induction l using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm hkl (Fin.zero_le k)
    exact (P.development.vertexMap_injective 0).eq_iff.trans
      (D.vertexMap_injective (P.cellIndex 0)).eq_iff.symm
  | succ r ih =>
    rcases hkl.lt_or_eq with hlt | rfl
    · have ho : P.cellIndex k < (P.separatorIndex r).succ := P.cellIndex.strictMono hlt
      refine (vertexMap_eq_succ_iff P.development hlt a b).trans
        (Iff.trans ?_ (vertexMap_eq_succ_iff D ho a b).symm)
      rw [P.entry_internal, P.exit_internal]
      have h := ih (Fin.le_castSucc_iff.mpr hlt)
      exact or_congr (and_congr Iff.rfl (h _)) (and_congr Iff.rfl (h _))
    · exact (P.development.vertexMap_injective r.succ).eq_iff.trans
        (D.vertexMap_injective (P.cellIndex r.succ)).eq_iff.symm

theorem vertexMap_eq_iff {k l : Fin (((j.val - i.val)) + 1)}
    (a : (P.development.cell k).Vertex) (b : (P.development.cell l).Vertex) :
    P.development.vertexMap k a = P.development.vertexMap l b ↔
      D.vertexMap (P.cellIndex k) a = D.vertexMap (P.cellIndex l) b := by
  rcases le_total k l with h | h
  · exact P.vertexMap_eq_iff_of_le h a b
  · exact eq_comm.trans ((P.vertexMap_eq_iff_of_le h b a).trans eq_comm)

theorem existsUnique_originalVertex :
    ∃! f : P.development.boundary.Vertex → D.boundary.Vertex,
      ∀ k a, f (P.development.vertexMap k a) = D.vertexMap (P.cellIndex k) a := by
  choose k a ha using P.development.exists_vertexMap
  refine ⟨fun z => D.vertexMap (P.cellIndex (k z)) (a z),
    fun l b => (P.vertexMap_eq_iff _ b).mp (ha _), ?_⟩
  intro f hf
  funext z
  exact (congrArg f (ha z).symm).trans (hf _ _)

def originalVertex : P.development.boundary.Vertex → D.boundary.Vertex :=
  P.existsUnique_originalVertex.exists.choose

@[simp] theorem originalVertex_vertexMap (k : Fin (((j.val - i.val)) + 1)) (a : (P.development.cell k).Vertex) :
    P.originalVertex (P.development.vertexMap k a) = D.vertexMap (P.cellIndex k) a :=
  P.existsUnique_originalVertex.exists.choose_spec k a

@[simp] theorem originalVertex_source : P.originalVertex P.development.boundary.source = x := by
  rw [← P.development.vertexMap_source, P.originalVertex_vertexMap, P.original_source]

@[simp] theorem originalVertex_target : P.originalVertex P.development.boundary.target = y := by
  rw [← P.development.vertexMap_target, P.originalVertex_vertexMap, P.original_target]

theorem sideAdmissible_iff (f : D.boundary.Vertex → ℝ) :
    P.development.boundary.SideAdmissible P.development.develop
      (fun v => f (P.originalVertex v) / dist (p i.castSucc) (p j.succ)) ↔
    ∀ k ∈ Icc i j, SideBounds (D.cell k).radius (D.cell k).θ (f ∘ D.vertexMap k) := by
  rw [P.development.sideAdmissible_iff, ← P.range_cellIndex, forall_mem_range]
  refine forall_congr' fun k => ?_
  simp only [Function.comp_def, P.originalVertex_vertexMap]
  exact P.development_sideBounds_iff k (f ∘ D.vertexMap (P.cellIndex k))

theorem sideAdmissible {f : D.boundary.Vertex → ℝ} (hf : D.boundary.SideAdmissible D.develop f) :
    P.development.boundary.SideAdmissible P.development.develop
      (fun v => f (P.originalVertex v) / dist (p i.castSucc) (p j.succ)) :=
  (P.sideAdmissible_iff f).mpr fun k _ => (D.sideAdmissible_iff f).mp hf k

theorem d_H_div_le_d_H (u v : P.development.boundary.Vertex) :
    D.boundary.d_H D.develop (P.originalVertex u) (P.originalVertex v) / dist (p i.castSucc) (p j.succ) ≤
      P.development.boundary.d_H P.development.develop u v := by
  have hf := D.boundary.admissible_d_H D.develop (P.originalVertex u)
  have hd := (P.sideAdmissible hf).le_d_H u v
  simpa only [BoundaryLists.d_H_self, zero_div, zero_sub, abs_neg, abs_div,
    abs_of_nonneg (D.boundary.d_H_nonneg D.develop _ _), abs_of_nonneg dist_nonneg] using hd

theorem d_H_div_le_terminalDistance :
    D.boundary.d_H D.develop x y / dist (p i.castSucc) (p j.succ) ≤
      P.development.boundary.terminalDistance P.development.develop := by
  simpa only [P.originalVertex_source, P.originalVertex_target, BoundaryLists.terminalDistance]
    using P.d_H_div_le_d_H P.development.boundary.source P.development.boundary.target

theorem d_H_le_test_distance_mul (h : D.StrictlyLegal) :
    D.boundary.d_H D.develop x y ≤ (P.test h).distance * dist (p i.castSucc) (p j.succ) :=
  (div_le_iff₀ (dist_pos.mpr P.ne)).mp P.d_H_div_le_terminalDistance

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex} (P : D.TransversePortion i j p x y)


theorem entry_indices {k : Fin (((j.val - i.val)) + 1)} (hk : k ≠ 0) :
    (P.development.cell k).entry = (D.cell (P.cellIndex k)).entry ∧
    (P.development.cell k).lowerStart = (D.cell (P.cellIndex k)).lowerStart := by
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
  refine ⟨P.entry_internal r, ?_⟩
  simp only [P.cellIndex_succ, AuxiliaryCell.lowerStart, ← Fin.succ_castSucc,
    d_internal, Option.elim_some]
  exact congrArg (· + 1) (P.entry_internal r)

theorem exit_indices {k : Fin (((j.val - i.val)) + 1)} (hk : k ≠ Fin.last ((j.val - i.val))) :
    (P.development.cell k).exit = (D.cell (P.cellIndex k)).exit ∧
    (P.development.cell k).upperEnd = (D.cell (P.cellIndex k)).upperEnd := by
  obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
  refine ⟨P.exit_internal r, ?_⟩
  simp only [P.cellIndex_castSucc, AuxiliaryCell.upperEnd, d_internal, Option.elim_some]
  exact congrArg (· + 1) (P.exit_internal r)

theorem steps_internal {k : Fin (((j.val - i.val)) + 1)} (hl : k ≠ 0) (hr : k ≠ Fin.last ((j.val - i.val))) :
    P.development.boundary.lowerSteps k = D.boundary.lowerSteps (P.cellIndex k) ∧
    P.development.boundary.upperSteps k = D.boundary.upperSteps (P.cellIndex k) := by
  obtain ⟨he, hL⟩ := P.entry_indices hl
  obtain ⟨hx, hU⟩ := P.exit_indices hr
  exact ⟨congrArg₂ BoundaryRun.steps hL hx, congrArg₂ BoundaryRun.steps hU he⟩

theorem chargeAt_internal (M : ℕ) {k : Fin (((j.val - i.val)) + 1)} (hl : k ≠ 0) (hr : k ≠ Fin.last ((j.val - i.val))) :
    P.development.boundary.chargeAt M k = D.boundary.chargeAt M (P.cellIndex k) := by
  obtain ⟨hL, hU⟩ := P.steps_internal hl hr
  exact congrArg₂ (BoundaryLists.cellCharge M) hL hU

private theorem entry_count (k : Fin (((j.val - i.val)) + 1)) :
    (D.d (P.cellIndex k).castSucc).isSome.toNat =
      (P.development.d k.castSucc).isSome.toNat +
        (if k = 0 then (D.d i.castSucc).isSome.toNat else 0) := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · simp
  · simp [d_internal]

private theorem exit_count (k : Fin (((j.val - i.val)) + 1)) :
    (D.d (P.cellIndex k).succ).isSome.toNat =
      (P.development.d k.succ).isSome.toNat +
        (if k = Fin.last ((j.val - i.val)) then (D.d j.succ).isSome.toNat else 0) := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · simp [d_internal]
  · simp

theorem steps_total (k : Fin (((j.val - i.val)) + 1)) :
    P.development.boundary.lowerSteps k + P.development.boundary.upperSteps k =
      D.boundary.lowerSteps (P.cellIndex k) + D.boundary.upperSteps (P.cellIndex k) +
        (if k = 0 then (D.d i.castSucc).isSome.toNat else 0) +
        (if k = Fin.last ((j.val - i.val)) then (D.d j.succ).isSome.toNat else 0) := by
  have h := (P.development.cell k).steps_total
  change _ = (D.cell (P.cellIndex k)).n + 1 at h
  rw [← (D.cell (P.cellIndex k)).steps_total, AuxiliaryCell.separatorCount,
    AuxiliaryCell.separatorCount, P.entry_count, P.exit_count] at h
  dsimp only [boundary]
  omega

theorem sum_steps_eq (s : Finset (Fin (((j.val - i.val)) + 1))) (hl : 0 ∈ s) (hr : Fin.last ((j.val - i.val)) ∈ s) :
    (∑ k ∈ s, (P.development.boundary.lowerSteps k + P.development.boundary.upperSteps k)) =
      (∑ k ∈ s, (D.boundary.lowerSteps (P.cellIndex k) +
        D.boundary.upperSteps (P.cellIndex k))) +
        AuxiliaryCell.separatorCount (D.d i.castSucc) (D.d j.succ) := by
  simp only [P.steps_total, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hl,
    if_pos hr, AuxiliaryCell.separatorCount, add_assoc]

theorem end_steps_le :
    (∑ k ∈ (({0, Fin.last ((j.val - i.val))} : Finset (Fin (((j.val - i.val)) + 1)))), (P.development.boundary.lowerSteps k + P.development.boundary.upperSteps k)) ≤
      (∑ k ∈ (({0, Fin.last ((j.val - i.val))} : Finset (Fin (((j.val - i.val)) + 1)))), (D.boundary.lowerSteps (P.cellIndex k) +
        D.boundary.upperSteps (P.cellIndex k))) + 2 := by
  rw [P.sum_steps_eq (({0, Fin.last ((j.val - i.val))} : Finset (Fin (((j.val - i.val)) + 1)))) (by simp) (by simp)]
  refine add_le_add le_rfl ?_
  cases D.d i.castSucc <;> cases D.d j.succ <;> simp [AuxiliaryCell.separatorCount]

variable {M B' : ℕ}

theorem charge_lt_of_proper_block (hM : 3 ≤ M) (hm : ((j.val - i.val)) < n) :
    P.development.boundary.charge M < D.boundary.charge M := by
  refine D.boundary.charge_lt_of_proper_block P.development.boundary hM hm
    P.cellIndex.toEmbedding (({0, Fin.last ((j.val - i.val))} : Finset (Fin (((j.val - i.val)) + 1)))) Finset.card_le_two P.end_steps_le ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact (P.chargeAt_internal M hk.1 hk.2).le

theorem test_charge_le_pred (h : D.StrictlyLegal) (hM : 3 ≤ M) (hm : ((j.val - i.val)) < n)
    (hB : D.boundary.charge M ≤ B') : (P.test h).boundary.charge M ≤ B' - 1 :=
  Nat.le_sub_one_of_lt ((P.charge_lt_of_proper_block hM hm).trans_le hB)

theorem test_distance_le_auxiliarySupremum_pred (h : D.StrictlyLegal) (hM : 3 ≤ M)
    (hm : ((j.val - i.val)) < n) (hB : D.boundary.charge M ≤ B')
    (hb : BddAbove (auxiliaryDistances M (B' - 1))) :
    (P.test h).distance ≤ auxiliarySupremum M (B' - 1) :=
  (P.test h).distance_le_auxiliarySupremum (P.test_charge_le_pred h hM hm hB) hb

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment.TransversePortion

end
noncomputable section




namespace DelaunayDirect

open Real Set

namespace TerminalRefinement

variable {ρ g : ℝ} {n : ℕ} {θ h : Fin (n + 1) → ℝ}

theorem chord_le_arc (hρ : 0 ≤ ρ) (hg : 0 ≤ g) : chord ρ g ≤ ρ * g := by
  calc
    _ ≤ 2 * ρ * (g / 2) :=
      mul_le_mul_of_nonneg_left (sin_le (div_nonneg hg zero_le_two)) (mul_nonneg zero_le_two hρ)
    _ = _ := by ring

theorem arc_le_pi_div_two_mul_chord (hρ : 0 ≤ ρ) (hg : g ∈ Icc 0 π) :
    ρ * g ≤ π / 2 * chord ρ g := by
  have hs : g / π ≤ sin (g / 2) := by
    rw [show g / π = 2 / π * (g / 2) by ring]
    exact mul_le_sin (div_nonneg hg.1 zero_le_two) (div_le_div_of_nonneg_right hg.2 zero_le_two)
  rw [div_le_iff₀ pi_pos] at hs
  calc
    _ ≤ ρ * (sin (g / 2) * π) := mul_le_mul_of_nonneg_left hs hρ
    _ = _ := by
      unfold chord
      ring

namespace Ordered

variable [NeZero n] (hθ : Ordered θ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
include hθ hρ hh

theorem abs_sub_le_gap (i : Fin (n + 1)) : |h (i + 1) - h i| ≤ ρ * gap θ i :=
  (hh i).trans (chord_le_arc hρ.le (hθ.gap_mem i).1.le)

theorem abs_sub_le_arc {i j : Fin (n + 1)} (hij : i ≤ j) :
    |h j - h i| ≤ ρ * (θ j - θ i) := by
  have hstep (k : Fin n) := hθ.abs_sub_le_gap hρ hh k.castSucc
  simp only [gap, if_neg (Fin.castSucc_ne_last _), Fin.coeSucc_eq_succ,
    abs_sub_le_iff] at hstep
  have hp : Monotone (fun k => ρ * θ k + h k) :=
    Fin.monotone_iff_le_succ.mpr fun k => by linarith only [(hstep k).2]
  have hm : Monotone (fun k => ρ * θ k - h k) :=
    Fin.monotone_iff_le_succ.mpr fun k => by linarith only [(hstep k).1]
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hp hij, hm hij]

theorem abs_sub_le_complementary_arc (i j : Fin (n + 1)) :
    |h j - h i| ≤ ρ * (2 * π - (θ j - θ i)) := by
  have hc := hθ.abs_sub_le_gap hρ hh (Fin.last n)
  rw [gap, if_pos rfl, Fin.last_add_one] at hc
  rw [abs_sub_comm]
  calc
    _ ≤ |h i - h 0| + (|h 0 - h (Fin.last n)| + |h (Fin.last n) - h j|) :=
      (abs_sub_le _ (h 0) _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
    _ ≤ _ := by
      linarith only [hθ.abs_sub_le_arc hρ hh (Fin.zero_le i), hc,
        hθ.abs_sub_le_arc hρ hh (Fin.le_last j)]

theorem abs_sub_le_pi_div_two_mul_dist (c : ℂ) (i j : Fin (n + 1)) :
    |h i - h j| ≤ π / 2 * dist (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) := by
  suffices hlt : ∀ a b, a < b →
      |h b - h a| ≤ π / 2 * dist (circleMap c ρ (θ a)) (circleMap c ρ (θ b)) by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [abs_sub_comm]
      exact hlt i j hij
    · simp
    · rw [_root_.dist_comm]
      exact hlt j i hji
  intro a b hab
  have hg : θ b - θ a ∈ Ioo 0 (2 * π) :=
    ⟨sub_pos.mpr (hθ.1 hab), by linarith only [(hθ.angle_mem a).1, (hθ.angle_mem b).2]⟩
  rw [dist_circleMap_eq_chord c hρ hg]
  rcases le_total (θ b - θ a) π with he | he
  · exact (hθ.abs_sub_le_arc hρ hh hab.le).trans (arc_le_pi_div_two_mul_chord hρ.le ⟨hg.1.le, he⟩)
  have hg' : 2 * π - (θ b - θ a) ∈ Icc 0 π :=
    ⟨sub_nonneg.mpr hg.2.le, by linarith only [he]⟩
  have hc : chord ρ (2 * π - (θ b - θ a)) = chord ρ (θ b - θ a) := by
    rw [chord, show (2 * π - (θ b - θ a)) / 2 = π - (θ b - θ a) / 2 by ring,
      sin_pi_sub, chord]
  rw [← hc]
  exact (hθ.abs_sub_le_complementary_arc hρ hh a b).trans (arc_le_pi_div_two_mul_chord hρ.le hg')

end Ordered

end TerminalRefinement

namespace SaturatedPrice

variable {n M B b j : ℕ} {r : ℝ}

theorem AuxiliaryDevelopment.d_H_le_pi_div_two_mul_dist (D : AuxiliaryDevelopment n)
    (i : Fin (n + 1)) (x y : (D.cell i).Vertex) :
    D.boundary.d_H D.develop (D.vertexMap i x) (D.vertexMap i y) ≤
      π / 2 * dist (D.develop (D.vertexMap i x)) (D.develop (D.vertexMap i y)) := by
  rw [D.develop_vertexMap, D.develop_vertexMap, D.boundary.d_H_le_iff_labels]
  intro h hh
  exact (D.cell i).ordered.abs_sub_le_pi_div_two_mul_dist (D.cell i).radius_pos
    ((D.sideAdmissible_iff h).mp hh i) (D.cell i).center x y

theorem AuxiliaryTest.distance_le_pi_div_two (T : AuxiliaryTest 0) : T.distance ≤ π / 2 := by
  have h := T.d_H_le_pi_div_two_mul_dist 0 (T.cell 0).entry (T.cell 0).exit
  have ht : T.vertexMap 0 (T.cell 0).exit = T.boundary.target := T.vertexMap_target
  rwa [T.vertexMap_source, ht, T.develop_source, T.develop_target, _root_.dist_comm, dist_zero_right,
    norm_one, mul_one] at h


abbrev leastBudget (_M B : ℕ) := B
def IsAuxiliaryThreshold (M B : ℕ) (r : ℝ) : Prop :=
  max (auxiliarySupremum M (B - 1)) (π / 2) < r ∧
  ∃ (n : ℕ) (T : AuxiliaryTest n), T.boundary.charge M ≤ B ∧ r < T.distance

def thresholdFamily (M B : ℕ) (r : ℝ) : Set (Σ n, AuxiliaryTest n) :=
  {a | a.2.boundary.charge M ≤ leastBudget M B ∧ r ≤ a.2.distance}

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r)
include hr

theorem previous_lt : auxiliarySupremum M (leastBudget M B - 1) < r :=
  (max_lt_iff.mp hr.1).1

theorem pi_div_two_lt : π / 2 < r := (max_lt_iff.mp hr.1).2

theorem one_lt : 1 < r := one_le_pi_div_two.trans_lt hr.pi_div_two_lt


theorem exists_test :
    ∃ a ∈ thresholdFamily M B r, r < a.2.distance := by
  obtain ⟨n,T,h,hr'⟩ := hr.2
  exact ⟨⟨n,T⟩,⟨h,hr'.le⟩,hr'⟩

theorem nonempty : (thresholdFamily M B r).Nonempty := by
  obtain ⟨a, ha, _⟩ := hr.exists_test
  exact ⟨a, ha⟩

theorem two_le_cells {T : AuxiliaryTest n} (hT : ⟨n, T⟩ ∈ thresholdFamily M B r) :
    2 ≤ n + 1 := by
  cases n with
  | zero => exact absurd (hr.pi_div_two_lt.trans_le hT.2) T.distance_le_pi_div_two.not_gt
  | succ n => omega

theorem charge_eq (hw : BddAbove (auxiliaryDistances M (B - 1))) {T : AuxiliaryTest n}
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r) : T.boundary.charge M = leastBudget M B := by
  refine hT.1.eq_or_lt.resolve_right fun hlt => ?_
  have hc : T.boundary.charge M ≤ leastBudget M B - 1 := Nat.le_sub_one_of_lt hlt
  exact hr.previous_lt.not_ge (hT.2.trans
    (T.distance_le_auxiliarySupremum hc hw))

end IsAuxiliaryThreshold

end SaturatedPrice

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set

variable {n M B B' : ℕ} {i j : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {Z : ℂ}

namespace AuxiliaryDevelopment

variable {D : AuxiliaryDevelopment n} {x y : D.boundary.Vertex}

theorem TransversePortion.d_H_le_auxiliarySupremum_pred_mul_dist
    (P : D.TransversePortion i j p x y) (h : D.StrictlyLegal) (hM : 3 ≤ M)
    (hm : j.val - i.val < n) (hB : D.boundary.charge M ≤ B')
    (hb : BddAbove (auxiliaryDistances M (B' - 1))) :
    D.boundary.d_H D.develop x y ≤
      auxiliarySupremum M (B' - 1) * dist (p i.castSucc) (p j.succ) :=
  (P.d_H_le_test_distance_mul h).trans (mul_le_mul_of_nonneg_right
    (P.test_distance_le_auxiliarySupremum_pred h hM hm hB hb) dist_nonneg)

theorem ShortestCornerJourney.d_H_le_of_proper_block
    (g : D.ShortestCornerJourney i j p x y) (h : D.StrictlyLegal) (hM : 3 ≤ M)
    (hm : j.val - i.val < n) (hB : D.boundary.charge M ≤ B')
    (hb : BddAbove (auxiliaryDistances M (B' - 1))) :
    D.boundary.d_H D.develop x y ≤ auxiliarySupremum M (B' - 1) * journeyLength i j p := by
  apply g.d_H_le_of_transverse_portions (one_le_auxiliarySupremum hb)
  intro k l hik hlj u v g' ho hne ht
  have P : D.TransversePortion k l p u v := ⟨g', ho, hne, ht⟩
  exact P.d_H_le_auxiliarySupremum_pred_mul_dist h hM (by omega) hB hb

end AuxiliaryDevelopment

open AuxiliaryDevelopment

theorem AuxiliaryTest.distance_le_of_endpoint (T : AuxiliaryTest n) (hM : 3 ≤ M)
    (hB : T.boundary.charge M ≤ B') (hb : BddAbove (auxiliaryDistances M (B' - 1)))
    (hp : p ∈ T.fullJourneys)
    (hv : p r.castSucc.succ = (T.separator r).L ∨ p r.castSucc.succ = (T.separator r).U) :
    T.distance ≤ auxiliarySupremum M (B' - 1) * journeyLength 0 (Fin.last n) p := by
  obtain ⟨v, _, _, q, s, hq, hs, hle⟩ := T.exists_shortestCorner_split_of_endpoint hp hv
  have hl := hq.d_H_le_of_proper_block T.strictlyLegal hM r.isLt hB hb
  have hr := hs.d_H_le_of_proper_block T.strictlyLegal hM
    (Nat.sub_lt (Nat.zero_lt_of_lt r.isLt) (Nat.succ_pos r.val)) hB hb
  refine (T.boundary.d_H_triangle T.develop _ v _).trans ((add_le_add hl hr).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hle (zero_le_one.trans (one_le_auxiliarySupremum hb))

namespace AuxiliaryDevelopment

theorem journeyLength_update_sub (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (p : Fin (n + 2) → ℂ) (Z : ℂ) :
    journeyLength i j (Function.update p r.castSucc.succ Z) - journeyLength i j p =
      journeyLength r.castSucc r.succ (Function.update p r.castSucc.succ Z) -
        journeyLength r.castSucc r.succ p := by
  unfold journeyLength
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc hi hj) fun k _ hk => ?_
  have hl : k.castSucc ≠ r.castSucc.succ := (Fin.castSucc_injective _).ne
    (show k ≠ r.succ from fun e => hk (e.symm ▸ Finset.right_mem_Icc.mpr r.castSucc_le_succ))
  have hr : k.succ ≠ r.castSucc.succ := (Fin.succ_injective _).ne
    (fun e => hk (e.symm ▸ Finset.left_mem_Icc.mpr r.castSucc_le_succ))
  rw [Function.update_of_ne hl, Function.update_of_ne hr, sub_self]

theorem abs_journeyLength_update_sub_le (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (p : Fin (n + 2) → ℂ) (Z : ℂ) :
    |journeyLength i j (Function.update p r.castSucc.succ Z) - journeyLength i j p| ≤
      2 * dist Z (p r.castSucc.succ) := by
  have hc := internal_cut_mem (r := r) le_rfl le_rfl
  rw [journeyLength_update_sub hi hj, journeyLength_pair, journeyLength_pair,
    Function.update_self, Function.update_of_ne hc.1.ne, Function.update_of_ne hc.2.ne',
    _root_.dist_comm (p r.castSucc.castSucc) Z, _root_.dist_comm (p r.castSucc.castSucc) (p r.castSucc.succ),
    add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_dist_sub_le _ _ _) (abs_dist_sub_le _ _ _))

variable (D : AuxiliaryDevelopment n)

theorem update_mem_fullJourneys_iff (hp : p ∈ D.fullJourneys) :
    Function.update p r.castSucc.succ Z ∈ D.fullJourneys ↔
      Z ∈ segment ℝ (D.separator r).L (D.separator r).U := by
  have ha := internal_cut_mem (Fin.zero_le r.castSucc) r.succ.le_last
  unfold fullJourneys journeyMarks at hp ⊢
  rw [update_mem_pi_iff_of_mem hp, if_neg ha.1.not_ge, if_neg ha.2.not_ge,
    D.closedCut_internal]
  simp

theorem journeyLength_update_axisMarks_le (r : Fin n) (Z : ℂ) :
    journeyLength 0 (Fin.last n) (Function.update D.axisMarks r.castSucc.succ Z) ≤
      1 + 2 * dist Z (D.separator r).u := by
  have h := abs_journeyLength_update_sub_le (Fin.zero_le r.castSucc) r.succ.le_last D.axisMarks Z
  rw [D.journeyLength_axisMarks, axisMarks, D.mark_internal] at h
  exact sub_le_iff_le_add'.mp (le_of_abs_le h)

end AuxiliaryDevelopment

variable {r₀ : ℝ} {T : AuxiliaryTest n}

def separatorClearance (M B : ℕ) (r₀ : ℝ) : ℝ :=
  (r₀ / auxiliarySupremum M (leastBudget M B - 1) - 1) / 2

theorem IsAuxiliaryThreshold.separatorClearance_pos (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) : 0 < separatorClearance M B r₀ := by
  have hpos := zero_lt_one.trans_le (one_le_auxiliarySupremum
    hw)
  exact half_pos (sub_pos.mpr ((one_lt_div hpos).mpr hr.previous_lt))

theorem journeyLength_ge_of_endpoint (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) (hp : p ∈ T.fullJourneys)
    (hv : p r.castSucc.succ = (T.separator r).L ∨ p r.castSucc.succ = (T.separator r).U) :
    1 + 2 * separatorClearance M B r₀ ≤ journeyLength 0 (Fin.last n) p := by
  have hb := hw
  have hpos := zero_lt_one.trans_le (one_le_auxiliarySupremum hb)
  rw [separatorClearance, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel, div_le_iff₀ hpos,
    mul_comm]
  exact hT.2.trans (T.distance_le_of_endpoint hM hT.1 hb hp hv)

theorem separatorClearance_le_dist (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (hv : Z = (T.separator r).L ∨ Z = (T.separator r).U) :
    separatorClearance M B r₀ ≤ dist Z (T.separator r).u := by
  have hp := (T.update_mem_fullJourneys_iff (r := r) (Z := Z) T.axisMarks_mem_fullJourneys).mpr
    (hv.elim (fun h => h.symm ▸ left_mem_segment ℝ _ _)
      (fun h => h.symm ▸ right_mem_segment ℝ _ _))
  have hl := journeyLength_ge_of_endpoint (r := r) hw hM hT hp (by rwa [Function.update_self])
  have h := hl.trans (T.journeyLength_update_axisMarks_le r Z)
  rwa [add_le_add_iff_left, mul_le_mul_iff_right₀ zero_lt_two] at h

theorem IsAuxiliaryThreshold.separator_separation (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (r : Fin n) :
    0 < separatorClearance M B r₀ ∧
      separatorClearance M B r₀ ≤ dist (T.separator r).L (T.separator r).u ∧
      separatorClearance M B r₀ ≤ dist (T.separator r).U (T.separator r).u :=
  ⟨hr.separatorClearance_pos hw, separatorClearance_le_dist hw hM hT (.inl rfl),
    separatorClearance_le_dist hw hM hT (.inr rfl)⟩

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set AffineMap EuclideanGeometry TerminalRefinement
open scoped ComplexConjugate

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def interpolant : ℂ →ᵃ[ℝ] ℝ :=
  (2 : ℝ) • (innerₗ ℂ C.center).toAffineMap +
    AffineMap.const ℝ ℂ (C.radius ^ 2 - ‖C.center‖ ^ 2)

theorem interpolant_apply (z : ℂ) :
    C.interpolant z = 2 * (conj C.center * z).re + C.radius ^ 2 - ‖C.center‖ ^ 2 := by
  change 2 * inner ℝ C.center z + (C.radius ^ 2 - ‖C.center‖ ^ 2) = _
  rw [Complex.inner, mul_comm z, add_sub_assoc]

theorem interpolant_sub (z w : ℂ) :
    C.interpolant z - C.interpolant w = 2 * (conj C.center * (z - w)).re := by
  rw [C.interpolant_apply, C.interpolant_apply, mul_sub, Complex.sub_re]
  ring

theorem interpolant_sub_norm_sq (z : ℂ) :
    C.interpolant z - ‖z‖ ^ 2 = C.radius ^ 2 - dist z C.center ^ 2 := by
  rw [C.interpolant_apply, dist_eq_norm, norm_sub_sq_real, real_inner_comm C.center,
    Complex.inner, mul_comm z]
  ring

@[simp] theorem interpolant_vertex (k : C.Vertex) :
    C.interpolant (C.vertex k) = ‖C.vertex k‖ ^ 2 := by
  rw [← sub_eq_zero, C.interpolant_sub_norm_sq, C.dist_vertex_center, sub_self]

theorem norm_sq_le_interpolant {z : ℂ} (hz : z ∈ C.hull) : ‖z‖ ^ 2 ≤ C.interpolant z := by
  rw [← sub_nonneg, C.interpolant_sub_norm_sq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg
    (Metric.mem_closedBall.mp (C.hull_subset_closedBall hz)) _)

theorem chord_product (i j : C.Vertex) {z : ℂ}
    (hz : z ∈ segment ℝ (C.vertex i) (C.vertex j)) :
    dist (C.vertex i) z * dist (C.vertex j) z = C.interpolant z - ‖z‖ ^ 2 := by
  have h := (C.dist_vertex_center i).trans (C.dist_vertex_center j).symm
  have hm : z ∈ C.hull := chord_subset_polygonHull _ _ _ i j hz
  rw [mul_dist_eq_abs_sub_sq_dist (mem_segment_iff_wbtw.mp hz).mem_affineSpan h,
    C.dist_vertex_center, ← C.interpolant_sub_norm_sq,
    abs_of_nonneg (sub_nonneg.mpr (C.norm_sq_le_interpolant hm))]

def axisInterpolant : ℝ →ᵃ[ℝ] ℝ :=
  C.interpolant.comp Complex.ofRealLI.toLinearMap.toAffineMap

theorem axisInterpolant_eq (u : ℝ) : C.axisInterpolant u = C.interpolant (u : ℂ) := rfl

theorem axisInterpolant_apply (u : ℝ) :
    C.axisInterpolant u = 2 * C.center.re * u + C.radius ^ 2 - ‖C.center‖ ^ 2 := by
  rw [C.axisInterpolant_eq, C.interpolant_apply, Complex.mul_re, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_assoc]

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem interpolant_eqOn_separator_line (r : Fin n) :
    EqOn (D.cell r.castSucc).interpolant (D.cell r.succ).interpolant
      line[ℝ, (D.separator r).L, (D.separator r).U] := by
  have h {i : Fin (n + 1)} {k : (D.cell i).Vertex} {z : ℂ} (hk : (D.cell i).vertex k = z) :
      (D.cell i).interpolant z = ‖z‖ ^ 2 := hk ▸ (D.cell i).interpolant_vertex k
  apply AffineMap.eqOn_affineSpan
  simp only [Set.EqOn, forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  exact ⟨(h (D.exit_endpoints r).1).trans (h (D.entry_endpoints r).2).symm,
    (h (D.exit_endpoints r).2).trans (h (D.entry_endpoints r).1).symm⟩

private theorem axisInterpolant_eq_of_lt {i j : Fin (n + 1)} {u : ℝ} (hij : i < j)
    (hi : u ∈ Icc (D.mark i.castSucc) (D.mark i.succ))
    (hj : u ∈ Icc (D.mark j.castSucc) (D.mark j.succ)) :
    (D.cell i).axisInterpolant u = (D.cell j).axisInterpolant u := by
  have hle := D.strictMono_mark.monotone (Fin.succ_le_castSucc_iff.mpr hij)
  have he := D.strictMono_mark.injective (hle.antisymm (hj.1.trans hi.2))
  obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans_le j.le_last).ne
  have hr : r.succ = j := Fin.castSucc_injective _ he
  subst j
  rw [hi.2.antisymm (hle.trans hj.1), D.mark_internal]
  exact D.interpolant_eqOn_separator_line r (D.separator r).mem_line

theorem exists_piece {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (n + 1), u ∈ Icc (D.mark i.castSucc) (D.mark i.succ) := by
  rw [← D.iUnion_pieces] at hu
  exact mem_iUnion.mp hu

def q (u : ℝ) : ℝ :=
  if hu : u ∈ Icc (0 : ℝ) 1 then (D.cell (D.exists_piece hu).choose).axisInterpolant u else 0

theorem q_eqOn (i : Fin (n + 1)) :
    EqOn D.q (D.cell i).axisInterpolant (Icc (D.mark i.castSucc) (D.mark i.succ)) := by
  intro u hi
  have hu := Icc_subset_Icc (D.mark_mem i.castSucc).1 (D.mark_mem i.succ).2 hi
  rw [q, dif_pos hu]
  have hj := (D.exists_piece hu).choose_spec
  rcases lt_trichotomy (D.exists_piece hu).choose i with h | h | h
  · exact D.axisInterpolant_eq_of_lt h hj hi
  · rw [h]
  · exact (D.axisInterpolant_eq_of_lt h hi hj).symm

@[simp] theorem q_zero : D.q 0 = 0 := by
  have h := (D.cell 0).interpolant_vertex (D.cell 0).entry
  rw [← D.develop_vertexMap, D.vertexMap_source, D.develop_source] at h
  rw [D.q_eqOn 0 ⟨D.mark_zero.le, (D.mark_mem _).1⟩,
    AuxiliaryCell.axisInterpolant_eq, Complex.ofReal_zero, h, norm_zero, zero_pow two_ne_zero]

@[simp] theorem q_one : D.q 1 = 1 := by
  have h := (D.cell (Fin.last n)).interpolant_vertex (D.cell (Fin.last n)).exit
  rw [← D.develop_vertexMap, D.vertexMap_target, D.develop_target] at h
  rw [D.q_eqOn (Fin.last n) ⟨(D.mark_mem _).2, D.mark_last.ge⟩,
    AuxiliaryCell.axisInterpolant_eq, Complex.ofReal_one, h, norm_one, one_pow]

theorem sq_le_q {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u ^ 2 ≤ D.q u := by
  obtain ⟨i, hi⟩ := D.exists_piece hu
  rw [D.q_eqOn i hi, AuxiliaryCell.axisInterpolant_eq]
  simpa only [Complex.sq_norm, Complex.normSq_ofReal, ← sq] using
    (D.cell i).norm_sq_le_interpolant (D.mapsTo_Icc i hi)

theorem q_separator_exit (r : Fin n) :
    D.q (D.separator r).u = (D.cell r.castSucc).interpolant (D.separator r).u := by
  rw [← D.mark_internal, D.q_eqOn r.castSucc (right_mem_Icc.mpr (D.mark_lt _).le)]
  rfl

theorem separator_product (r : Fin n) :
    dist (D.separator r).U (D.separator r).u * dist (D.separator r).L (D.separator r).u =
      D.q (D.separator r).u - (D.separator r).u ^ 2 := by
  have hz := openSegment_subset_segment ℝ _ _ (D.separator r).onSide
  rw [← (D.exit_endpoints r).1, ← (D.exit_endpoints r).2] at hz
  have h := (D.cell r.castSucc).chord_product _ _ hz
  rw [(D.exit_endpoints r).1, (D.exit_endpoints r).2, Complex.sq_norm,
    Complex.normSq_ofReal, ← sq, ← D.q_separator_exit] at h
  exact (mul_comm _ _).trans h

end AuxiliaryDevelopment

theorem IsAuxiliaryThreshold.separatorClearance_sq_le {n M B : ℕ} {r₀ : ℝ}
    {T : AuxiliaryTest n} (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (r : Fin n) :
    separatorClearance M B r₀ ^ 2 ≤ T.q (T.separator r).u - (T.separator r).u ^ 2 := by
  obtain ⟨hc, hl, hu⟩ := hr.separator_separation hw hM hT r
  rw [← T.separator_product, sq]
  exact mul_le_mul hu hl hc.le dist_nonneg

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap TerminalRefinement
open scoped ComplexConjugate

namespace AuxiliaryCell

private theorem cot_rotation {a : ℝ} (ha : a ∈ Ioo 0 π) :
    1 + circleMap 0 1 (2 * a) +
      (cot a : ℂ) * Complex.I * (circleMap 0 1 (2 * a) - 1) = 0 := by
  have hs := sin_pos_of_mem_Ioo ha
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.I_re, Complex.I_im, circleMap_zero_re, circleMap_zero_im,
      mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero, sub_zero,
      cot_eq_cos_div_sin, sin_two_mul]
  · rw [cos_two_mul]
    field_simp
    ring
  · rw [cos_two_mul_eq_one_sub]
    field_simp
    ring

theorem twice_center {a b : Option Separator} (C : AuxiliaryCell a b) (i : C.Vertex) :
    2 * C.center = C.vertex i + C.vertex (i + 1) +
      (cot (oppositeAngle C.θ i) : ℂ) * Complex.I * (C.vertex (i + 1) - C.vertex i) := by
  have h := cot_rotation (C.ordered.oppositeAngle_mem i)
  rw [show 2 * oppositeAngle C.θ i = gap C.θ i by unfold oppositeAngle; ring] at h
  have he := congrArg (fun z => z * (C.vertex i - C.center)) h
  rw [add_mul, add_mul, one_mul, mul_assoc _ (_ - 1), sub_mul, one_mul,
    C.rotate_gap, zero_mul] at he
  linear_combination -he

end AuxiliaryCell

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem center_jump (r : Fin n) :
    2 * ((D.cell r.castSucc).center - (D.cell r.succ).center) =
      ↑(cot (D.exitAngle r) + cot (D.entryAngle r)) * Complex.I *
        ((D.separator r).U - (D.separator r).L) := by
  rw [mul_sub, (D.cell r.castSucc).twice_center (D.cell r.castSucc).exit,
    (D.cell r.succ).twice_center (D.cell r.succ).entry, (D.exit_endpoints r).1,
    (D.exit_endpoints r).2, (D.entry_endpoints r).1, (D.entry_endpoints r).2,
    exitAngle, entryAngle, Complex.ofReal_add]
  ring

theorem interpolant_jump (r : Fin n) (z : ℂ) :
    (D.cell r.castSucc).interpolant z - (D.cell r.succ).interpolant z =
      (cot (D.exitAngle r) + cot (D.entryAngle r)) *
        sideDet (D.separator r).L (D.separator r).U z := by
  have he := D.interpolant_eqOn_separator_line r (left_mem_affineSpan_pair _ _ _)
  rw [← sub_sub_sub_cancel_right _ _ ((D.cell r.castSucc).interpolant (D.separator r).L),
    AuxiliaryCell.interpolant_sub, he, AuxiliaryCell.interpolant_sub, ← mul_sub,
    ← Complex.sub_re, ← sub_mul, ← map_sub]
  have h := congrArg (fun w : ℂ => (conj w * (z - (D.separator r).L)).re) (D.center_jump r)
  rw [map_mul, map_ofNat, mul_assoc, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at h
  rw [h, sideDet, transitDet_eq_im]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]
  ring

def pieceSlope (i : Fin (n + 1)) : ℝ := 2 * (D.cell i).center.re

theorem slope_jump_cot (r : Fin n) :
    D.pieceSlope r.succ - D.pieceSlope r.castSucc =
      ((D.separator r).U.im - (D.separator r).L.im) *
        (cot (D.exitAngle r) + cot (D.entryAngle r)) := by
  have h := congrArg Complex.re (D.center_jump r)
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at h
  unfold pieceSlope
  linarith only [h]

theorem slope_jump (r : Fin n) :
    D.pieceSlope r.succ - D.pieceSlope r.castSucc =
      ((D.separator r).U.im - (D.separator r).L.im) *
        (sin (D.exitAngle r + D.entryAngle r) / (sin (D.exitAngle r) * sin (D.entryAngle r))) := by
  have he := sin_pos_of_mem_Ioo (D.exitAngle_mem r)
  have hi := sin_pos_of_mem_Ioo (D.entryAngle_mem r)
  rw [D.slope_jump_cot, cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_add]
  congr 1
  field_simp
  ring

theorem slope_jump_nonneg_iff (r : Fin n) :
    0 ≤ D.pieceSlope r.succ - D.pieceSlope r.castSucc ↔
      D.exitAngle r + D.entryAngle r ≤ π := by
  have he := D.exitAngle_mem r
  have hi := D.entryAngle_mem r
  have hp := mul_pos (sin_pos_of_mem_Ioo he) (sin_pos_of_mem_Ioo hi)
  rw [D.slope_jump, mul_nonneg_iff_right_nonneg_of_pos (D.separator r).height_pos,
    le_div_iff₀ hp, zero_mul]
  refine ⟨fun hs => ?_, sin_nonneg_of_nonneg_of_le_pi (add_pos he.1 hi.1).le⟩
  by_contra! h
  have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [he.2, hi.2])
  rw [sin_sub_pi] at hpos
  exact (neg_pos.mp hpos).not_ge hs

theorem axisInterpolant_jump (r : Fin n) (u : ℝ) :
    (D.cell r.succ).axisInterpolant u - (D.cell r.castSucc).axisInterpolant u =
      (D.pieceSlope r.succ - D.pieceSlope r.castSucc) * (u - (D.separator r).u) := by
  rw [← neg_sub, AuxiliaryCell.axisInterpolant_eq, AuxiliaryCell.axisInterpolant_eq,
    D.interpolant_jump, (D.separator r).sideDet_axis, D.slope_jump_cot]
  ring

private theorem le_of_adjacent_le {α : Type*} [Preorder α] (f : Fin (n + 1) → α)
    {i j : Fin (n + 1)} (hij : i ≤ j)
    (h : ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j → f r.castSucc ≤ f r.succ) :
    f i ≤ f j := by
  induction j using Fin.induction with
  | zero => exact (congrArg f (hij.antisymm (Fin.zero_le i))).le
  | succ r ih =>
    rcases hij.eq_or_lt with he | hl
    · exact (congrArg f he).le
    have hi := Fin.le_castSucc_iff.mpr hl
    exact (ih hi fun s hs ht => h s hs (ht.trans r.castSucc_le_succ)).trans (h r hi le_rfl)

theorem axisInterpolant_le_q (h : D.WeaklyLegal) (i : Fin (n + 1)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (D.cell i).axisInterpolant u ≤ D.q u := by
  obtain ⟨j, hj⟩ := D.exists_piece hu
  rw [D.q_eqOn j hj]
  have hn (r : Fin n) := (D.slope_jump_nonneg_iff r).mpr (h r)
  rcases le_total i j with hij | hji
  · refine le_of_adjacent_le (fun k => (D.cell k).axisInterpolant u) hij fun r _ hr => ?_
    rw [← sub_nonneg, D.axisInterpolant_jump, ← D.mark_internal]
    exact mul_nonneg (hn r) (sub_nonneg.mpr
      ((D.strictMono_mark.monotone (Fin.castSucc_le_castSucc_iff.mpr hr)).trans hj.1))
  · refine le_of_adjacent_le (α := ℝᵒᵈ) (fun k => (D.cell k).axisInterpolant u) hji
      fun r hr _ => ?_
    change (D.cell r.succ).axisInterpolant u ≤ (D.cell r.castSucc).axisInterpolant u
    rw [← sub_nonpos, D.axisInterpolant_jump, ← D.mark_internal]
    exact mul_nonpos_of_nonneg_of_nonpos (hn r) (sub_nonpos.mpr
      (hj.2.trans (D.strictMono_mark.monotone (Fin.succ_le_succ_iff.mpr hr))))

theorem convexOn_q (h : D.WeaklyLegal) : ConvexOn ℝ (Icc 0 1) D.q := by
  have hc : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨i, hi⟩ := D.exists_piece (hc hx hy ha hb hab)
  have he := eq_sub_of_add_eq hab
  rw [D.q_eqOn i hi, he, ← lineMap_apply_module, apply_lineMap, lineMap_apply_module, ← he]
  exact add_le_add (mul_le_mul_of_nonneg_left (D.axisInterpolant_le_q h i hx) ha)
    (mul_le_mul_of_nonneg_left (D.axisInterpolant_le_q h i hy) hb)

theorem q_le (h : D.WeaklyLegal) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : D.q u ≤ u := by
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, D.q_zero, D.q_one] using
    (D.convexOn_q h).2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

theorem q_sub_sq_le (h : D.WeaklyLegal) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.q u - u ^ 2 ≤ u * (1 - u) := by
  rw [mul_sub, mul_one, ← sq]
  exact sub_le_sub (D.q_le h hu) le_rfl

theorem separator_product_le (h : D.WeaklyLegal) (r : Fin n) :
    dist (D.separator r).U (D.separator r).u * dist (D.separator r).L (D.separator r).u ≤
      (D.separator r).u * (1 - (D.separator r).u) := by
  rw [D.separator_product]
  exact D.q_sub_sq_le h (Ioo_subset_Icc_self (D.separator r).interior)

end AuxiliaryDevelopment

theorem IsAuxiliaryThreshold.separator_product_mem {n M B : ℕ} {r₀ : ℝ}
    {T : AuxiliaryTest n} (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (r : Fin n) :
    dist (T.separator r).U (T.separator r).u * dist (T.separator r).L (T.separator r).u ∈
      Icc (separatorClearance M B r₀ ^ 2) ((T.separator r).u * (1 - (T.separator r).u)) := by
  refine ⟨?_, T.separator_product_le (fun j => (T.strictlyLegal j).le) r⟩
  rw [T.separator_product]
  exact hr.separatorClearance_sq_le hw hM hT r

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Metric

namespace AuxiliaryDevelopment

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem q_support (h : D.WeaklyLegal) (i : Fin (n + 1)) {u v : ℝ}
    (hu : u ∈ Icc (D.mark i.castSucc) (D.mark i.succ)) (hv : v ∈ Icc (0 : ℝ) 1) :
    D.q u + D.pieceSlope i * (v - u) ≤ D.q v := by
  refine le_trans (le_of_eq ?_) (D.axisInterpolant_le_q h i hv)
  rw [D.q_eqOn i hu, pieceSlope, AuxiliaryCell.axisInterpolant_apply,
    AuxiliaryCell.axisInterpolant_apply]
  ring

theorem pieceSlope_mem_marks (h : D.WeaklyLegal) (i : Fin (n + 1)) :
    D.pieceSlope i ∈ Icc (D.mark i.succ) (1 + D.mark i.castSucc) := by
  have ha := D.mark_mem i.castSucc
  have hb := D.mark_mem i.succ
  have hab := D.mark_lt i
  constructor
  · have h₀ := D.q_support h i (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr zero_le_one)
    rw [D.q_zero] at h₀
    apply (mul_le_mul_iff_left₀ (ha.1.trans_lt hab)).mp
    linarith only [h₀, D.sq_le_q hb]
  · have h₁ := D.q_support h i (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr zero_le_one)
    rw [D.q_one] at h₁
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr (hab.trans_le hb.2))).mp
    linarith only [h₁, D.sq_le_q ha]

theorem pieceSlope_mem (h : D.WeaklyLegal) (i : Fin (n + 1)) :
    D.pieceSlope i ∈ Icc (0 : ℝ) 2 := by
  apply Icc_subset_Icc (D.mark_mem i.succ).1 _ (D.pieceSlope_mem_marks h i)
  linarith only [(D.mark_mem i.castSucc).2]

theorem center_re_mem (h : D.WeaklyLegal) (i : Fin (n + 1)) :
    (D.cell i).center.re ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := D.pieceSlope_mem h i
  unfold pieceSlope at hl hu
  constructor <;> linarith only [hl, hu]

end AuxiliaryDevelopment

def separatorBox (c : ℝ) : Set (ℝ × ℂ × ℂ) :=
  Icc (c ^ 2) (1 - c ^ 2) ×ˢ
    closedBall (0 : ℂ) (1 + 1 / (4 * c)) ×ˢ closedBall (0 : ℂ) (1 + 1 / (4 * c))

theorem isCompact_separatorBox (c : ℝ) : IsCompact (separatorBox c) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem separatorBox_mark {c : ℝ} (hc : 0 < c) {p : ℝ × ℂ × ℂ}
    (hp : p ∈ separatorBox c) : p.1 ∈ Ioo (0 : ℝ) 1 :=
  Icc_subset_Ioo (pow_pos hc 2) (sub_lt_self _ (pow_pos hc 2)) hp.1

private theorem factor_le {x y u c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : c ≤ y)
    (hp : x * y ≤ u * (1 - u)) : x ≤ 1 / (4 * c) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hc)).mpr
  linarith only [mul_le_mul_of_nonneg_left hy hx, hp, sq_nonneg (u - 1 / 2)]

namespace IsAuxiliaryThreshold

variable {n M B : ℕ} {r₀ : ℝ} {T : AuxiliaryTest n}
    (hr : IsAuxiliaryThreshold M B r₀) (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
include hr hw hM hT

theorem separator_mark_mem (r : Fin n) :
    (T.separator r).u ∈ Icc (separatorClearance M B r₀ ^ 2)
      (1 - separatorClearance M B r₀ ^ 2) := by
  obtain ⟨hl, hu⟩ := hr.separator_product_mem hw hM hT r
  constructor
  · linarith only [hl.trans hu, sq_nonneg (T.separator r).u]
  · linarith only [hl.trans hu, sq_nonneg (1 - (T.separator r).u)]

theorem separator_dist_mem (r : Fin n) :
    dist (T.separator r).L (T.separator r).u ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) ∧
      dist (T.separator r).U (T.separator r).u ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) := by
  obtain ⟨hc, hl, hu⟩ := hr.separator_separation hw hM hT r
  have hp := (hr.separator_product_mem hw hM hT r).2
  exact ⟨⟨hl, factor_le hc dist_nonneg hu ((mul_comm _ _).trans_le hp)⟩,
    ⟨hu, factor_le hc dist_nonneg hl hp⟩⟩

theorem separator_length_mem (r : Fin n) :
    dist (T.separator r).L (T.separator r).U ∈
      Icc (2 * separatorClearance M B r₀) (1 / (2 * separatorClearance M B r₀)) := by
  obtain ⟨hl, hu⟩ := hr.separator_dist_mem hw hM hT r
  have hs := openSegment_subset_segment ℝ _ _ (T.separator r).onSide
  rw [← dist_add_dist_of_mem_segment hs, _root_.dist_comm _ (T.separator r).U, two_mul]
  refine ⟨add_le_add hl.1 hu.1, (add_le_add hl.2 hu.2).trans_eq ?_⟩
  ring

theorem separator_norm_le (r : Fin n) :
    ‖(T.separator r).L‖ ≤ 1 + 1 / (4 * separatorClearance M B r₀) ∧
      ‖(T.separator r).U‖ ≤ 1 + 1 / (4 * separatorClearance M B r₀) := by
  obtain ⟨hl, hu⟩ := hr.separator_dist_mem hw hM hT r
  have hm : ‖((T.separator r).u : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (T.separator r).interior.1]
    exact (T.separator r).interior.2.le
  have bound {z : ℂ} (hz : dist z (T.separator r).u ≤ 1 / (4 * separatorClearance M B r₀)) :
      ‖z‖ ≤ 1 + 1 / (4 * separatorClearance M B r₀) := by
    rw [dist_eq_norm] at hz
    exact (sub_le_iff_le_add'.mp (norm_sub_norm_le z _)).trans (add_le_add hm hz)
  exact ⟨bound hl.2, bound hu.2⟩

theorem separator_mem_box (r : Fin n) :
    ((T.separator r).u, (T.separator r).L, (T.separator r).U) ∈
      separatorBox (separatorClearance M B r₀) := by
  obtain ⟨hl, hu⟩ := hr.separator_norm_le hw hM hT r
  exact ⟨hr.separator_mark_mem hw hM hT r, mem_closedBall.mpr (by rwa [dist_zero_right]),
    mem_closedBall.mpr (by rwa [dist_zero_right])⟩

end IsAuxiliaryThreshold

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Filter AffineMap
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

def AuxiliaryDevelopment.separatorTriples (D : AuxiliaryDevelopment n) (i : Fin n) :
    ℝ × ℂ × ℂ :=
  ((D.separator i).u, (D.separator i).L, (D.separator i).U)

def AuxiliaryDevelopment.separatorSumSq (D : AuxiliaryDevelopment n) : ℝ :=
  ∑ i, (‖(D.separator i).U‖ ^ 2 + ‖(D.separator i).L‖ ^ 2)

structure SeparatorLimits (M B : ℕ) (r₀ : ℝ) (n : ℕ) where
  threshold : IsAuxiliaryThreshold M B r₀
  prices : BddAbove (auxiliaryDistances M (B - 1))
  reserve : 3 ≤ M
  test : ℕ → AuxiliaryTest n
  mem : ∀ k, ⟨n, test k⟩ ∈ thresholdFamily M B r₀
  boundary : BoundaryLists n
  fixed : ∀ k, (test k).boundary = boundary
  u : Fin n → ℝ
  L : Fin n → ℂ
  U : Fin n → ℂ
  converges : Tendsto (fun k => (test k).separatorTriples) atTop (𝓝 fun i => (u i, L i, U i))

private theorem test_of_boundary_eq (a : Σ m, AuxiliaryTest m) {C : BoundaryLists n}
    (h : (⟨a.1, a.2.boundary⟩ : Σ m, BoundaryLists m) = ⟨n, C⟩) :
    ∃ T : AuxiliaryTest n, a = ⟨n, T⟩ ∧ T.boundary = C := by
  rcases a with ⟨m, T⟩
  cases h
  exact ⟨T, rfl, rfl⟩

theorem IsAuxiliaryThreshold.exists_separatorLimits (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (F : ℕ → Σ m, AuxiliaryTest m)
    (hF : ∀ k, F k ∈ thresholdFamily M B r₀) :
    ∃ (n : ℕ) (φ : ℕ ↪o ℕ) (D : SeparatorLimits M B r₀ n),
      ∀ k, F (φ k) = ⟨n, D.test k⟩ := by
  obtain ⟨n, C, φ, _, hφ⟩ := BoundaryLists.exists_fixed_type_subseq
    (M := M) (b := leastBudget M B) (fun k => ⟨(F k).1, (F k).2.boundary⟩) (fun k => (hF k).1)
  choose T hT hC using fun k => test_of_boundary_eq (F (φ k)) (hφ k)
  have hm (k : ℕ) : ⟨n, T k⟩ ∈ thresholdFamily M B r₀ := by
    rw [← hT k]
    exact hF _
  have hc := isCompact_univ_pi fun _ : Fin n =>
    isCompact_separatorBox (separatorClearance M B r₀)
  obtain ⟨p, _, ψ, hψ, hp⟩ := hc.tendsto_subseq (x := fun k => (T k).separatorTriples)
    (fun k i _ => hr.separator_mem_box hw hM (hm k) i)
  exact ⟨n, (OrderEmbedding.ofStrictMono ψ hψ).comp φ, {
    threshold := hr
    prices := hw
    reserve := hM
    test := T ∘ ψ
    mem := fun k => hm (ψ k)
    boundary := C
    fixed := fun k => hC (ψ k)
    u := fun i => (p i).1
    L := fun i => (p i).2.1
    U := fun i => (p i).2.2
    converges := hp }, fun k => hT (ψ k)⟩

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

def subseq (φ : ℕ ↪o ℕ) : SeparatorLimits M B r₀ n where
  test := D.test ∘ φ
  mem k := D.mem (φ k)
  fixed k := D.fixed (φ k)
  converges := D.converges.comp φ.strictMono.tendsto_atTop
  __ := D

include D in
theorem pos : 0 < n := Nat.lt_of_succ_lt_succ (D.threshold.two_le_cells (D.mem 0))

theorem charge_eq : D.boundary.charge M = leastBudget M B := by
  rw [← D.fixed 0]
  exact D.threshold.charge_eq D.prices (D.mem 0)

include D in
theorem clearance_pos : 0 < separatorClearance M B r₀ :=
  D.threshold.separatorClearance_pos D.prices

theorem tendsto_u (i : Fin n) :
    Tendsto (fun k => ((D.test k).separator i).u) atTop (𝓝 (D.u i)) :=
  (D.converges.apply_nhds i).fst_nhds

theorem tendsto_L (i : Fin n) :
    Tendsto (fun k => ((D.test k).separator i).L) atTop (𝓝 (D.L i)) :=
  (D.converges.apply_nhds i).snd_nhds.fst_nhds

theorem tendsto_U (i : Fin n) :
    Tendsto (fun k => ((D.test k).separator i).U) atTop (𝓝 (D.U i)) :=
  (D.converges.apply_nhds i).snd_nhds.snd_nhds

theorem monotone_u : Monotone D.u := fun i j hij =>
  le_of_tendsto_of_tendsto' (D.tendsto_u i) (D.tendsto_u j) fun k =>
    (D.test k).strictMono_separator_u.monotone hij

theorem mem_box (i : Fin n) :
    (D.u i, D.L i, D.U i) ∈ separatorBox (separatorClearance M B r₀) :=
  (isCompact_separatorBox _).isClosed.mem_of_tendsto (D.converges.apply_nhds i)
    (.of_forall fun k => D.threshold.separator_mem_box D.prices D.reserve (D.mem k) i)

theorem interior (i : Fin n) : D.u i ∈ Ioo (0 : ℝ) 1 :=
  separatorBox_mark D.clearance_pos (D.mem_box i)

theorem lower (i : Fin n) : (D.L i).im ≤ 0 :=
  le_of_tendsto' (D.tendsto_L i).im fun k => ((D.test k).separator i).lower.le

theorem upper (i : Fin n) : 0 ≤ (D.U i).im :=
  ge_of_tendsto' (D.tendsto_U i).im fun k => ((D.test k).separator i).upper.le

theorem tendsto_separatorSumSq :
    Tendsto (fun k => (D.test k).separatorSumSq) atTop
      (𝓝 (∑ i, (‖D.U i‖ ^ 2 + ‖D.L i‖ ^ 2))) :=
  tendsto_finsetSum _ fun i _ =>
    ((D.tendsto_U i).norm.pow 2).add ((D.tendsto_L i).norm.pow 2)

theorem tendsto_dist_L (i : Fin n) :
    Tendsto (fun k => dist ((D.test k).separator i).L ((D.test k).separator i).u)
      atTop (𝓝 (dist (D.L i) (D.u i))) :=
  (D.tendsto_L i).dist (D.tendsto_u i).ofReal

theorem tendsto_dist_U (i : Fin n) :
    Tendsto (fun k => dist ((D.test k).separator i).U ((D.test k).separator i).u)
      atTop (𝓝 (dist (D.U i) (D.u i))) :=
  (D.tendsto_U i).dist (D.tendsto_u i).ofReal

theorem dist_mem (i : Fin n) :
    dist (D.L i) (D.u i) ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) ∧
      dist (D.U i) (D.u i) ∈
        Icc (separatorClearance M B r₀) (1 / (4 * separatorClearance M B r₀)) := by
  have h k := D.threshold.separator_dist_mem D.prices D.reserve (D.mem k) i
  exact ⟨isClosed_Icc.mem_of_tendsto (D.tendsto_dist_L i) (.of_forall fun k => (h k).1),
    isClosed_Icc.mem_of_tendsto (D.tendsto_dist_U i) (.of_forall fun k => (h k).2)⟩

theorem product_mem (i : Fin n) :
    dist (D.U i) (D.u i) * dist (D.L i) (D.u i) ∈
      Icc (separatorClearance M B r₀ ^ 2) (D.u i * (1 - D.u i)) := by
  have h k := D.threshold.separator_product_mem D.prices D.reserve (D.mem k) i
  have hp := (D.tendsto_dist_U i).mul (D.tendsto_dist_L i)
  have hu := D.tendsto_u i
  exact ⟨ge_of_tendsto' hp fun k => (h k).1,
    le_of_tendsto_of_tendsto' hp (hu.mul (hu.const_sub 1)) fun k => (h k).2⟩

theorem sbtw (i : Fin n) : Sbtw ℝ (D.L i) (D.u i : ℂ) (D.U i) := by
  obtain ⟨hl, hu⟩ := D.dist_mem i
  refine ⟨dist_add_dist_eq_iff.mp ?_, (dist_pos.mp (D.clearance_pos.trans_le hl.1)).symm,
    (dist_pos.mp (D.clearance_pos.trans_le hu.1)).symm⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((D.tendsto_dist_L i).add ((D.tendsto_u i).ofReal.dist (D.tendsto_U i)))
    ((D.tendsto_L i).dist (D.tendsto_U i)) (.of_forall fun k =>
      dist_add_dist_of_mem_segment
        (openSegment_subset_segment ℝ _ _ ((D.test k).separator i).onSide))

theorem ne (i : Fin n) : D.L i ≠ D.U i := (D.sbtw i).left_ne_right

theorem onSide (i : Fin n) : (D.u i : ℂ) ∈ openSegment ℝ (D.L i) (D.U i) := by
  rw [openSegment_eq_image_lineMap]
  exact (D.sbtw i).mem_image_Ioo

end SeparatorLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SeparatorLimits

open Set Filter AffineMap TerminalRefinement AuxiliaryDevelopment
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ} (D : SeparatorLimits M B r₀ n)
  {i j : Fin n} {X : ℂ}

theorem tendsto_sidePoint (i : Fin n) (t : ℝ) :
    Tendsto (fun k => lineMap ((D.test k).separator i).L ((D.test k).separator i).U t)
      atTop (𝓝 (lineMap (D.L i) (D.U i) t)) :=
  (D.tendsto_L i).lineMap (D.tendsto_U i) tendsto_const_nhds

theorem sideDet_nonpos_of_next (hij : i.succ = j.castSucc)
    (hx : X ∈ segment ℝ (D.L j) (D.U j)) : sideDet (D.L i) (D.U i) X ≤ 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hv := (D.tendsto_U i).sub (D.tendsto_L i)
  have hw := (D.tendsto_sidePoint j t).sub (D.tendsto_L i)
  refine le_of_tendsto' ((hv.re.mul hw.im).sub (hv.im.mul hw.re)) fun k => ?_
  apply (D.test k).sideDet_nonpos_of_mem_entry_cell i
  rw [hij]
  apply (D.test k).closedCut_succ_subset j.castSucc
  rw [(D.test k).closedCut_internal]
  exact lineMap_mem_segment ℝ _ _ ht

theorem sideDet_eq_zero_of_contact (hij : i.succ = j.castSucc)
    (hi : X ∈ line[ℝ, D.L i, D.U i]) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    sideDet (D.L i) (D.U i) (D.L j) = 0 ∧ sideDet (D.L i) (D.U i) (D.U j) = 0 := by
  rw [openSegment_eq_image_lineMap] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  have he := sideDet_eq_zero_of_mem_line hi
  rw [sideDet_lineMap] at he
  have hl := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le)
    (D.sideDet_nonpos_of_next hij (left_mem_segment ℝ _ _))
  have hu := mul_nonpos_of_nonneg_of_nonpos ht.1.le
    (D.sideDet_nonpos_of_next hij (right_mem_segment ℝ _ _))
  obtain ⟨hl', hu'⟩ := (add_eq_zero_iff_of_nonneg (α := ℝᵒᵈ) hl hu).mp he
  exact ⟨(mul_eq_zero.mp hl').resolve_left (sub_pos.mpr ht.2).ne',
    (mul_eq_zero.mp hu').resolve_left ht.1.ne'⟩

theorem transitDet_eq_zero_of_inter (hij : i.succ = j.castSucc)
    (hi : X ∈ openSegment ℝ (D.L i) (D.U i)) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    transitDet (D.U i - D.L i) (D.U j - D.L j) = 0 := by
  obtain ⟨hl, hu⟩ := D.sideDet_eq_zero_of_contact hij
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hi)).mem_affineSpan hj
  calc
    _ = sideDet (D.L i) (D.U i) (D.U j) - sideDet (D.L i) (D.U i) (D.L j) := by
      simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
      ring
    _ = 0 := by rw [hl, hu, sub_zero]

theorem line_eq_of_inter (hij : i.succ = j.castSucc)
    (hi : X ∈ openSegment ℝ (D.L i) (D.U i)) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    line[ℝ, D.L i, D.U i] = line[ℝ, D.L j, D.U j] := by
  open SegmentNormalization in
  have mem {Y : ℂ} (h : sideDet (D.L i) (D.U i) Y = 0) : Y ∈ line[ℝ, D.L i, D.U i] := by
    have hy := im_sub_im (D.L i) (D.U i) (D.L i) Y
    rw [toUnit_source, Complex.zero_im, sub_zero, ← sideDet, h, zero_div] at hy
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨(toUnit (D.L i) (D.U i) Y).re, toUnit_injective (D.ne i) ?_⟩
    rw [toUnit_lineMap (D.ne i)]
    exact Complex.ext rfl hy.symm
  obtain ⟨hl, hu⟩ := D.sideDet_eq_zero_of_contact hij
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hi)).mem_affineSpan hj
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (mem hl) (mem hu) (D.ne j)).symm

section

variable {α : Type*} [Zero α] [One α]

def withTips (p : Fin n → α) : Fin (n + 2) → α := Fin.cons 0 (Fin.snoc p 1)

@[simp] theorem withTips_zero (p : Fin n → α) : withTips p 0 = 0 := Fin.cons_zero _ _

@[simp] theorem withTips_last (p : Fin n → α) : withTips p (Fin.last _) = 1 := by
  rw [withTips, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem withTips_internal (p : Fin n → α) (i : Fin n) :
    withTips p i.castSucc.succ = p i := by
  rw [withTips, Fin.cons_succ, Fin.snoc_castSucc]

end

def fractionJourney (t : Fin n → ℝ) (k : ℕ) : Fin (n + 2) → ℂ :=
  withTips fun i => lineMap ((D.test k).separator i).L ((D.test k).separator i).U (t i)

theorem fractionJourney_mem {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc 0 1) (k : ℕ) :
    D.fractionJourney t k ∈ (D.test k).fullJourneys := by
  rw [(D.test k).mem_fullJourneys_iff, fractionJourney]
  refine ⟨withTips_zero _, withTips_last _, fun i => ?_⟩
  rw [withTips_internal]
  exact lineMap_mem_segment ℝ _ _ (ht i)

theorem tendsto_fractionJourney {t : Fin n → ℝ} {p : Fin n → ℂ}
    (hp : ∀ i, lineMap (D.L i) (D.U i) (t i) = p i) :
    Tendsto (D.fractionJourney t) atTop (𝓝 (withTips p)) := by
  refine tendsto_pi_nhds.mpr fun a => ?_
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · simp only [fractionJourney, withTips_zero]
    exact tendsto_const_nhds
  rcases Fin.eq_castSucc_or_eq_last b with ⟨i, rfl⟩ | rfl
  · simp only [fractionJourney, withTips_internal, ← hp i]
    exact D.tendsto_sidePoint i (t i)
  · simp only [Fin.succ_last, fractionJourney, withTips_last]
    exact tendsto_const_nhds

theorem journeyLength_ge_of_contact {p : Fin n → ℂ}
    (hp : ∀ i, p i ∈ segment ℝ (D.L i) (D.U i)) (hv : p i = D.L i ∨ p i = D.U i) :
    1 + 2 * separatorClearance M B r₀ ≤ journeyLength 0 (Fin.last n) (withTips p) := by
  simp only [segment_eq_image_lineMap, mem_image] at hp
  choose t ht he using hp
  have htip : t i = 0 ∨ t i = 1 := by
    have hinj := lineMap_injective ℝ (D.ne i)
    refine (or_congr hinj.eq_iff hinj.eq_iff).mp ?_
    rwa [he i, lineMap_apply_zero, lineMap_apply_one]
  have hlim := (continuous_journeyLength 0 (Fin.last n)).continuousAt.tendsto.comp
    (D.tendsto_fractionJourney he)
  refine ge_of_tendsto' hlim fun k =>
    journeyLength_ge_of_endpoint (r := i) D.prices D.reserve (D.mem k)
      (D.fractionJourney_mem ht k) ?_
  rw [fractionJourney, withTips_internal]
  rcases htip with h | h
  · exact .inl (by rw [h, lineMap_apply_zero])
  · exact .inr (by rw [h, lineMap_apply_one])

variable {x : Fin n → ℝ}

theorem monotone_withTips (hx : Monotone x) (hb : ∀ i, x i ∈ Icc 0 1) :
    Monotone (withTips x) := by
  suffices ∀ a b : Fin (n + 1), a = b → withTips x a.castSucc ≤ withTips x b.succ from
    Fin.monotone_iff_le_succ.mpr fun a => this a a rfl
  intro a b e
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  · rw [Fin.castSucc_zero, withTips_zero, withTips_internal]
    exact (hb j).1
  · rw [Fin.castSucc_zero, withTips_zero, Fin.succ_last, withTips_last]
    exact zero_le_one
  · rw [← Fin.succ_castSucc, withTips_internal, withTips_internal]
    exact hx (Fin.succ_le_castSucc_iff.mp e.le).le
  · rw [← Fin.succ_castSucc, withTips_internal, Fin.succ_last, withTips_last]
    exact (hb i).2

theorem journeyLength_of_monotone (hx : Monotone x) (hb : ∀ i, x i ∈ Icc 0 1) :
    journeyLength 0 (Fin.last n) (withTips fun i => (x i : ℂ)) = 1 := by
  have hcoe (a : Fin (n + 2)) :
      withTips (fun i => (x i : ℂ)) a = Complex.ofReal (withTips x a) := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · simp
    rcases Fin.eq_castSucc_or_eq_last b with ⟨i, rfl⟩ | rfl
    · rw [withTips_internal, withTips_internal]
    · simp
  have hsum := Fin.sum_Icc_sub (Fin.zero_le (Fin.last n)) (withTips x)
  rw [Fin.castSucc_zero, Fin.succ_last, withTips_zero, withTips_last, sub_zero] at hsum
  rw [journeyLength, ← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcoe, hcoe, Complex.isometry_ofReal.dist_eq, _root_.dist_comm, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (monotone_withTips hx hb a.castSucc_le_succ))]

theorem ne_endpoints_of_monotone (hx : Monotone x) (hb : ∀ i, x i ∈ Icc 0 1)
    (hs : ∀ i, (x i : ℂ) ∈ segment ℝ (D.L i) (D.U i)) (i : Fin n) :
    (x i : ℂ) ≠ D.L i ∧ (x i : ℂ) ≠ D.U i := by
  rw [← not_or]
  intro hv
  have h := D.journeyLength_ge_of_contact (p := fun j => (x j : ℂ)) hs hv
  rw [journeyLength_of_monotone hx hb] at h
  linarith only [D.clearance_pos, h]

end DelaunayDirect.SaturatedPrice.SeparatorLimits

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SeparatorLimits

open Set AffineMap TerminalRefinement

variable {M B n : ℕ} {r₀ : ℝ} (D : SeparatorLimits M B r₀ n) {i j f l h : Fin n}

private def Horizontal (i : Fin n) : Prop := (D.L i).im = (D.U i).im

private def leftEnd (i : Fin n) : ℝ := min (D.L i).re (D.U i).re

private def rightEnd (i : Fin n) : ℝ := max (D.L i).re (D.U i).re

private theorem re_ne (hi : D.Horizontal i) : (D.L i).re ≠ (D.U i).re :=
  fun e => D.ne i (Complex.ext e hi)

private theorem endpoints (hi : D.Horizontal i) :
    ((D.leftEnd i : ℂ) = D.L i ∧ (D.rightEnd i : ℂ) = D.U i) ∨
    ((D.leftEnd i : ℂ) = D.U i ∧ (D.rightEnd i : ℂ) = D.L i) := by
  have hl : (D.L i).im = 0 := le_antisymm (D.lower i) ((D.upper i).trans_eq hi.symm)
  have hu : (D.U i).im = 0 := hi.symm.trans hl
  unfold leftEnd rightEnd
  rcases le_total (D.L i).re (D.U i).re with he | he
  · rw [min_eq_left he, max_eq_right he]
    exact .inl ⟨Complex.ext rfl hl.symm, Complex.ext rfl hu.symm⟩
  · rw [min_eq_right he, max_eq_left he]
    exact .inr ⟨Complex.ext rfl hu.symm, Complex.ext rfl hl.symm⟩

private theorem intervals (hi : D.Horizontal i) :
    Complex.ofReal '' Ioo (D.leftEnd i) (D.rightEnd i) = openSegment ℝ (D.L i) (D.U i) ∧
    Complex.ofReal '' Icc (D.leftEnd i) (D.rightEnd i) = segment ℝ (D.L i) (D.U i) := by
  have hab : D.leftEnd i < D.rightEnd i := min_lt_max.mpr (D.re_ne hi)
  rw [ofReal_image_Ioo_eq_openSegment hab, ofReal_image_Icc_eq_segment hab.le]
  rcases D.endpoints hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    exact ⟨rfl, rfl⟩
  · rw [ha, hb]
    exact ⟨openSegment_symm _ _ _, segment_symm _ _ _⟩

private theorem mark_mem (hi : D.Horizontal i) :
    D.u i ∈ Ioo (D.leftEnd i) (D.rightEnd i) := by
  apply Complex.isometry_ofReal.injective.mem_set_image.mp
  rw [(D.intervals hi).1]
  exact D.onSide i

private theorem rightEnd_lt_one (hi : D.Horizontal i) (ha : D.leftEnd i < 0) :
    D.rightEnd i < 1 := by
  obtain ⟨hl, hu⟩ := D.mark_mem hi
  have hp := (D.product_mem i).2
  have hprod : dist (D.leftEnd i : ℂ) (D.u i) * dist (D.rightEnd i : ℂ) (D.u i) ≤
      D.u i * (1 - D.u i) := by
    rcases D.endpoints hi with ⟨he, he'⟩ | ⟨he, he'⟩
    · rwa [he, he', mul_comm]
    · rwa [he, he']
  rw [_root_.dist_comm (D.leftEnd i : ℂ), Complex.isometry_ofReal.dist_eq,
    Complex.isometry_ofReal.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hl), abs_of_pos (sub_pos.mpr hu)] at hprod
  have hlt : D.u i < D.u i - D.leftEnd i := lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ ha)
  have hs := (mul_lt_mul_of_pos_right hlt (sub_pos.mpr hu)).trans_le hprod
  exact (sub_lt_sub_iff_right _).mp ((mul_lt_mul_iff_right₀ (D.interior i).1).mp hs)

private theorem horizontal_iff_of_inter {X : ℂ} (hij : i.succ = j.castSucc)
    (hi : X ∈ openSegment ℝ (D.L i) (D.U i)) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    D.Horizontal i ↔ D.Horizontal j := by
  have hd := D.transitDet_eq_zero_of_inter hij hi hj
  simp only [transitDet, Complex.sub_re, Complex.sub_im] at hd
  unfold Horizontal
  constructor
  · intro he
    rw [he, sub_self, zero_mul, sub_zero] at hd
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr
      (D.re_ne he).symm))).symm
  · intro he
    rw [he, sub_self, mul_zero, zero_sub, neg_eq_zero] at hd
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr
      (D.re_ne he).symm))).symm

private theorem preceding_le (hij : i.succ = j.castSucc)
    (hi : ¬ D.Horizontal i) (hj : D.Horizontal j) : D.u i ≤ D.leftEnd j := by
  by_contra! hlt
  have hu := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
  apply hi
  refine (D.horizontal_iff_of_inter hij (D.onSide i) ?_).mpr hj
  rw [← (D.intervals hj).1]
  exact ⟨_, ⟨hlt, hu.trans_lt (D.mark_mem hj).2⟩, rfl⟩

private theorem le_following (hij : i.succ = j.castSucc)
    (hi : D.Horizontal i) (hj : ¬ D.Horizontal j) : D.rightEnd i ≤ D.u j := by
  by_contra! hlt
  have hu := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
  apply hj
  refine (D.horizontal_iff_of_inter hij ?_ (D.onSide j)).mp hi
  rw [← (D.intervals hi).1]
  exact ⟨_, ⟨(D.mark_mem hi).1.trans_le hu, hlt⟩, rfl⟩

private theorem le_of_lt_next {k : Fin n} (hij : i.succ = j.castSucc) (hk : k < j) : k ≤ i :=
  Fin.succ_le_succ_iff.mp ((Fin.succ_le_castSucc_iff.mpr hk).trans_eq hij.symm)

private theorem maximal_block {P : Fin n → Prop} (hex : ∃ i, P i) :
    ∃ f l : Fin n, f ≤ l ∧ (∀ i ∈ Icc f l, P i) ∧
      (∀ i : Fin n, i.succ = f.castSucc → ¬ P i) ∧
      (∀ j : Fin n, l.succ = j.castSucc → ¬ P j) := by
  obtain ⟨f, hf, hmin⟩ := Set.exists_min_image {i | P i} id (toFinite _) hex
  let ends := {l : Fin n | f ≤ l ∧ ∀ i ∈ Icc f l, P i}
  have hf' : f ∈ ends := ⟨le_rfl, by simpa using (show P f from hf)⟩
  obtain ⟨l, ⟨hfl, hb⟩, hmax⟩ := Set.exists_max_image ends id (toFinite _) ⟨f, hf'⟩
  refine ⟨f, l, hfl, hb, ?_, ?_⟩
  · exact fun i hi hp => (Fin.succ_le_castSucc_iff.mp hi.le).not_ge (hmin i hp)
  · intro j hj hp
    have hlj := Fin.succ_le_castSucc_iff.mp hj.le
    apply hlj.not_ge
    refine hmax j ⟨hfl.trans hlj.le, ?_⟩
    rintro i ⟨hfi, hij⟩
    rcases hij.eq_or_lt with rfl | hlt
    · exact hp
    · exact hb i ⟨hfi, le_of_lt_next hj hlt⟩

private theorem monotone_of_adjacent {x : Fin n → ℝ}
    (hx : ∀ i j : Fin n, i.succ = j.castSucc → x i ≤ x j) : Monotone x := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact Fin.monotone_iff_le_succ.mpr fun i => hx _ _ (Fin.succ_castSucc i)

private theorem no_left_contact (hfh : f ≤ h)
    (hb : ∀ i ∈ Icc f h, D.Horizontal i)
    (hprev : ∀ i : Fin n, i.succ = f.castSucc → ¬ D.Horizontal i)
    (ha : 0 ≤ D.leftEnd h) (hfirst : ∀ i ∈ Ico f h, D.leftEnd i < 0) : False := by
  have hle (i) (hi : i ∈ Icc f h) : D.leftEnd i ≤ D.leftEnd h := by
    rcases hi.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hfirst i ⟨hi.1, hlt⟩).le.trans ha
  let x (i : Fin n) := if i ∈ Icc f h then min (D.u i) (D.leftEnd h) else D.u i
  have hx : Monotone x := by
    apply monotone_of_adjacent
    intro i j hij
    have hij' := Fin.succ_le_castSucc_iff.mp hij.le
    have hu := D.monotone_u hij'.le
    dsimp only [x]
    by_cases hj : j ∈ Icc f h
    · rw [if_pos hj]
      split
      · exact min_le_min hu le_rfl
      · rename_i hi
        have he : j = f := le_antisymm (le_of_not_gt fun hfj =>
          hi ⟨le_of_lt_next hij hfj, hij'.le.trans hj.2⟩) hj.1
        subst j
        exact le_min hu ((D.preceding_le hij (hprev i hij) (hb f hj)).trans (hle f hj))
    · rw [if_neg hj]
      split
      · exact (min_le_left _ _).trans hu
      · exact hu
  have hs (i) : x i ∈ Icc 0 1 ∧ (x i : ℂ) ∈ segment ℝ (D.L i) (D.U i) := by
    dsimp only [x]
    split
    · rename_i hi
      obtain ⟨hl, hu⟩ := D.mark_mem (hb i hi)
      rw [← (D.intervals (hb i hi)).2]
      exact ⟨⟨le_min (D.interior i).1.le ha, (min_le_left _ _).trans (D.interior i).2.le⟩,
        ⟨_, ⟨le_min hl.le (hle i hi), (min_le_left _ _).trans hu.le⟩, rfl⟩⟩
    · exact ⟨Ioo_subset_Icc_self (D.interior i), (D.sbtw i).wbtw.mem_segment⟩
  have hh := hb h (right_mem_Icc.mpr hfh)
  apply not_or.mpr (D.ne_endpoints_of_monotone hx (fun i => (hs i).1) (fun i => (hs i).2) h)
  dsimp only [x]
  rw [if_pos (right_mem_Icc.mpr hfh), min_eq_right (D.mark_mem hh).1.le]
  exact (D.endpoints hh).imp And.left And.left

private theorem no_right_contact (hl : D.Horizontal l)
    (hnext : ∀ j : Fin n, l.succ = j.castSucc → ¬ D.Horizontal j)
    (ha : D.leftEnd l < 0) : False := by
  let x (i : Fin n) := if i = l then D.rightEnd l else D.u i
  have hu := (D.mark_mem hl).2
  have hx : Monotone x := by
    apply monotone_of_adjacent
    intro i j hij
    have hij' := Fin.succ_le_castSucc_iff.mp hij.le
    dsimp only [x]
    by_cases hi : i = l
    · subst i
      rw [if_pos rfl, if_neg hij'.ne']
      exact D.le_following hij hl (hnext j hij)
    · rw [if_neg hi]
      split
      · rename_i hj
        subst j
        exact (D.monotone_u hij'.le).trans hu.le
      · exact D.monotone_u hij'.le
  have hs (i) : x i ∈ Icc 0 1 ∧ (x i : ℂ) ∈ segment ℝ (D.L i) (D.U i) := by
    dsimp only [x]
    split
    · rename_i hi
      subst i
      rw [← (D.intervals hl).2]
      exact ⟨⟨((D.interior l).1.trans hu).le, (D.rightEnd_lt_one hl ha).le⟩,
        ⟨_, right_mem_Icc.mpr ((D.mark_mem hl).1.trans hu).le, rfl⟩⟩
    · exact ⟨Ioo_subset_Icc_self (D.interior i), (D.sbtw i).wbtw.mem_segment⟩
  apply not_or.mpr (D.ne_endpoints_of_monotone hx (fun i => (hs i).1) (fun i => (hs i).2) l)
  dsimp only [x]
  rw [if_pos rfl]
  exact (D.endpoints hl).symm.imp And.right And.right

theorem nonhorizontal (i : Fin n) : (D.L i).im ≠ (D.U i).im := by
  intro hi
  obtain ⟨f, l, hfl, hb, hprev, hnext⟩ := maximal_block (P := D.Horizontal) ⟨i, hi⟩
  let s := {j ∈ Icc f l | 0 ≤ D.leftEnd j}
  by_cases hs : s.Nonempty
  · obtain ⟨h, ⟨hh, ha⟩, hmin⟩ := Set.exists_min_image s id (toFinite _) hs
    apply D.no_left_contact hh.1 (fun j hj => hb j ⟨hj.1, hj.2.trans hh.2⟩) hprev ha
    rintro j ⟨hfj, hjh⟩
    exact lt_of_not_ge fun hj => hjh.not_ge (hmin j ⟨⟨hfj, hjh.le.trans hh.2⟩, hj⟩)
  · exact D.no_right_contact (hb l (right_mem_Icc.mpr hfl)) hnext
      (lt_of_not_ge fun ha => hs ⟨l, right_mem_Icc.mpr hfl, ha⟩)

theorem heights (i : Fin n) : (D.L i).im < 0 ∧ 0 < (D.U i).im := by
  obtain ⟨d, ⟨hp, _⟩, _⟩ := Separator.existsUnique_of_crossing
    (D.interior i) (D.onSide i) (D.nonhorizontal i)
  rcases Sym2.eq_iff.mp hp with ⟨hl, hu⟩ | ⟨hl, _⟩
  · rw [← hl, ← hu]
    exact ⟨d.lower, d.upper⟩
  · exact (d.lower.not_ge (hl.symm ▸ D.upper i)).elim

theorem height_pos (i : Fin n) : 0 < (D.U i).im - (D.L i).im :=
  sub_pos.mpr ((D.heights i).1.trans (D.heights i).2)

def separator (i : Fin n) : Separator where
  L := D.L i
  U := D.U i
  u := D.u i
  lower := (D.heights i).1
  upper := (D.heights i).2
  interior := D.interior i
  onSide := D.onSide i

end DelaunayDirect.SaturatedPrice.SeparatorLimits

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Filter
open scoped ComplexConjugate Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace AuxiliaryDevelopment

theorem exists_incident_separator (hn : 0 < n) (i : Fin (n + 1)) :
    ∃ j : Fin n, i = j.castSucc ∨ i = j.succ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact ⟨⟨0, hn⟩, .inl rfl⟩
  · exact ⟨j, .inr rfl⟩

variable (D : AuxiliaryDevelopment n) {i : Fin (n + 1)} {j : Fin n}

theorem separator_vertices (h : i = j.castSucc ∨ i = j.succ) :
    (D.separator j).L ∈ range (D.cell i).vertex ∧
      (D.separator j).U ∈ range (D.cell i).vertex := by
  rcases h with rfl | rfl
  · exact ⟨⟨_, (D.exit_endpoints j).1⟩, ⟨_, (D.exit_endpoints j).2⟩⟩
  · exact ⟨⟨_, (D.entry_endpoints j).2⟩, ⟨_, (D.entry_endpoints j).1⟩⟩

theorem center_equation (h : i = j.castSucc ∨ i = j.succ) :
    2 * (conj (D.cell i).center * ((D.separator j).U - (D.separator j).L)).re =
      ‖(D.separator j).U‖ ^ 2 - ‖(D.separator j).L‖ ^ 2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := D.separator_vertices h
  rw [← (D.cell i).interpolant_sub, ← ha, ← hb, (D.cell i).interpolant_vertex,
    (D.cell i).interpolant_vertex]

theorem separator_dist_center (h : i = j.castSucc ∨ i = j.succ) :
    dist (D.separator j).L (D.cell i).center = (D.cell i).radius ∧
      dist (D.separator j).U (D.cell i).center = (D.cell i).radius := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := D.separator_vertices h
  rw [← ha, ← hb]
  exact ⟨(D.cell i).dist_vertex_center a, (D.cell i).dist_vertex_center b⟩

end AuxiliaryDevelopment

namespace Separator

variable (d : Separator)

def centerImBound : ℝ :=
  (|(‖d.U‖ ^ 2 - ‖d.L‖ ^ 2) / 2| + |d.U.re - d.L.re|) / (d.U.im - d.L.im)

theorem abs_center_im_le {o : ℂ} (hr : o.re ∈ Icc (0 : ℝ) 1)
    (he : 2 * (conj o * (d.U - d.L)).re = ‖d.U‖ ^ 2 - ‖d.L‖ ^ 2) :
    |o.im| ≤ d.centerImBound := by
  have him : o.im * (d.U.im - d.L.im) =
      (‖d.U‖ ^ 2 - ‖d.L‖ ^ 2) / 2 - o.re * (d.U.re - d.L.re) := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im] at he
    linarith only [he]
  rw [centerImBound, le_div_iff₀ d.height_pos, ← abs_of_pos d.height_pos, ← abs_mul, him]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hr.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hr.2

end Separator

theorem IsAuxiliaryThreshold.radius_mem (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) {T : AuxiliaryTest n}
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) (i : Fin (n + 1)) :
    (T.cell i).radius ∈ Icc (separatorClearance M B r₀)
      (1 + 1 / (4 * separatorClearance M B r₀) + ‖(T.cell i).center‖) := by
  obtain ⟨j, hj⟩ := AuxiliaryDevelopment.exists_incident_separator
    (Nat.lt_of_succ_lt_succ (hr.two_le_cells hT)) i
  obtain ⟨hl, hu⟩ := T.separator_dist_center hj
  constructor
  · have h := (hr.separator_length_mem hw hM hT j).1.trans
      (dist_triangle_right _ _ (T.cell i).center)
    rw [hl, hu, ← two_mul] at h
    exact (mul_le_mul_iff_right₀ two_pos).mp h
  · rw [← hl]
    exact (dist_le_norm_add_norm _ _).trans
      (add_le_add (hr.separator_norm_le hw hM hT j).1 le_rfl)

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem tendsto_centerImBound (j : Fin n) :
    Tendsto (fun k => ((D.test k).separator j).centerImBound) atTop
      (𝓝 (D.separator j).centerImBound) := by
  have hu := D.tendsto_U j
  have hl := D.tendsto_L j
  have hs := ((hu.norm.pow 2).sub (hl.norm.pow 2)).div_const 2
  exact (hs.abs.add (hu.re.sub hl.re).abs).div (hu.im.sub hl.im) (D.height_pos j).ne'

theorem exists_center_im_bound :
    ∃ A : ℝ, ∀ k i, |((D.test k).cell i).center.im| ≤ A := by
  choose b hb using fun j => (D.tendsto_centerImBound j).bddAbove_range
  obtain ⟨A, hA⟩ := Finite.exists_le b
  refine ⟨A, fun k i => ?_⟩
  obtain ⟨j, hj⟩ := AuxiliaryDevelopment.exists_incident_separator D.pos i
  have hr := (D.test k).center_re_mem (fun r => ((D.test k).strictlyLegal r).le) i
  have hi := ((D.test k).separator j).abs_center_im_le hr ((D.test k).center_equation hj)
  exact hi.trans ((hb j (mem_range_self k)).trans (hA j))

theorem exists_center_norm_bound :
    ∃ A : ℝ, ∀ k i, ‖((D.test k).cell i).center‖ ≤ A := by
  obtain ⟨A, hA⟩ := D.exists_center_im_bound
  refine ⟨1 + A, fun k i => ?_⟩
  have hr := (D.test k).center_re_mem (fun r => ((D.test k).strictlyLegal r).le) i
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (hA k i))
  exact (abs_of_nonneg hr.1).trans_le hr.2

theorem exists_circle_bounds :
    ∃ R : ℝ, 0 < R ∧ ∀ k,
      (∀ i, ‖((D.test k).cell i).center‖ ≤ R ∧
        ((D.test k).cell i).radius ∈ Icc (separatorClearance M B r₀) R ∧
        ∀ z ∈ ((D.test k).cell i).hull, ‖z‖ ≤ R) ∧
      ∀ v, ‖(D.test k).develop v‖ ≤ R := by
  obtain ⟨A, hA⟩ := D.exists_center_norm_bound
  let R := 1 + 1 / (4 * separatorClearance M B r₀) + A
  have ha := (norm_nonneg _).trans (hA 0 0)
  have hR : 0 < R := by
    have hc := D.clearance_pos
    unfold R
    positivity
  refine ⟨A + R, add_pos_of_nonneg_of_pos ha hR, fun k => ?_⟩
  have hr (i) : ((D.test k).cell i).radius ∈ Icc (separatorClearance M B r₀) R :=
    Icc_subset_Icc le_rfl (add_le_add le_rfl (hA k i))
      (D.threshold.radius_mem D.prices D.reserve (D.mem k) i)
  have hull (i) (z) (hz : z ∈ ((D.test k).cell i).hull) : ‖z‖ ≤ A + R :=
    (norm_le_of_mem_closedBall (((D.test k).cell i).hull_subset_closedBall hz)).trans
      (add_le_add (hA k i) (hr i).2)
  refine ⟨fun i => ⟨(hA k i).trans (le_add_of_nonneg_right hR.le),
    ⟨(hr i).1, (hr i).2.trans (le_add_of_nonneg_left ha)⟩, hull i⟩, fun v => ?_⟩
  obtain ⟨i, a, rfl⟩ := (D.test k).exists_vertexMap v
  rw [(D.test k).develop_vertexMap]
  exact hull i _ (((D.test k).cell i).vertex_mem a)

end SeparatorLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Filter Metric Real TerminalRefinement
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace BoundaryLists

variable (C : BoundaryLists n) (i : Fin (n + 1))

def cellSize : ℕ :=
  C.lowerSteps i + C.upperSteps i +
    ((if i = 0 then 0 else 1) + (if i = Fin.last n then 0 else 1))

abbrev CellVertex := Fin (C.cellSize i)

instance instNeZeroCellSize : NeZero (C.cellSize i) := by
  have := C.advance i
  unfold cellSize
  exact NeZero.of_pos (by omega)

end BoundaryLists

private theorem count_of_none_iff {a : Option Separator} {p : Prop} [Decidable p]
    (h : a = none ↔ p) : a.isSome.toNat = if p then 0 else 1 := by
  cases a <;> simp_all

theorem AuxiliaryDevelopment.cellSize_eq (A : AuxiliaryDevelopment n) (i : Fin (n + 1)) :
    A.boundary.cellSize i = (A.cell i).n + 1 := by
  rw [← (A.cell i).steps_total, AuxiliaryCell.separatorCount,
    count_of_none_iff (A.entry_none_iff i), count_of_none_iff (A.exit_none_iff i)]
  rfl

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem cellSize_eq (k : ℕ) (i : Fin (n + 1)) :
    D.boundary.cellSize i = ((D.test k).cell i).n + 1 := by
  rw [← D.fixed k, (D.test k).cellSize_eq]

def cellIndex (k : ℕ) (i : Fin (n + 1)) :
    D.boundary.CellVertex i ≃o ((D.test k).cell i).Vertex :=
  Fin.castOrderIso (D.cellSize_eq k i)

@[simp] theorem cellIndex_add_one (k : ℕ) (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    D.cellIndex k i (x + 1) = D.cellIndex k i x + 1 := by
  simp only [Fin.ext_iff, Fin.coe_orderIso_apply, Fin.val_add, Fin.val_one', D.cellSize_eq k i]

def boundaryIndex (k : ℕ) : D.boundary.Vertex ≃o (D.test k).boundary.Vertex :=
  Fin.castOrderIso (congrArg (fun C : BoundaryLists n => C.L + C.U) (D.fixed k).symm)

end SeparatorLimits

structure CellLimits (D : SeparatorLimits M B r₀ n) where
  entry : ∀ i, D.boundary.CellVertex i
  exit : ∀ i, D.boundary.CellVertex i
  vertexMap : ∀ i, D.boundary.CellVertex i → D.boundary.Vertex
  index_entry : ∀ k i, D.cellIndex k i (entry i) = ((D.test k).cell i).entry
  index_exit : ∀ k i, D.cellIndex k i (exit i) = ((D.test k).cell i).exit
  index_vertexMap : ∀ k i x, D.boundaryIndex k (vertexMap i x) =
    (D.test k).vertexMap i (D.cellIndex k i x)
  develop : D.boundary.Vertex → ℂ
  center : Fin (n + 1) → ℂ
  radius : Fin (n + 1) → ℝ
  gap : ∀ i, D.boundary.CellVertex i → ℝ
  tendsto_develop : Tendsto (fun k v => (D.test k).develop (D.boundaryIndex k v))
    atTop (𝓝 develop)
  tendsto_center : ∀ i, Tendsto (fun k => ((D.test k).cell i).center) atTop (𝓝 (center i))
  tendsto_radius : ∀ i, Tendsto (fun k => ((D.test k).cell i).radius) atTop (𝓝 (radius i))
  tendsto_gap : ∀ i x, Tendsto
    (fun k => TerminalRefinement.gap ((D.test k).cell i).θ (D.cellIndex k i x))
    atTop (𝓝 (gap i x))

theorem SeparatorLimits.exists_cellLimits (D : SeparatorLimits M B r₀ n) :
    ∃ φ : ℕ ↪o ℕ, Nonempty (CellLimits (D.subseq φ)) := by
  classical
  let f (k : ℕ) (i : Fin (n + 1)) :=
    ((D.cellIndex k i).symm ((D.test k).cell i).entry,
     (D.cellIndex k i).symm ((D.test k).cell i).exit,
     fun x => (D.boundaryIndex k).symm ((D.test k).vertexMap i (D.cellIndex k i x)))
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  let σ := Nat.orderEmbeddingOfSet (f ⁻¹' {a})
  have hσ (k : ℕ) : f (σ k) = a := (Nat.Subtype.ofNat (f ⁻¹' {a}) k).property
  obtain ⟨R, _, hR⟩ := D.exists_circle_bounds
  have hV := isCompact_univ_pi fun _ : D.boundary.Vertex => isCompact_closedBall (0 : ℂ) R
  have hC := isCompact_univ_pi fun i : Fin (n + 1) =>
    (isCompact_closedBall (0 : ℂ) R).prod
      ((isCompact_Icc (a := separatorClearance M B r₀) (b := R)).prod
        (isCompact_univ_pi fun _ : D.boundary.CellVertex i =>
          isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))
  let coords (k : ℕ) :=
    (fun v => (D.test k).develop (D.boundaryIndex k v),
     fun i => (((D.test k).cell i).center, ((D.test k).cell i).radius,
       fun x => gap ((D.test k).cell i).θ (D.cellIndex k i x)))
  obtain ⟨⟨p, c⟩, _, τ, hτ, ht⟩ := (hV.prod hC).tendsto_subseq (x := coords ∘ σ) (by
    intro j
    let k := σ j
    refine ⟨fun v _ => mem_closedBall.mpr ?_, fun i _ => ?_⟩
    · exact (dist_zero_right _).trans_le ((hR k).2 _)
    · obtain ⟨ho, hr, _⟩ := (hR k).1 i
      exact ⟨mem_closedBall.mpr ((dist_zero_right _).trans_le ho), hr, fun x _ =>
        Ioo_subset_Icc_self (((D.test k).cell i).ordered.gap_mem (D.cellIndex k i x))⟩)
  let φ := (OrderEmbedding.ofStrictMono τ hτ).comp σ
  have hf (k : ℕ) (i : Fin (n + 1)) : f (φ k) i = a i := congrFun (hσ (τ k)) i
  refine ⟨φ, ⟨{
    entry := fun i => (a i).1
    exit := fun i => (a i).2.1
    vertexMap := fun i => (a i).2.2
    index_entry := fun k i => ?_
    index_exit := fun k i => ?_
    index_vertexMap := fun k i x => ?_
    develop := p
    center := fun i => (c i).1
    radius := fun i => (c i).2.1
    gap := fun i => (c i).2.2
    tendsto_develop := ht.fst_nhds
    tendsto_center := fun i => (ht.snd_nhds.apply_nhds i).fst_nhds
    tendsto_radius := fun i => (ht.snd_nhds.apply_nhds i).snd_nhds.fst_nhds
    tendsto_gap := fun i x => (ht.snd_nhds.apply_nhds i).snd_nhds.snd_nhds.apply_nhds x
  }⟩⟩
  · exact ((D.cellIndex (φ k) i).symm_apply_eq.mp (congrArg Prod.fst (hf k i))).symm
  · exact ((D.cellIndex (φ k) i).symm_apply_eq.mp (congrArg (·.2.1) (hf k i))).symm
  · exact ((D.boundaryIndex (φ k)).symm_apply_eq.mp (congrArg (·.2.2 x) (hf k i))).symm

theorem IsAuxiliaryThreshold.exists_cellLimits (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (F : ℕ → Σ m, AuxiliaryTest m)
    (hF : ∀ k, F k ∈ thresholdFamily M B r₀) :
    ∃ (n : ℕ) (φ : ℕ ↪o ℕ) (D : SeparatorLimits M B r₀ n),
      Nonempty (CellLimits D) ∧ ∀ k, F (φ k) = ⟨n, D.test k⟩ := by
  obtain ⟨n, φ, D, hφ⟩ := hr.exists_separatorLimits hw hM F hF
  obtain ⟨ψ, hψ⟩ := D.exists_cellLimits
  exact ⟨n, ψ.comp φ, D.subseq ψ, hψ, fun k => hφ (ψ k)⟩

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem entry_ne_exit (i : Fin (n + 1)) : C.entry i ≠ C.exit i := by
  intro h
  apply ((D.test 0).cell i).entry_ne_exit
  rw [← C.index_entry, ← C.index_exit, h]

theorem exists_vertexMap (v : D.boundary.Vertex) : ∃ i x, C.vertexMap i x = v := by
  obtain ⟨i, x, hx⟩ := (D.test 0).exists_vertexMap (D.boundaryIndex 0 v)
  refine ⟨i, (D.cellIndex 0 i).symm x, (D.boundaryIndex 0).injective ?_⟩
  rw [C.index_vertexMap, OrderIso.apply_symm_apply, hx]

def vertex (i : Fin (n + 1)) (x : D.boundary.CellVertex i) : ℂ := C.develop (C.vertexMap i x)

theorem tendsto_vertex (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    Tendsto (fun k => ((D.test k).cell i).vertex (D.cellIndex k i x)) atTop
      (𝓝 (C.vertex i x)) := by
  refine (C.tendsto_develop.apply_nhds (C.vertexMap i x)).congr fun k => ?_
  rw [C.index_vertexMap, (D.test k).develop_vertexMap]

theorem source_eq : C.vertex 0 (C.entry 0) = 0 := by
  refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) tendsto_const_nhds fun k => ?_
  rw [C.index_entry, ← (D.test k).develop_vertexMap, (D.test k).vertexMap_source,
    (D.test k).develop_source]

theorem target_eq : C.vertex (Fin.last n) (C.exit (Fin.last n)) = 1 := by
  refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) tendsto_const_nhds fun k => ?_
  rw [C.index_exit, ← (D.test k).develop_vertexMap, (D.test k).vertexMap_target,
    (D.test k).develop_target]

theorem exit_endpoints (j : Fin n) :
    C.vertex j.castSucc (C.exit j.castSucc) = D.L j ∧
      C.vertex j.castSucc (C.exit j.castSucc + 1) = D.U j := by
  constructor
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_L j) fun k => ?_
    rw [C.index_exit]
    exact ((D.test k).exit_endpoints j).1
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_U j) fun k => ?_
    rw [D.cellIndex_add_one, C.index_exit]
    exact ((D.test k).exit_endpoints j).2

theorem entry_endpoints (j : Fin n) :
    C.vertex j.succ (C.entry j.succ) = D.U j ∧
      C.vertex j.succ (C.entry j.succ + 1) = D.L j := by
  constructor
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_U j) fun k => ?_
    rw [C.index_entry]
    exact ((D.test k).entry_endpoints j).1
  · refine tendsto_nhds_unique_of_forall (C.tendsto_vertex _ _) (D.tendsto_L j) fun k => ?_
    rw [D.cellIndex_add_one, C.index_entry]
    exact ((D.test k).entry_endpoints j).2

theorem radius_ge (i : Fin (n + 1)) : separatorClearance M B r₀ ≤ C.radius i :=
  ge_of_tendsto' (C.tendsto_radius i) fun k =>
    (D.threshold.radius_mem D.prices D.reserve (D.mem k) i).1

theorem radius_pos (i : Fin (n + 1)) : 0 < C.radius i :=
  D.clearance_pos.trans_le (C.radius_ge i)

theorem dist_vertex_center (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    dist (C.vertex i x) (C.center i) = C.radius i :=
  tendsto_nhds_unique_of_forall ((C.tendsto_vertex i x).dist (C.tendsto_center i))
    (C.tendsto_radius i) fun k => ((D.test k).cell i).dist_vertex_center _

theorem gap_mem (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    C.gap i x ∈ Icc 0 (2 * π) :=
  isClosed_Icc.mem_of_tendsto (C.tendsto_gap i x) (.of_forall fun k =>
    Ioo_subset_Icc_self (((D.test k).cell i).ordered.gap_mem _))

theorem sum_gap (i : Fin (n + 1)) : ∑ x, C.gap i x = 2 * π := by
  refine tendsto_nhds_unique_of_forall (tendsto_finsetSum _ fun x _ => C.tendsto_gap i x)
    tendsto_const_nhds fun k => ?_
  exact (Equiv.sum_comp (D.cellIndex k i).toEquiv
    (TerminalRefinement.gap ((D.test k).cell i).θ)).trans
    (TerminalRefinement.sum_gap _)

theorem rotate_gap (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    circleMap 0 1 (C.gap i x) * (C.vertex i x - C.center i) =
      C.vertex i (x + 1) - C.center i := by
  have hg : Tendsto (fun k => circleMap 0 1
      (TerminalRefinement.gap ((D.test k).cell i).θ (D.cellIndex k i x)))
      atTop (𝓝 (circleMap 0 1 (C.gap i x))) := by
    simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using
      ((C.tendsto_gap i x).ofReal.mul_const Complex.I).cexp
  have hv (y) := (C.tendsto_vertex i y).sub (C.tendsto_center i)
  refine tendsto_nhds_unique_of_forall (hg.mul (hv x)) (hv (x + 1)) fun k => ?_
  rw [D.cellIndex_add_one]
  exact ((D.test k).cell i).rotate_gap _

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect

open Set Filter Real
open scoped Topology

namespace TerminalRefinement

theorem gap_mem_of_chord_ge {ρ g R ℓ : ℝ} (hR : 0 < R) (hρ : ρ ∈ Icc 0 R)
    (hg : g ∈ Icc 0 (2 * π)) (hl : ℓ ≤ chord ρ g) :
    g ∈ Icc (ℓ / R) (2 * π - ℓ / R) := by
  have h (x : ℝ) (hx : 0 ≤ x) (he : chord ρ x = chord ρ g) : ℓ / R ≤ x :=
    (div_le_iff₀' hR).mpr <| calc
      ℓ ≤ chord ρ x := hl.trans_eq he.symm
      _ ≤ ρ * x := chord_le_arc hρ.1 hx
      _ ≤ R * x := mul_le_mul_of_nonneg_right hρ.2 hx
  refine ⟨h g hg.1 rfl, le_sub_comm.mp (h _ (sub_nonneg.mpr hg.2) ?_)⟩
  rw [chord, sub_div, mul_div_cancel_left₀ _ two_ne_zero, sin_pi_sub, chord]

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem exists_separator_gap_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k (j : Fin n),
      gap ((D.test k).cell j.castSucc).θ ((D.test k).cell j.castSucc).exit ∈
        Icc δ (2 * π - δ) ∧
      gap ((D.test k).cell j.succ).θ ((D.test k).cell j.succ).entry ∈
        Icc δ (2 * π - δ) := by
  obtain ⟨R, hR, hb⟩ := D.exists_circle_bounds
  refine ⟨2 * separatorClearance M B r₀ / R, div_pos (mul_pos two_pos D.clearance_pos) hR,
    fun k j => ?_⟩
  have hl := (D.threshold.separator_length_mem D.prices D.reserve (D.mem k) j).1
  have hr (i) : ((D.test k).cell i).radius ∈ Icc 0 R :=
    ⟨((D.test k).cell i).radius_pos.le, ((hb k).1 i).2.1.2⟩
  have hg (i) (x) := Ioo_subset_Icc_self (((D.test k).cell i).ordered.gap_mem x)
  obtain ⟨he, ha⟩ := (D.test k).separator_chords j
  exact ⟨gap_mem_of_chord_ge hR (hr _) (hg _ _) (hl.trans_eq he.symm),
    gap_mem_of_chord_ge hR (hr _) (hg _ _) (hl.trans_eq ha.symm)⟩

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem dist_eq_chord (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    dist (C.vertex i x) (C.vertex i (x + 1)) = chord (C.radius i) (C.gap i x) := by
  have hs := (continuous_sin.tendsto _).comp ((C.tendsto_gap i x).div_const 2)
  refine tendsto_nhds_unique_of_forall ((C.tendsto_vertex i x).dist (C.tendsto_vertex i (x + 1)))
    (((C.tendsto_radius i).const_mul 2).mul hs) fun k => ?_
  rw [D.cellIndex_add_one]
  exact ((D.test k).cell i).ordered.dist_eq_chord _ ((D.test k).cell i).radius_pos _

theorem tendsto_exit_gap (j : Fin n) :
    Tendsto (fun k => TerminalRefinement.gap ((D.test k).cell j.castSucc).θ
      ((D.test k).cell j.castSucc).exit) atTop (𝓝 (C.gap j.castSucc (C.exit j.castSucc))) := by
  refine (C.tendsto_gap _ _).congr fun k => ?_
  rw [C.index_exit]

theorem tendsto_entry_gap (j : Fin n) :
    Tendsto (fun k => TerminalRefinement.gap ((D.test k).cell j.succ).θ
      ((D.test k).cell j.succ).entry) atTop (𝓝 (C.gap j.succ (C.entry j.succ))) := by
  refine (C.tendsto_gap _ _).congr fun k => ?_
  rw [C.index_entry]

theorem separator_gaps_mem (j : Fin n) :
    C.gap j.castSucc (C.exit j.castSucc) ∈ Ioo 0 (2 * π) ∧
      C.gap j.succ (C.entry j.succ) ∈ Ioo 0 (2 * π) := by
  obtain ⟨δ, hδ, h⟩ := D.exists_separator_gap_bound
  have hs : Icc δ (2 * π - δ) ⊆ Ioo 0 (2 * π) := Icc_subset_Ioo hδ (sub_lt_self _ hδ)
  exact ⟨hs (isClosed_Icc.mem_of_tendsto (C.tendsto_exit_gap j) (.of_forall fun k => (h k j).1)),
    hs (isClosed_Icc.mem_of_tendsto (C.tendsto_entry_gap j) (.of_forall fun k => (h k j).2))⟩

theorem exists_gap_mem_Ioo (i : Fin (n + 1)) :
    ∃ x, C.gap i x ∈ Ioo 0 (2 * π) := by
  obtain ⟨j, rfl | rfl⟩ := AuxiliaryDevelopment.exists_incident_separator D.pos i
  · exact ⟨_, (C.separator_gaps_mem j).1⟩
  · exact ⟨_, (C.separator_gaps_mem j).2⟩

theorem gap_lt_two_pi (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    C.gap i x < 2 * π := by
  obtain ⟨y, hy⟩ := C.exists_gap_mem_Ioo i
  by_cases h : y = x
  · exact h ▸ hy.2
  rw [← C.sum_gap i]
  exact Finset.single_lt_sum h (Finset.mem_univ _) (Finset.mem_univ _) hy.1
    fun z _ _ => (C.gap_mem i z).1

theorem dist_eq_zero_iff (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    dist (C.vertex i x) (C.vertex i (x + 1)) = 0 ↔ C.gap i x = 0 := by
  rw [C.dist_eq_chord]
  constructor
  · intro h
    exact ((C.gap_mem i x).1.eq_or_lt.resolve_right fun hx =>
      (chord_pos (C.radius_pos i) ⟨hx, C.gap_lt_two_pi i x⟩).ne' h).symm
  · intro h
    simp [h, chord]

theorem vertex_eq_succ_iff (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    C.vertex i x = C.vertex i (x + 1) ↔ C.gap i x = 0 :=
  dist_eq_zero.symm.trans (C.dist_eq_zero_iff i x)

def sideMap (i : Fin (n + 1)) (x : D.boundary.CellVertex i) : Sym2 D.boundary.Vertex :=
  s(C.vertexMap i x, C.vertexMap i (x + 1))

theorem index_sideMap (k : ℕ) (i : Fin (n + 1)) (x : D.boundary.CellVertex i) :
    Sym2.map (D.boundaryIndex k) (C.sideMap i x) =
      (D.test k).sideMap i (D.cellIndex k i x) := by
  rw [sideMap, Sym2.map_mk, C.index_vertexMap, C.index_vertexMap, D.cellIndex_add_one]
  rfl

end CellLimits

end SaturatedPrice

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Real EuclideanGeometry

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n}

namespace CellLimits

variable (C : CellLimits D) {i j : Fin n}

theorem vertex_mem_chord_line_iff (k : Fin (n + 1)) (a b x : D.boundary.CellVertex k) :
    C.vertex k x ∈ line[ℝ, C.vertex k a, C.vertex k b] ↔
      C.vertex k x ∈ s(C.vertex k a, C.vertex k b) := by
  rw [Sym2.mem_iff]
  constructor
  · intro hx
    have h := mul_dist_eq_abs_sub_sq_dist hx
      ((C.dist_vertex_center k a).trans (C.dist_vertex_center k b).symm)
    rw [C.dist_vertex_center, C.dist_vertex_center, sub_self, abs_zero,
      mul_eq_zero, dist_eq_zero, dist_eq_zero] at h
    exact h.imp Eq.symm Eq.symm
  · rintro (h | h) <;> rw [h]
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _

include C in
theorem separator_eq_of_u_eq (hij : i.succ = j.castSucc) (hu : D.u i = D.u j) :
    D.separator i = D.separator j := by
  have hl := D.line_eq_of_inter hij (D.onSide i) (by rw [hu]; exact D.onSide j)
  have onLine (x : D.boundary.CellVertex i.succ) :=
    C.vertex_mem_chord_line_iff i.succ (C.entry i.succ + 1) (C.entry i.succ) x
  obtain ⟨ha, hb⟩ := C.entry_endpoints i
  simp only [ha, hb, hl] at onLine
  have he := C.exit_endpoints j
  rw [← hij] at he
  have hL := onLine (C.exit i.succ)
  have hU := onLine (C.exit i.succ + 1)
  rw [he.1] at hL
  rw [he.2] at hU
  apply Separator.eq_of_pair
  exact (Sym2.mem_and_mem_iff (D.ne j)).mp
    ⟨hL.mp (left_mem_affineSpan_pair _ _ _), hU.mp (right_mem_affineSpan_pair _ _ _)⟩

include C in
theorem u_eq_iff_endpoints_eq (hij : i.succ = j.castSucc) :
    D.u i = D.u j ↔ D.L i = D.L j ∧ D.U i = D.U j := by
  constructor
  · intro hu
    have h := C.separator_eq_of_u_eq hij hu
    exact ⟨congrArg Separator.L h, congrArg Separator.U h⟩
  · intro h
    exact congrArg Separator.u (Separator.eq_of_pair (p := D.separator i) (q := D.separator j)
      (Sym2.eq_iff.mpr (.inl h)))

theorem gap_add_eq_two_pi_of_u_eq (hij : i.succ = j.castSucc) (hu : D.u i = D.u j) :
    C.gap i.succ (C.entry i.succ) + C.gap i.succ (C.exit i.succ) = 2 * π := by
  obtain ⟨hL, hU⟩ := (C.u_eq_iff_endpoints_eq hij).mp hu
  have he := C.exit_endpoints j
  have hg := (C.separator_gaps_mem j).1
  rw [← hij] at he hg
  have ha := (C.separator_gaps_mem i).2
  have hin := C.rotate_gap i.succ (C.entry i.succ)
  have hout := C.rotate_gap i.succ (C.exit i.succ)
  rw [(C.entry_endpoints i).1, (C.entry_endpoints i).2] at hin
  rw [he.1, he.2, ← hL, ← hU] at hout
  have hn : D.L i - C.center i.succ ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [← dist_pos, ← (C.entry_endpoints i).2, C.dist_vertex_center]
    exact C.radius_pos _
  apply eq_of_circleMap_eq (c := 0) one_ne_zero
    (abs_lt.mpr ⟨by linarith only [ha.1, hg.1], by linarith only [ha.2, hg.2]⟩)
  apply mul_right_cancel₀ hn
  rw [← one_mul (1 : ℝ), ← circleMap_zero_mul, mul_assoc, hout, hin,
    ← zero_add (2 * π), periodic_circleMap]
  simp [circleMap_zero]

theorem gap_add_eq_two_pi_iff (k : Fin (n + 1)) {a b : D.boundary.CellVertex k}
    (hab : a ≠ b) :
    C.gap k a + C.gap k b = 2 * π ↔ ∀ x, x ≠ a → x ≠ b → C.gap k x = 0 := by
  rw [← Finset.sum_pair (f := C.gap k) hab, ← C.sum_gap k]
  constructor
  · intro h x hxa hxb
    have hx : x ∉ ({a, b} : Finset _) := by simp [hxa, hxb]
    exact ((C.gap_mem k x).1.eq_or_lt.resolve_right fun hp =>
      h.not_lt (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ x)
        hx hp (fun y _ _ => (C.gap_mem k y).1))).symm
  · intro h
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2

end CellLimits

namespace InternalRuns

theorem eq_across_run {m : ℕ} [NeZero m] {α : Type*} (v : Fin m → α) {a b : Fin m}
    (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → v x = v (x + 1)) :
    v (a + 1) = v b := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    suffices ∀ t, v (a + 1) = v (lower a b t) by
      simpa only [lower_last] using this (Fin.last _)
    intro t
    induction t using Fin.induction with
    | zero => rw [lower_zero]
    | succ t ih =>
      obtain ⟨ha, hb⟩ := (side_partition hab (lowerSide a b t)).mp ⟨.inl t, rfl⟩
      refine ih.trans ?_
      rw [(lower_step a b t).1, (lower_step a b t).2]
      exact h _ ha hb

end InternalRuns

namespace CellLimits

variable (C : CellLimits D) {i j : Fin n}

theorem u_eq_iff_zero_outer_gaps (hij : i.succ = j.castSucc) :
    D.u i = D.u j ↔ ∀ x, x ≠ C.entry i.succ → x ≠ C.exit i.succ → C.gap i.succ x = 0 := by
  constructor
  · intro hu
    exact (C.gap_add_eq_two_pi_iff _ (C.entry_ne_exit _)).mp
      (C.gap_add_eq_two_pi_of_u_eq hij hu)
  · intro h
    have step (x) (ha : x ≠ C.entry i.succ) (hb : x ≠ C.exit i.succ) :=
      (C.vertex_eq_succ_iff i.succ x).mpr (h x ha hb)
    have hl := InternalRuns.eq_across_run (C.vertex i.succ) (C.entry_ne_exit i.succ) step
    have hu := InternalRuns.eq_across_run (C.vertex i.succ) (C.entry_ne_exit i.succ).symm
      (fun x hb ha => step x ha hb)
    have he := C.exit_endpoints j
    rw [← hij] at he
    rw [(C.entry_endpoints i).2, he.1] at hl
    rw [he.2, (C.entry_endpoints i).1] at hu
    exact (C.u_eq_iff_endpoints_eq hij).mpr ⟨hl, hu.symm⟩

theorem u_eq_iff_gap_add_eq_two_pi (hij : i.succ = j.castSucc) :
    D.u i = D.u j ↔
      C.gap i.succ (C.entry i.succ) + C.gap j.castSucc (C.exit j.castSucc) = 2 * π := by
  rw [← hij, C.gap_add_eq_two_pi_iff _ (C.entry_ne_exit _)]
  exact C.u_eq_iff_zero_outer_gaps hij

theorem u_lt_iff_exists_pos_outer_gap (hij : i.succ = j.castSucc) :
    D.u i < D.u j ↔ ∃ x, x ≠ C.entry i.succ ∧ x ≠ C.exit i.succ ∧ 0 < C.gap i.succ x := by
  have hle := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne, C.u_eq_iff_zero_outer_gaps hij]
  simp only [not_forall, exists_prop]
  exact exists_congr fun x => and_congr_right' (and_congr_right'
    (ne_comm.trans (C.gap_mem i.succ x).1.lt_iff_ne.symm))

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

def blockCount : ℕ := (Finset.univ.image D.u).card

theorem blockCount_le : D.blockCount ≤ n :=
  Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin n))

theorem blockCount_eq_iff : D.blockCount = n ↔ StrictMono D.u := by
  simpa only [blockCount, Finset.card_univ, Fintype.card_fin, Finset.coe_univ, injOn_univ,
    D.monotone_u.strictMono_iff_injective] using
    (Finset.card_image_iff (s := Finset.univ) (f := D.u))

def blockMark : Fin D.blockCount ↪o ℝ :=
  (Finset.univ.image D.u).orderEmbOfFin rfl

theorem range_blockMark : range D.blockMark = range D.u := by
  refine ((Finset.univ.image D.u).range_orderEmbOfFin rfl).trans ?_
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

def blockIndex (i : Fin n) : Fin D.blockCount :=
  ((Finset.univ.image D.u).orderIsoOfFin rfl).symm
    ⟨D.u i, Finset.mem_image_of_mem D.u (Finset.mem_univ i)⟩

@[simp] theorem blockMark_blockIndex (i : Fin n) : D.blockMark (D.blockIndex i) = D.u i :=
  congrArg Subtype.val (((Finset.univ.image D.u).orderIsoOfFin rfl).apply_symm_apply
    ⟨D.u i, Finset.mem_image_of_mem D.u (Finset.mem_univ i)⟩)

theorem blockIndex_surjective : Function.Surjective D.blockIndex := by
  intro b
  obtain ⟨i, hi⟩ : D.blockMark b ∈ range D.u := by
    rw [← D.range_blockMark]
    exact ⟨b, rfl⟩
  exact ⟨i, D.blockMark.injective ((D.blockMark_blockIndex i).trans hi)⟩

theorem monotone_blockIndex : Monotone D.blockIndex := by
  intro i j hij
  rw [← D.blockMark.le_iff_le, D.blockMark_blockIndex, D.blockMark_blockIndex]
  exact D.monotone_u hij

def blockPrefix (k : Fin (D.blockCount + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (D.blockIndex i).castSucc < k

@[simp] theorem mem_blockPrefix (k : Fin (D.blockCount + 1)) (i : Fin n) :
    i ∈ D.blockPrefix k ↔ (D.blockIndex i).castSucc < k := by
  simp [blockPrefix]

theorem strictMono_blockPrefix : StrictMono D.blockPrefix := by
  refine Fin.strictMono_iff_lt_succ.mpr fun b => ?_
  obtain ⟨i, hi⟩ := D.blockIndex_surjective b
  refine ⟨fun j hj => (D.mem_blockPrefix _ _).mpr
    (((D.mem_blockPrefix _ _).mp hj).trans b.castSucc_lt_succ), fun h => ?_⟩
  have hm : i ∈ D.blockPrefix b.succ := by simp [hi]
  simpa [hi] using h hm

def survivingCell : Fin (D.blockCount + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun k => ⟨(D.blockPrefix k).card, Nat.lt_succ_of_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩)
    (fun _ _ h => Finset.card_lt_card (D.strictMono_blockPrefix h))

@[simp] theorem survivingCell_zero : D.survivingCell 0 = 0 := by
  apply Fin.ext
  change (D.blockPrefix 0).card = 0
  simp [blockPrefix]

@[simp] theorem survivingCell_last : D.survivingCell (Fin.last _) = Fin.last n := by
  apply Fin.ext
  change (D.blockPrefix (Fin.last _)).card = n
  simp [blockPrefix, Fin.castSucc_lt_last]

theorem survivingCell_le_castSucc_iff (k : Fin (D.blockCount + 1)) (i : Fin n) :
    D.survivingCell k ≤ i.castSucc ↔ k ≤ (D.blockIndex i).castSucc := by
  change (D.blockPrefix k).card ≤ i.val ↔ _
  constructor
  · intro h
    by_contra! hlt
    have hs : Finset.Iic i ⊆ D.blockPrefix k := fun j hj =>
      (D.mem_blockPrefix k j).mpr ((Fin.castSucc_le_castSucc_iff.mpr
        (D.monotone_blockIndex (Finset.mem_Iic.mp hj))).trans_lt hlt)
    have := (Finset.card_le_card hs).trans h
    rw [Fin.card_Iic] at this
    exact Nat.not_succ_le_self _ this
  · intro h
    rw [← Fin.card_Iio i]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_Iio.mpr (D.monotone_blockIndex.reflect_lt
      (Fin.castSucc_lt_castSucc_iff.mp (((D.mem_blockPrefix k j).mp hj).trans_le h)))

theorem succ_le_survivingCell_iff (i : Fin n) (k : Fin (D.blockCount + 1)) :
    i.succ ≤ D.survivingCell k ↔ (D.blockIndex i).succ ≤ k := by
  rw [← Fin.castSucc_lt_iff_succ_le, ← not_le, D.survivingCell_le_castSucc_iff, not_le,
    Fin.castSucc_lt_iff_succ_le]

theorem mem_range_survivingCell_iff {i j : Fin n} (hij : i.succ = j.castSucc) :
    i.succ ∈ range D.survivingCell ↔ D.u i < D.u j := by
  rw [← D.blockMark_blockIndex i, ← D.blockMark_blockIndex j, D.blockMark.lt_iff_lt,
    ← Fin.succ_le_castSucc_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ((D.succ_le_survivingCell_iff i k).mp hk.ge).trans
      ((D.survivingCell_le_castSucc_iff k j).mp (hk.trans hij).le)
  · intro h
    refine ⟨(D.blockIndex i).succ, le_antisymm ?_
      ((D.succ_le_survivingCell_iff i _).mpr le_rfl)⟩
    rwa [hij, D.survivingCell_le_castSucc_iff]

theorem notMem_range_survivingCell_iff (k : Fin (n + 1)) :
    k ∉ range D.survivingCell ↔
      ∃ i j : Fin n, i.succ = k ∧ j.castSucc = k ∧ D.u i = D.u j := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (show k ≠ 0 from
      fun hk => h ⟨0, D.survivingCell_zero.trans hk.symm⟩)
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (show k ≠ Fin.last n from
      fun hk => h ⟨_, D.survivingCell_last.trans hk.symm⟩)
    have hij := hi.trans hj.symm
    have hle := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
    rw [← hi, D.mem_range_survivingCell_iff hij] at h
    exact ⟨i, j, hi, hj, hle.eq_or_lt.resolve_right h⟩
  · rintro ⟨i, j, rfl, hj, h⟩
    rw [D.mem_range_survivingCell_iff hj.symm, h]
    exact lt_irrefl _

def blockFirst (b : Fin D.blockCount) : Fin n :=
  (D.survivingCell b.castSucc).castPred (by
    rw [← D.survivingCell_last]
    exact D.survivingCell.injective.ne b.castSucc_ne_last)

def blockLast (b : Fin D.blockCount) : Fin n :=
  (D.survivingCell b.succ).pred (by
    rw [← D.survivingCell_zero]
    exact D.survivingCell.injective.ne b.succ_ne_zero)

theorem survivingCell_castSucc (b : Fin D.blockCount) :
    D.survivingCell b.castSucc = (D.blockFirst b).castSucc :=
  (Fin.castSucc_castPred _ _).symm

theorem survivingCell_succ (b : Fin D.blockCount) :
    D.survivingCell b.succ = (D.blockLast b).succ :=
  (Fin.succ_pred _ _).symm

theorem blockFirst_le_last (b : Fin D.blockCount) : D.blockFirst b ≤ D.blockLast b := by
  rw [← Fin.castSucc_lt_succ_iff, ← D.survivingCell_castSucc, ← D.survivingCell_succ]
  exact D.survivingCell.strictMono b.castSucc_lt_succ

theorem blockIndex_eq_iff (i : Fin n) (b : Fin D.blockCount) :
    D.blockIndex i = b ↔ i ∈ Icc (D.blockFirst b) (D.blockLast b) := by
  rw [mem_Icc, ← Fin.castSucc_le_castSucc_iff, ← Fin.succ_le_succ_iff (a := i),
    ← D.survivingCell_castSucc, ← D.survivingCell_succ, D.survivingCell_le_castSucc_iff,
    D.succ_le_survivingCell_iff, Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff]
  exact eq_comm.trans le_antisymm_iff

theorem u_eq_blockMark_iff (i : Fin n) (b : Fin D.blockCount) :
    D.u i = D.blockMark b ↔ i ∈ Icc (D.blockFirst b) (D.blockLast b) := by
  rw [← D.blockMark_blockIndex i, D.blockMark.injective.eq_iff, D.blockIndex_eq_iff]

@[simp] theorem u_blockFirst (b : Fin D.blockCount) : D.u (D.blockFirst b) = D.blockMark b :=
  (D.u_eq_blockMark_iff _ _).mpr (left_mem_Icc.mpr (D.blockFirst_le_last b))

@[simp] theorem u_blockLast (b : Fin D.blockCount) : D.u (D.blockLast b) = D.blockMark b :=
  (D.u_eq_blockMark_iff _ _).mpr (right_mem_Icc.mpr (D.blockFirst_le_last b))

@[simp] theorem blockIndex_blockFirst (b : Fin D.blockCount) :
    D.blockIndex (D.blockFirst b) = b :=
  (D.blockIndex_eq_iff _ _).mpr (left_mem_Icc.mpr (D.blockFirst_le_last b))

@[simp] theorem blockIndex_blockLast (b : Fin D.blockCount) :
    D.blockIndex (D.blockLast b) = b :=
  (D.blockIndex_eq_iff _ _).mpr (right_mem_Icc.mpr (D.blockFirst_le_last b))

theorem block_adjacent {a b : Fin D.blockCount} (hab : a.succ = b.castSucc) :
    (D.blockLast a).succ = (D.blockFirst b).castSucc := by
  rw [← D.survivingCell_succ, ← D.survivingCell_castSucc, hab]

def blockSeparator (b : Fin D.blockCount) : Separator := D.separator (D.blockFirst b)

@[simp] theorem blockSeparator_u (b : Fin D.blockCount) :
    (D.blockSeparator b).u = D.blockMark b := D.u_blockFirst b

theorem strictMono_blockSeparator_u : StrictMono fun b => (D.blockSeparator b).u := by
  simpa only [D.blockSeparator_u] using
    (show StrictMono fun b => D.blockMark b from D.blockMark.strictMono)

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

include C in
theorem separator_eq_iff_u_eq (i j : Fin n) :
    D.separator i = D.separator j ↔ D.u i = D.u j := by
  have step (a b : Fin n) (hab : a ≤ b) (hu : D.u a = D.u b) :
      D.separator a = D.separator b := by
    induction b using Fin.strong_induction_on with
    | _ b ih =>
      rcases hab.eq_or_lt with h | h
      · rw [h]
      have hs := Fin.succ_le_castSucc_iff.mpr h
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr (a.succ_pos.trans_le hs).ne'
      have hak := Fin.succ_le_succ_iff.mp (hs.trans_eq hk.symm)
      have hkb := Fin.succ_le_castSucc_iff.mp hk.le
      have ha := (D.monotone_u hak).antisymm ((D.monotone_u hkb.le).trans_eq hu.symm)
      exact (ih k hkb hak ha).trans (C.separator_eq_of_u_eq hk (ha.symm.trans hu))
  refine ⟨fun h => congrArg Separator.u h, fun h => ?_⟩
  rcases le_total i j with hij | hji
  · exact step i j hij h
  · exact (step j i hji h.symm).symm

include C in
theorem separator_eq_blockSeparator_iff (i : Fin n) (b : Fin D.blockCount) :
    D.separator i = D.blockSeparator b ↔ i ∈ Icc (D.blockFirst b) (D.blockLast b) := by
  rw [SeparatorLimits.blockSeparator, C.separator_eq_iff_u_eq, D.u_blockFirst,
    D.u_eq_blockMark_iff]

include C in
theorem blockSeparator_blockIndex (i : Fin n) :
    D.blockSeparator (D.blockIndex i) = D.separator i :=
  ((C.separator_eq_blockSeparator_iff _ _).mpr ((D.blockIndex_eq_iff _ _).mp rfl)).symm

theorem survivingCell_exit_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.castSucc
    C.vertex k (C.exit k) = (D.blockSeparator b).L ∧
      C.vertex k (C.exit k + 1) = (D.blockSeparator b).U := by
  rw [D.survivingCell_castSucc]
  exact C.exit_endpoints (D.blockFirst b)

theorem survivingCell_entry_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.succ
    C.vertex k (C.entry k) = (D.blockSeparator b).U ∧
      C.vertex k (C.entry k + 1) = (D.blockSeparator b).L := by
  have he := (C.separator_eq_blockSeparator_iff _ b).mpr
    (right_mem_Icc.mpr (D.blockFirst_le_last b))
  rw [D.survivingCell_succ, ← he]
  exact C.entry_endpoints (D.blockLast b)

theorem zero_outer_gaps_of_notMem {k : Fin (n + 1)} (hk : k ∉ range D.survivingCell) :
    ∀ x, x ≠ C.entry k → x ≠ C.exit k → C.gap k x = 0 := by
  obtain ⟨i, j, rfl, hj, hu⟩ := (D.notMem_range_survivingCell_iff k).mp hk
  exact (C.u_eq_iff_zero_outer_gaps hj.symm).mp hu

theorem survivingCell_pos_outer_gap {a b : Fin D.blockCount} (hab : a.succ = b.castSucc) :
    let k := D.survivingCell a.succ
    ∃ x, x ≠ C.entry k ∧ x ≠ C.exit k ∧ 0 < C.gap k x := by
  rw [D.survivingCell_succ]
  apply (C.u_lt_iff_exists_pos_outer_gap (D.block_adjacent hab)).mp
  rw [D.u_blockLast, D.u_blockFirst]
  exact D.blockMark.strictMono (Fin.succ_le_castSucc_iff.mp hab.le)

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Real

namespace BoundaryRun

theorem exists_mem_eq_of_eq_succ {m : ℕ} [NeZero m] {α : Type*} (v : Fin m → α)
    {s : Finset (Fin m)} (hs : s.Nonempty) (h : ∀ i, i ∉ s → v i = v (i + 1)) (x : Fin m) :
    ∃ y ∈ s, v y = v x := by
  cases m with
  | zero => exact Fin.elim0 x
  | succ m =>
    obtain ⟨z, hz⟩ := hs
    by_contra! hn
    have he (t : Fin (steps x z + 1)) : v (forward x z t) = v x := by
      induction t using Fin.induction with
      | zero => rw [forward_zero]
      | succ t ih =>
        have ht : forward x z t.castSucc ∉ s := fun hm => hn _ hm ih
        rw [forward_step, ← h _ ht, ih]
    exact hn z hz (by simpa only [forward_last] using he (Fin.last _))

end BoundaryRun

namespace CellLimits

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def positiveGaps (k : Fin (n + 1)) : Finset (D.boundary.CellVertex k) :=
  Finset.univ.filter fun x => 0 < C.gap k x

@[simp] theorem mem_positiveGaps (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    x ∈ C.positiveGaps k ↔ 0 < C.gap k x := by
  simp [positiveGaps]

theorem notMem_positiveGaps (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    x ∉ C.positiveGaps k ↔ C.gap k x = 0 := by
  rw [C.mem_positiveGaps, (C.gap_mem k x).1.lt_iff_ne, not_not, eq_comm]

theorem mem_positiveGaps_iff_vertex_ne (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    x ∈ C.positiveGaps k ↔ C.vertex k x ≠ C.vertex k (x + 1) := by
  rw [Ne, C.vertex_eq_succ_iff, ← C.notMem_positiveGaps, not_not]

theorem positiveGaps_nonempty (k : Fin (n + 1)) : (C.positiveGaps k).Nonempty := by
  obtain ⟨x, hx⟩ := C.exists_gap_mem_Ioo k
  exact ⟨x, (C.mem_positiveGaps k x).mpr hx.1⟩

theorem sum_positiveGaps (k : Fin (n + 1)) :
    ∑ x ∈ C.positiveGaps k, C.gap k x = 2 * π := by
  rw [← C.sum_gap k]
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => (C.notMem_positiveGaps k x).mp hx

theorem exists_mem_positiveGaps_vertex_eq (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    ∃ y ∈ C.positiveGaps k, C.vertex k y = C.vertex k x :=
  BoundaryRun.exists_mem_eq_of_eq_succ (C.vertex k) (C.positiveGaps_nonempty k)
    (fun i hi => (C.vertex_eq_succ_iff k i).mpr ((C.notMem_positiveGaps k i).mp hi)) x

theorem entry_mem_positiveGaps {k : Fin (n + 1)} (hk : k ≠ 0) :
    C.entry k ∈ C.positiveGaps k := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
  exact (C.mem_positiveGaps _ _).mpr (C.separator_gaps_mem j).2.1

theorem exit_mem_positiveGaps {k : Fin (n + 1)} (hk : k ≠ Fin.last n) :
    C.exit k ∈ C.positiveGaps k := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
  exact (C.mem_positiveGaps _ _).mpr (C.separator_gaps_mem j).1.1

theorem survivingCell_entry_mem_positiveGaps (b : Fin D.blockCount) :
    C.entry (D.survivingCell b.succ) ∈ C.positiveGaps (D.survivingCell b.succ) := by
  rw [D.survivingCell_succ]
  exact C.entry_mem_positiveGaps (Fin.succ_ne_zero _)

theorem survivingCell_exit_mem_positiveGaps (b : Fin D.blockCount) :
    C.exit (D.survivingCell b.castSucc) ∈ C.positiveGaps (D.survivingCell b.castSucc) := by
  rw [D.survivingCell_castSucc]
  exact C.exit_mem_positiveGaps (Fin.castSucc_ne_last _)

theorem positiveGaps_of_notMem {k : Fin (n + 1)} (hk : k ∉ range D.survivingCell) :
    C.positiveGaps k = {C.entry k, C.exit k} := by
  have he := C.entry_mem_positiveGaps (k := k) fun h =>
    hk ⟨_, D.survivingCell_zero.trans h.symm⟩
  have hx := C.exit_mem_positiveGaps (k := k) fun h =>
    hk ⟨_, D.survivingCell_last.trans h.symm⟩
  ext x
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra! hn
    exact (C.notMem_positiveGaps k x).mpr (C.zero_outer_gaps_of_notMem hk x hn.1 hn.2) h
  · rintro (rfl | rfl)
    exacts [he, hx]

theorem card_positiveGaps_of_notMem {k : Fin (n + 1)} (hk : k ∉ range D.survivingCell) :
    (C.positiveGaps k).card = 2 := by
  rw [C.positiveGaps_of_notMem hk, Finset.card_pair (C.entry_ne_exit k)]

theorem three_le_card_positiveGaps_of_notMem_line {k : Fin (n + 1)}
    {a t : D.boundary.CellVertex k} (ha : a ∈ C.positiveGaps k)
    (ht : C.vertex k t ∉ line[ℝ, C.vertex k a, C.vertex k (a + 1)]) :
    3 ≤ (C.positiveGaps k).card := by
  obtain ⟨b, hb, eb⟩ := C.exists_mem_positiveGaps_vertex_eq k (a + 1)
  obtain ⟨c, hc, ec⟩ := C.exists_mem_positiveGaps_vertex_eq k t
  have hab := (C.mem_positiveGaps_iff_vertex_ne k a).mp ha
  rw [← eb] at hab
  rw [C.vertex_mem_chord_line_iff, Sym2.mem_iff, not_or, ← eb, ← ec] at ht
  exact Finset.two_lt_card_iff.mpr ⟨c, a, b, hc, ha, hb,
    fun h => ht.1 (congrArg _ h), fun h => ht.2 (congrArg _ h), fun h => hab (congrArg _ h)⟩

theorem three_le_card_positiveGaps_zero : 3 ≤ (C.positiveGaps 0).card := by
  have hn : Fin.last n ≠ 0 := Fin.val_ne_zero_iff.mp D.pos.ne'
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hn.symm
  have he := C.exit_endpoints j
  rw [hj] at he
  apply C.three_le_card_positiveGaps_of_notMem_line (t := C.entry 0)
    (C.exit_mem_positiveGaps hn.symm)
  rw [C.source_eq, he.1, he.2]
  exact (D.separator j).terminals_notMem.1

theorem three_le_card_positiveGaps_last : 3 ≤ (C.positiveGaps (Fin.last n)).card := by
  have hn : Fin.last n ≠ 0 := Fin.val_ne_zero_iff.mp D.pos.ne'
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hn
  have he := C.entry_endpoints j
  rw [hj] at he
  apply C.three_le_card_positiveGaps_of_notMem_line (t := C.exit (Fin.last n))
    (C.entry_mem_positiveGaps hn)
  rw [C.target_eq, he.1, he.2, AffineSubspace.affineSpan_pair_comm]
  exact (D.separator j).terminals_notMem.2

theorem three_le_card_positiveGaps_survivingCell (k : Fin (D.blockCount + 1)) :
    3 ≤ (C.positiveGaps (D.survivingCell k)).card := by
  by_cases hs : k = 0
  · rw [hs, D.survivingCell_zero]
    exact C.three_le_card_positiveGaps_zero
  by_cases ht : k = Fin.last _
  · rw [ht, D.survivingCell_last]
    exact C.three_le_card_positiveGaps_last
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hs
  obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr ht
  have he := C.survivingCell_exit_mem_positiveGaps b
  rw [hb] at he
  obtain ⟨x, hxa, hxb, hx⟩ := C.survivingCell_pos_outer_gap hb.symm
  exact Finset.two_lt_card_iff.mpr ⟨x, _, _, (C.mem_positiveGaps _ _).mpr hx,
    C.survivingCell_entry_mem_positiveGaps a, he, hxa, hxb, C.entry_ne_exit _⟩

theorem three_le_card_positiveGaps_iff (k : Fin (n + 1)) :
    3 ≤ (C.positiveGaps k).card ↔ k ∈ range D.survivingCell := by
  constructor
  · intro h
    by_contra hn
    rw [C.card_positiveGaps_of_notMem hn] at h
    exact Nat.not_succ_le_self _ h
  · rintro ⟨i, rfl⟩
    exact C.three_le_card_positiveGaps_survivingCell i

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

namespace CyclicContraction

open scoped Fin.NatCast

variable {m : ℕ} (s : Finset (Fin m))

def start : Fin s.card ↪o Fin m := s.orderEmbOfFin rfl

theorem start_mem (i : Fin s.card) : start s i ∈ s := s.orderEmbOfFin_mem rfl i

theorem range_start : Set.range (start s) = s := s.range_orderEmbOfFin rfl

theorem exists_start_iff (x : Fin m) : (∃ i, start s i = x) ↔ x ∈ s :=
  Set.ext_iff.mp (range_start s) x

theorem sum_start {α : Type*} [AddCommMonoid α] (f : Fin m → α) :
    ∑ i, f (start s i) = ∑ x ∈ s, f x := by
  have he : Finset.univ.map (start s).toEmbedding = s := s.map_orderEmbOfFin_univ rfl
  simpa only [he] using! (Finset.sum_map Finset.univ (start s).toEmbedding f).symm

def countBefore (x : Fin m) : ℕ := (s.filter (· < x)).card

theorem countBefore_start (i : Fin s.card) : countBefore s (start s i) = i.val := by
  have he : s.filter (· < start s i) = (Finset.Iio i).map (start s).toEmbedding := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hx, hi⟩
      obtain ⟨j, rfl⟩ := (exists_start_iff s x).mpr hx
      exact ⟨j, Finset.mem_Iio.mpr ((start s).lt_iff_lt.mp hi), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨start_mem s j, (start s).strictMono (Finset.mem_Iio.mp hj)⟩
  rw [countBefore, he, Finset.card_map, Fin.card_Iio]

variable [NeZero s.card]

def index (x : Fin m) : Fin s.card := (countBefore s x : Fin s.card)

@[simp] theorem index_start (i : Fin s.card) : index s (start s i) = i := by
  rw [index, countBefore_start, Fin.cast_val_eq_self]

theorem start_index_of_mem {x : Fin m} (hx : x ∈ s) : start s (index s x) = x := by
  obtain ⟨i, rfl⟩ := (exists_start_iff s x).mpr hx
  rw [index_start]

variable [NeZero m]

@[simp] theorem index_zero : index s 0 = 0 := by
  simp [index, countBefore]

theorem index_add_one (x : Fin m) :
    index s (x + 1) = ((s.filter (· ≤ x)).card : Fin s.card) := by
  by_cases h : x.val + 1 < m
  · have he : s.filter (· < x + 1) = s.filter (· ≤ x) := by
      apply Finset.filter_congr
      intro y _
      rw [Fin.lt_def, Fin.val_add_one_of_lt' h, Nat.lt_succ_iff, Fin.le_def]
    rw [index, countBefore, he]
  · have hm : x.val.succ = m := by omega
    have he : x + 1 = 0 := by
      rw [← Fin.cast_val_eq_self x, ← Nat.cast_succ, hm, Fin.natCast_self]
    have hall : ∀ y ∈ s, y ≤ x := fun y _ => Fin.le_def.mpr (by omega)
    rw [he, index_zero, Finset.card_filter_eq_iff.mpr hall, Fin.natCast_self]

theorem index_add_one_of_notMem {x : Fin m} (hx : x ∉ s) :
    index s (x + 1) = index s x := by
  have he : s.filter (· ≤ x) = s.filter (· < x) :=
    Finset.filter_congr fun _ hy => Ne.le_iff_lt (fun h => hx (h ▸ hy))
  rw [index_add_one, he]
  rfl

theorem index_add_one_of_mem {x : Fin m} (hx : x ∈ s) :
    index s (x + 1) = index s x + 1 := by
  have he : s.filter (· ≤ x) = insert x (s.filter (· < x)) := by
    ext y
    by_cases h : y = x
    · simp [h, hx]
    · simp [h, Ne.le_iff_lt h]
  rw [index_add_one, he, Finset.card_insert_of_notMem (by simp), Nat.cast_succ]
  rfl

variable {α : Type*} (v : Fin m → α)

theorem value_start_index (hv : ∀ x, x ∉ s → v x = v (x + 1)) (x : Fin m) :
    v (start s (index s x)) = v x := by
  obtain ⟨y, hy, he⟩ := BoundaryRun.exists_mem_eq_of_eq_succ (fun z => (index s z, v z))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero (NeZero.ne s.card)))
    (fun z hz => Prod.ext (index_add_one_of_notMem s hz).symm (hv z hz)) x
  obtain ⟨hi, hvy⟩ := Prod.mk.inj he
  rw [← hi, start_index_of_mem s hy, hvy]

end CyclicContraction

noncomputable section

namespace CellLimits

open CyclicContraction Real Set

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  (k : Fin (n + 1))

def contractedLast : ℕ := (C.positiveGaps k).card - 1

theorem contractedLast_add_one : C.contractedLast k + 1 = (C.positiveGaps k).card :=
  Nat.sub_add_cancel (Finset.card_pos.mpr (C.positiveGaps_nonempty k))

abbrev ContractedVertex := Fin (C.contractedLast k + 1)

instance instNeZeroCardPositiveGaps : NeZero (C.positiveGaps k).card :=
  NeZero.of_pos (Finset.card_pos.mpr (C.positiveGaps_nonempty k))

def contractedNumbering : C.ContractedVertex k ≃o Fin (C.positiveGaps k).card :=
  Fin.castOrderIso (C.contractedLast_add_one k)

def retainedStart : C.ContractedVertex k ↪o D.boundary.CellVertex k :=
  (C.contractedNumbering k).toOrderEmbedding.trans (start (C.positiveGaps k))

theorem retainedStart_mem (i : C.ContractedVertex k) :
    C.retainedStart k i ∈ C.positiveGaps k :=
  start_mem _ (C.contractedNumbering k i)

def contractIndex (x : D.boundary.CellVertex k) : C.ContractedVertex k :=
  (C.contractedNumbering k).symm (index (C.positiveGaps k) x)

@[simp] theorem contractIndex_retainedStart (i : C.ContractedVertex k) :
    C.contractIndex k (C.retainedStart k i) = i := by
  change (C.contractedNumbering k).symm (index _ (start _ (C.contractedNumbering k i))) = i
  rw [index_start, OrderIso.symm_apply_apply]

theorem retainedStart_contractIndex {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.retainedStart k (C.contractIndex k x) = x := by
  change start _ (C.contractedNumbering k (C.contractIndex k x)) = x
  rw [contractIndex, OrderIso.apply_symm_apply,
    start_index_of_mem _ ((C.mem_positiveGaps k x).mpr hx)]

theorem contractIndex_add_one_of_pos {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.contractIndex k (x + 1) = C.contractIndex k x + 1 := by
  rw [contractIndex, index_add_one_of_mem _ ((C.mem_positiveGaps k x).mpr hx), contractIndex]
  simp only [Fin.ext_iff, Fin.coe_orderIso_apply, Fin.val_add, Fin.val_one',
    C.contractedLast_add_one]

def contractedVertex (i : C.ContractedVertex k) : ℂ := C.vertex k (C.retainedStart k i)

def contractedGap (i : C.ContractedVertex k) : ℝ := C.gap k (C.retainedStart k i)

@[simp] theorem contractedVertex_contractIndex (x : D.boundary.CellVertex k) :
    C.contractedVertex k (C.contractIndex k x) = C.vertex k x := by
  change C.vertex k (start _ (C.contractedNumbering k (C.contractIndex k x))) = _
  rw [contractIndex, OrderIso.apply_symm_apply]
  exact value_start_index _ _ (fun y hy =>
    (C.vertex_eq_succ_iff k y).mpr ((C.notMem_positiveGaps k y).mp hy)) x

theorem contractIndex_eq_succ_iff (x : D.boundary.CellVertex k) :
    C.contractIndex k x = C.contractIndex k (x + 1) ↔ C.gap k x = 0 := by
  constructor
  · intro h
    rw [← C.vertex_eq_succ_iff, ← C.contractedVertex_contractIndex k x,
      ← C.contractedVertex_contractIndex k (x + 1), h]
  · intro h
    rw [contractIndex, contractIndex,
      index_add_one_of_notMem _ ((C.notMem_positiveGaps k x).mpr h)]

theorem contracted_endpoints {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.contractedVertex k (C.contractIndex k x) = C.vertex k x ∧
      C.contractedVertex k (C.contractIndex k x + 1) = C.vertex k (x + 1) := by
  rw [← C.contractIndex_add_one_of_pos k hx]
  exact ⟨C.contractedVertex_contractIndex k _, C.contractedVertex_contractIndex k _⟩

theorem contractedVertex_add_one (i : C.ContractedVertex k) :
    C.contractedVertex k (i + 1) = C.vertex k (C.retainedStart k i + 1) := by
  have hx := (C.mem_positiveGaps k _).mp (C.retainedStart_mem k i)
  simpa only [C.contractIndex_retainedStart] using (C.contracted_endpoints k hx).2

theorem contractedGap_contractIndex {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    C.contractedGap k (C.contractIndex k x) = C.gap k x := by
  rw [contractedGap, C.retainedStart_contractIndex k hx]

theorem contractedGap_mem (i : C.ContractedVertex k) : C.contractedGap k i ∈ Ioo 0 (2 * π) :=
  ⟨(C.mem_positiveGaps k _).mp (C.retainedStart_mem k i), C.gap_lt_two_pi k _⟩

theorem sum_contractedGap : ∑ i, C.contractedGap k i = 2 * π := by
  exact (Equiv.sum_comp (C.contractedNumbering k).toEquiv
    (fun j => C.gap k (start (C.positiveGaps k) j))).trans
    ((sum_start _ _).trans (C.sum_positiveGaps k))

theorem rotate_contractedGap (i : C.ContractedVertex k) :
    circleMap 0 1 (C.contractedGap k i) * (C.contractedVertex k i - C.center k) =
      C.contractedVertex k (i + 1) - C.center k := by
  rw [C.contractedVertex_add_one]
  exact C.rotate_gap k (C.retainedStart k i)

theorem contracted_exit_endpoints (b : Fin D.blockCount) :
    let j := D.survivingCell b.castSucc
    let i := C.contractIndex j (C.exit j)
    C.contractedVertex j i = (D.blockSeparator b).L ∧
      C.contractedVertex j (i + 1) = (D.blockSeparator b).U := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  obtain ⟨hl, hu⟩ := C.contracted_endpoints _ hx
  obtain ⟨el, eu⟩ := C.survivingCell_exit_endpoints b
  exact ⟨hl.trans el, hu.trans eu⟩

theorem contracted_entry_endpoints (b : Fin D.blockCount) :
    let j := D.survivingCell b.succ
    let i := C.contractIndex j (C.entry j)
    C.contractedVertex j i = (D.blockSeparator b).U ∧
      C.contractedVertex j (i + 1) = (D.blockSeparator b).L := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  obtain ⟨hu, hl⟩ := C.contracted_endpoints _ hx
  obtain ⟨eu, el⟩ := C.survivingCell_entry_endpoints b
  exact ⟨hu.trans eu, hl.trans el⟩

end CellLimits

end

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect

namespace TerminalRefinement

open Real

variable {m : ℕ} (x : ℝ) (g : Fin (m + 1) → ℝ)

def anglesOfGaps (i : Fin (m + 1)) : ℝ :=
  x + Fin.partialSum (fun j : Fin m => g j.castSucc) i

@[simp] theorem anglesOfGaps_zero : anglesOfGaps x g 0 = x := by
  rw [anglesOfGaps, Fin.partialSum_zero, add_zero]

theorem anglesOfGaps_succ (i : Fin m) :
    anglesOfGaps x g i.succ = anglesOfGaps x g i.castSucc + g i.castSucc := by
  rw [anglesOfGaps, Fin.partialSum_succ, anglesOfGaps, add_assoc]

theorem anglesOfGaps_last (hs : ∑ i, g i = 2 * π) :
    anglesOfGaps x g (Fin.last m) = x + (2 * π - g (Fin.last m)) := by
  rw [Fin.sum_univ_castSucc] at hs
  rw [anglesOfGaps, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, eq_sub_of_add_eq hs]

theorem anglesOfGaps_ordered (hp : ∀ i, 0 < g i) (hs : ∑ i, g i = 2 * π) :
    Ordered (anglesOfGaps x g) := by
  constructor
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    rw [anglesOfGaps_succ]
    exact lt_add_of_pos_right _ (hp _)
  · rw [anglesOfGaps_last x g hs, anglesOfGaps_zero]
    exact add_lt_add_right (sub_lt_self _ (hp _)) _

theorem gap_anglesOfGaps (hs : ∑ i, g i = 2 * π) (i : Fin (m + 1)) :
    gap (anglesOfGaps x g) i = g i := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [gap, if_neg j.castSucc_ne_last, Fin.coeSucc_eq_succ,
      anglesOfGaps_succ, add_sub_cancel_left]
  · rw [gap, if_pos rfl, anglesOfGaps_zero, anglesOfGaps_last x g hs,
      add_sub_add_left_eq_sub, sub_sub_cancel]

theorem circleMap_anglesOfGaps {c : ℂ} {ρ : ℝ} {v : Fin (m + 1) → ℂ}
    (h₀ : circleMap c ρ x = v 0)
    (hrot : ∀ i, circleMap 0 1 (g i) * (v i - c) = v (i + 1) - c)
    (i : Fin (m + 1)) : circleMap c ρ (anglesOfGaps x g i) = v i := by
  induction i using Fin.induction with
  | zero => rw [anglesOfGaps_zero, h₀]
  | succ j ih =>
    rw [anglesOfGaps_succ, ← sub_left_inj (a := c), ← Fin.coeSucc_eq_succ, ← hrot,
      ← ih, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul, one_mul, add_comm]

end TerminalRefinement

namespace SaturatedPrice.CellLimits

open Real Set TerminalRefinement EuclideanGeometry Filter
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  (k : Fin (n + 1))

def contractedAngles : C.ContractedVertex k → ℝ :=
  anglesOfGaps (C.contractedVertex k 0 - C.center k).arg (C.contractedGap k)

theorem contractedAngles_ordered : Ordered (C.contractedAngles k) :=
  anglesOfGaps_ordered _ _ (fun i => (C.contractedGap_mem k i).1) (C.sum_contractedGap k)

theorem circleMap_contractedAngles (i : C.ContractedVertex k) :
    circleMap (C.center k) (C.radius k) (C.contractedAngles k i) = C.contractedVertex k i := by
  refine circleMap_anglesOfGaps _ _ ?_ (C.rotate_contractedGap k) i
  have hr : ‖C.contractedVertex k 0 - C.center k‖ = C.radius k :=
    (dist_eq_norm _ _).symm.trans (C.dist_vertex_center k _)
  rw [← sub_left_inj (a := C.center k), circleMap_sub_center, ← hr, circleMap_zero_norm_arg]

theorem circleMap_contractIndex (x : D.boundary.CellVertex k) :
    circleMap (C.center k) (C.radius k) (C.contractedAngles k (C.contractIndex k x)) =
      C.vertex k x := by
  rw [C.circleMap_contractedAngles, C.contractedVertex_contractIndex]

theorem gap_contractedAngles (i : C.ContractedVertex k) :
    TerminalRefinement.gap (C.contractedAngles k) i = C.contractedGap k i :=
  gap_anglesOfGaps _ _ (C.sum_contractedGap k) i

theorem oppositeAngle_contractedAngles (i : C.ContractedVertex k) :
    oppositeAngle (C.contractedAngles k) i = C.contractedGap k i / 2 := by
  rw [oppositeAngle, C.gap_contractedAngles]

theorem oppositeAngle_contractIndex {x : D.boundary.CellVertex k} (hx : 0 < C.gap k x) :
    oppositeAngle (C.contractedAngles k) (C.contractIndex k x) = C.gap k x / 2 := by
  rw [C.oppositeAngle_contractedAngles, C.contractedGap_contractIndex k hx]

theorem contractedVertex_injective : Function.Injective (C.contractedVertex k) := by
  intro i j hij
  apply (C.contractedAngles_ordered k).vertices_injective (C.center k) (C.radius_pos k)
  simpa only [C.circleMap_contractedAngles] using hij

theorem vertex_eq_iff_contractIndex_eq (x y : D.boundary.CellVertex k) :
    C.vertex k x = C.vertex k y ↔ C.contractIndex k x = C.contractIndex k y := by
  rw [← (C.contractedVertex_injective k).eq_iff, C.contractedVertex_contractIndex,
    C.contractedVertex_contractIndex]

theorem range_contractedVertex : range (C.contractedVertex k) = range (C.vertex k) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨C.retainedStart k i, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨C.contractIndex k x, C.contractedVertex_contractIndex k x⟩

theorem ncard_range_vertex : (range (C.vertex k)).ncard = (C.positiveGaps k).card := by
  rw [← C.range_contractedVertex, ncard_range_of_injective (C.contractedVertex_injective k),
    Nat.card_fin, C.contractedLast_add_one]

theorem three_le_ncard_range_vertex_iff :
    3 ≤ (range (C.vertex k)).ncard ↔ k ∈ range D.survivingCell := by
  rw [C.ncard_range_vertex, C.three_le_card_positiveGaps_iff]

theorem contracted_size (a : Fin (D.blockCount + 1)) :
    3 ≤ C.contractedLast (D.survivingCell a) + 1 := by
  rw [C.contractedLast_add_one]
  exact C.three_le_card_positiveGaps_survivingCell a

def contractedEntry : C.ContractedVertex k := C.contractIndex k (C.entry k)

def contractedExit : C.ContractedVertex k := C.contractIndex k (C.exit k)

theorem contracted_source :
    let j := D.survivingCell 0
    circleMap (C.center j) (C.radius j) (C.contractedAngles j (C.contractedEntry j)) = 0 := by
  dsimp only [contractedEntry]
  rw [C.circleMap_contractIndex, D.survivingCell_zero, C.source_eq]

theorem contracted_target :
    let j := D.survivingCell (Fin.last _)
    circleMap (C.center j) (C.radius j) (C.contractedAngles j (C.contractedExit j)) = 1 := by
  dsimp only [contractedExit]
  rw [C.circleMap_contractIndex, D.survivingCell_last, C.target_eq]

theorem contracted_exitSide (b : Fin D.blockCount) :
    let j := D.survivingCell b.castSucc
    (D.blockSeparator b).IsSide (C.center j) (C.radius j) (C.contractedAngles j)
      (C.contractedExit j) := by
  simp only [Separator.IsSide, C.circleMap_contractedAngles]
  exact Sym2.eq_iff.mpr (.inl (C.contracted_exit_endpoints b))

theorem contracted_entrySide (b : Fin D.blockCount) :
    let j := D.survivingCell b.succ
    (D.blockSeparator b).IsSide (C.center j) (C.radius j) (C.contractedAngles j)
      (C.contractedEntry j) := by
  simp only [Separator.IsSide, C.circleMap_contractedAngles]
  exact Sym2.eq_iff.mpr (.inr (C.contracted_entry_endpoints b))

def exitAngle (j : Fin n) : ℝ := C.gap j.castSucc (C.exit j.castSucc) / 2

def entryAngle (j : Fin n) : ℝ := C.gap j.succ (C.entry j.succ) / 2

theorem tendsto_exitAngle (j : Fin n) :
    Tendsto (fun t => (D.test t).exitAngle j) atTop (𝓝 (C.exitAngle j)) :=
  (C.tendsto_exit_gap j).div_const 2

theorem tendsto_entryAngle (j : Fin n) :
    Tendsto (fun t => (D.test t).entryAngle j) atTop (𝓝 (C.entryAngle j)) :=
  (C.tendsto_entry_gap j).div_const 2

theorem oppositeAngle_contractedExit (b : Fin D.blockCount) :
    let j := D.survivingCell b.castSucc
    oppositeAngle (C.contractedAngles j) (C.contractedExit j) = C.exitAngle (D.blockFirst b) := by
  have hp := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  dsimp only [contractedExit]
  rw [C.oppositeAngle_contractIndex _ hp, D.survivingCell_castSucc]
  rfl

theorem oppositeAngle_contractedEntry (b : Fin D.blockCount) :
    let j := D.survivingCell b.succ
    oppositeAngle (C.contractedAngles j) (C.contractedEntry j) = C.entryAngle (D.blockLast b) := by
  have hp := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  dsimp only [contractedEntry]
  rw [C.oppositeAngle_contractIndex _ hp, D.survivingCell_succ]
  rfl

end SaturatedPrice.CellLimits

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set Filter
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

def blockCut : Fin (D.blockCount + 2) → Option Separator :=
  Fin.cons none (Fin.snoc (fun b => some (D.blockSeparator b)) none)

@[simp] theorem blockCut_zero : D.blockCut 0 = none := Fin.cons_zero _ _

@[simp] theorem blockCut_last : D.blockCut (Fin.last _) = none := by
  rw [blockCut, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem blockCut_internal (b : Fin D.blockCount) :
    D.blockCut b.castSucc.succ = some (D.blockSeparator b) := by
  rw [blockCut, Fin.cons_succ, Fin.snoc_castSucc]

theorem blockCut_none_iff (a : Fin (D.blockCount + 2)) :
    D.blockCut a = none ↔ a = 0 ∨ a = Fin.last _ := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simp
  rcases Fin.eq_castSucc_or_eq_last i with ⟨b, rfl⟩ | rfl
  · simp [D.blockCut_internal, Fin.succ_eq_last_succ]
  · simp [Fin.succ_last]

theorem blockCut_lt (a : Fin (D.blockCount + 1)) :
    (D.blockCut a.castSucc).elim 0 Separator.u < (D.blockCut a.succ).elim 1 Separator.u := by
  cases a using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, D.blockCut_zero, Option.elim_none]
    cases D.blockCut (0 : Fin (D.blockCount + 1)).succ with
    | none => exact zero_lt_one
    | some d => exact d.interior.1
  | succ b =>
    rw [← Fin.succ_castSucc, D.blockCut_internal, Option.elim_some]
    rcases Fin.eq_castSucc_or_eq_last b.succ with ⟨c, h⟩ | h
    · rw [h, D.blockCut_internal, Option.elim_some]
      exact D.strictMono_blockSeparator_u (Fin.succ_le_castSucc_iff.mp h.le)
    · rw [h, Fin.succ_last, D.blockCut_last, Option.elim_none]
      exact (D.blockSeparator b).interior.2

end SeparatorLimits

namespace CellLimits

open SeparatorLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def contractedCell (a : Fin (D.blockCount + 1)) :
    AuxiliaryCell (D.blockCut a.castSucc) (D.blockCut a.succ) where
  n := C.contractedLast (D.survivingCell a)
  size := C.contracted_size a
  center := C.center (D.survivingCell a)
  radius := C.radius (D.survivingCell a)
  radius_pos := C.radius_pos _
  θ := C.contractedAngles (D.survivingCell a)
  ordered := C.contractedAngles_ordered _
  entry := C.contractedEntry (D.survivingCell a)
  exit := C.contractedExit (D.survivingCell a)
  entryAt := by
    cases a using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, D.blockCut_zero]
      exact C.contracted_source
    | succ b =>
      rw [← Fin.succ_castSucc, D.blockCut_internal]
      exact C.contracted_entrySide b
  exitAt := by
    cases a using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, D.blockCut_last]
      exact C.contracted_target
    | cast b =>
      rw [D.blockCut_internal]
      exact C.contracted_exitSide b
  lt := D.blockCut_lt a

def contractedDevelopment : AuxiliaryDevelopment D.blockCount where
  d := D.blockCut
  none_iff := D.blockCut_none_iff
  cell := C.contractedCell

@[simp] theorem contractedDevelopment_separator (b : Fin D.blockCount) :
    C.contractedDevelopment.separator b = D.blockSeparator b :=
  Option.some.inj ((C.contractedDevelopment.d_internal b).symm.trans (D.blockCut_internal b))

theorem contractedDevelopment_separator_blockIndex (i : Fin n) :
    C.contractedDevelopment.separator (D.blockIndex i) = D.separator i :=
  (C.contractedDevelopment_separator _).trans (C.blockSeparator_blockIndex i)

def contractedVertexMap (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) : C.contractedDevelopment.boundary.Vertex :=
  C.contractedDevelopment.vertexMap a (C.contractIndex (D.survivingCell a) x)

@[simp] theorem contractedVertexMap_retainedStart (a : Fin (D.blockCount + 1))
    (i : C.ContractedVertex (D.survivingCell a)) :
    C.contractedVertexMap a (C.retainedStart _ i) = C.contractedDevelopment.vertexMap a i := by
  rw [contractedVertexMap, C.contractIndex_retainedStart]

@[simp] theorem develop_contractedVertexMap (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedDevelopment.develop (C.contractedVertexMap a x) = C.vertex (D.survivingCell a) x :=
  (C.contractedDevelopment.develop_vertexMap a _).trans (C.circleMap_contractIndex _ x)

theorem contractedVertexMap_eq_iff (a : Fin (D.blockCount + 1))
    (x y : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedVertexMap a x = C.contractedVertexMap a y ↔
      C.vertex (D.survivingCell a) x = C.vertex (D.survivingCell a) y :=
  (C.contractedDevelopment.vertexMap_injective a).eq_iff.trans
    (C.vertex_eq_iff_contractIndex_eq _ x y).symm

theorem contractedVertexMap_eq_succ_iff (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedVertexMap a x = C.contractedVertexMap a (x + 1) ↔
      C.gap (D.survivingCell a) x = 0 :=
  (C.contractedVertexMap_eq_iff a x _).trans (C.vertex_eq_succ_iff _ x)

@[simp] theorem contractedVertexMap_source :
    C.contractedVertexMap 0 (C.entry _) = C.contractedDevelopment.boundary.source :=
  C.contractedDevelopment.vertexMap_source

@[simp] theorem contractedVertexMap_target :
    C.contractedVertexMap (Fin.last _) (C.exit _) = C.contractedDevelopment.boundary.target :=
  C.contractedDevelopment.vertexMap_target

theorem contractedVertexMap_exit_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.castSucc
    C.contractedVertexMap b.castSucc (C.exit k) = C.contractedDevelopment.boundary.joinLower b ∧
      C.contractedVertexMap b.castSucc (C.exit k + 1) =
        C.contractedDevelopment.boundary.joinUpper b := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  dsimp only [contractedVertexMap]
  rw [C.contractIndex_add_one_of_pos _ hx]
  exact C.contractedDevelopment.vertexMap_exit_endpoints b

theorem contractedVertexMap_entry_endpoints (b : Fin D.blockCount) :
    let k := D.survivingCell b.succ
    C.contractedVertexMap b.succ (C.entry k) = C.contractedDevelopment.boundary.joinUpper b ∧
      C.contractedVertexMap b.succ (C.entry k + 1) =
        C.contractedDevelopment.boundary.joinLower b := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  dsimp only [contractedVertexMap]
  rw [C.contractIndex_add_one_of_pos _ hx]
  exact C.contractedDevelopment.vertexMap_entry_endpoints b

theorem contractedDevelopment_exitAngle (b : Fin D.blockCount) :
    C.contractedDevelopment.exitAngle b = C.exitAngle (D.blockFirst b) :=
  C.oppositeAngle_contractedExit b

theorem contractedDevelopment_entryAngle (b : Fin D.blockCount) :
    C.contractedDevelopment.entryAngle b = C.entryAngle (D.blockLast b) :=
  C.oppositeAngle_contractedEntry b

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Set SimpleGraph
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

private theorem boundaryIndex_vertex (t : ℕ) (v : ∀ A : BoundaryLists n, A.Vertex) :
    D.boundaryIndex t (v D.boundary) = v (D.test t).boundary :=
  Fin.ext (congrArg (fun A => (v A).val) (D.fixed t).symm)

@[simp] theorem boundaryIndex_source (t : ℕ) :
    D.boundaryIndex t D.boundary.source = (D.test t).boundary.source :=
  D.boundaryIndex_vertex t BoundaryLists.source

@[simp] theorem boundaryIndex_target (t : ℕ) :
    D.boundaryIndex t D.boundary.target = (D.test t).boundary.target :=
  D.boundaryIndex_vertex t BoundaryLists.target

@[simp] theorem boundaryIndex_joinLower (t : ℕ) (j : Fin n) :
    D.boundaryIndex t (D.boundary.joinLower j) = (D.test t).boundary.joinLower j :=
  D.boundaryIndex_vertex t (fun A => A.joinLower j)

@[simp] theorem boundaryIndex_joinUpper (t : ℕ) (j : Fin n) :
    D.boundaryIndex t (D.boundary.joinUpper j) = (D.test t).boundary.joinUpper j :=
  D.boundaryIndex_vertex t (fun A => A.joinUpper j)

private theorem fixed_graph {A F : BoundaryLists n} (h : A = F) (x y : A.Vertex) :
    let e := Fin.castOrderIso (congrArg (fun b : BoundaryLists n => b.L + b.U) h)
    (F.H.Adj (e x) (e y) ↔ A.H.Adj x y) ∧
      ∀ p : F.Vertex → ℂ, F.d_H p (e x) (e y) = A.d_H (p ∘ e) x y := by
  subst F
  exact ⟨Iff.rfl, fun _ => rfl⟩

@[simp] theorem boundaryIndex_adj_iff (t : ℕ) (x y : D.boundary.Vertex) :
    (D.test t).boundary.H.Adj (D.boundaryIndex t x) (D.boundaryIndex t y) ↔
      D.boundary.H.Adj x y :=
  (fixed_graph (D.fixed t).symm x y).1

theorem d_H_boundaryIndex (t : ℕ) (x y : D.boundary.Vertex) :
    (D.test t).boundary.d_H (D.test t).develop (D.boundaryIndex t x) (D.boundaryIndex t y) =
      D.boundary.d_H ((D.test t).develop ∘ D.boundaryIndex t) x y :=
  (fixed_graph (D.fixed t).symm x y).2 _

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

@[simp] theorem vertexMap_source : C.vertexMap 0 (C.entry 0) = D.boundary.source := by
  apply (D.boundaryIndex 0).injective
  rw [C.index_vertexMap, C.index_entry, (D.test 0).vertexMap_source, D.boundaryIndex_source]

@[simp] theorem vertexMap_target :
    C.vertexMap (Fin.last n) (C.exit (Fin.last n)) = D.boundary.target := by
  apply (D.boundaryIndex 0).injective
  rw [C.index_vertexMap, C.index_exit, (D.test 0).vertexMap_target, D.boundaryIndex_target]

theorem vertexMap_exit_endpoints (j : Fin n) :
    C.vertexMap j.castSucc (C.exit j.castSucc) = D.boundary.joinLower j ∧
      C.vertexMap j.castSucc (C.exit j.castSucc + 1) = D.boundary.joinUpper j := by
  refine (and_congr (D.boundaryIndex 0).injective.eq_iff
    (D.boundaryIndex 0).injective.eq_iff).mp ?_
  simp only [C.index_vertexMap, D.cellIndex_add_one, C.index_exit,
    D.boundaryIndex_joinLower, D.boundaryIndex_joinUpper]
  exact (D.test 0).vertexMap_exit_endpoints j

theorem vertexMap_entry_endpoints (j : Fin n) :
    C.vertexMap j.succ (C.entry j.succ) = D.boundary.joinUpper j ∧
      C.vertexMap j.succ (C.entry j.succ + 1) = D.boundary.joinLower j := by
  refine (and_congr (D.boundaryIndex 0).injective.eq_iff
    (D.boundaryIndex 0).injective.eq_iff).mp ?_
  simp only [C.index_vertexMap, D.cellIndex_add_one, C.index_entry,
    D.boundaryIndex_joinLower, D.boundaryIndex_joinUpper]
  exact (D.test 0).vertexMap_entry_endpoints j

@[simp] theorem develop_joinLower (j : Fin n) : C.develop (D.boundary.joinLower j) = D.L j := by
  rw [← (C.vertexMap_exit_endpoints j).1]
  exact (C.exit_endpoints j).1

@[simp] theorem develop_joinUpper (j : Fin n) : C.develop (D.boundary.joinUpper j) = D.U j := by
  rw [← (C.vertexMap_exit_endpoints j).2]
  exact (C.exit_endpoints j).2

theorem adj_iff (x y : D.boundary.Vertex) :
    D.boundary.H.Adj x y ↔ ∃ i k, C.sideMap i k = s(x, y) := by
  rw [← D.boundaryIndex_adj_iff 0, ← SimpleGraph.mem_edgeSet, (D.test 0).mem_edgeSet_iff]
  constructor
  · rintro ⟨i, k, he⟩
    obtain ⟨a, rfl⟩ := (D.cellIndex 0 i).surjective k
    refine ⟨i, a, Sym2.map.injective (D.boundaryIndex 0).injective ?_⟩
    rw [C.index_sideMap, Sym2.map_mk, he]
  · rintro ⟨i, k, he⟩
    exact ⟨i, D.cellIndex 0 i k, by rw [← C.index_sideMap, he, Sym2.map_mk]⟩

theorem adj_sideMap (i : Fin (n + 1)) (k : D.boundary.CellVertex i) :
    D.boundary.H.Adj (C.vertexMap i k) (C.vertexMap i (k + 1)) :=
  (C.adj_iff _ _).mpr ⟨i, k, rfl⟩

theorem d_H_sideMap_eq_zero_iff (i : Fin (n + 1)) (k : D.boundary.CellVertex i) :
    D.boundary.d_H C.develop (C.vertexMap i k) (C.vertexMap i (k + 1)) = 0 ↔
      C.gap i k = 0 :=
  (D.boundary.d_H_eq_zero_iff_of_adj C.develop (C.adj_sideMap i k)).trans
    (C.vertex_eq_succ_iff i k)

theorem sideAdmissible_iff (h : D.boundary.Vertex → ℝ) :
    D.boundary.SideAdmissible C.develop h ↔
      ∀ i k, |h (C.vertexMap i (k + 1)) - h (C.vertexMap i k)| ≤
        dist (C.vertex i k) (C.vertex i (k + 1)) := by
  constructor
  · intro hh i k
    rw [abs_sub_comm]
    exact hh (C.adj_sideMap i k)
  · intro hh x y hxy
    obtain ⟨i, k, he⟩ := (C.adj_iff x y).mp hxy
    rw [abs_sub_comm]
    exact TerminalRefinement.label_bound_of_pair C.develop (g := h) he (hh i k)

theorem tendsto_d_H (x y : D.boundary.Vertex) :
    Tendsto (fun t => (D.test t).boundary.d_H (D.test t).develop
      (D.boundaryIndex t x) (D.boundaryIndex t y)) atTop (𝓝 (D.boundary.d_H C.develop x y)) := by
  refine (D.boundary.tendsto_d_H C.develop (q := fun t => (D.test t).develop ∘ D.boundaryIndex t)
    (fun v => C.tendsto_develop.apply_nhds v) x y).congr fun t => ?_
  exact (D.d_H_boundaryIndex t x y).symm

theorem tendsto_distance :
    Tendsto (fun t => (D.test t).distance) atTop (𝓝 (D.boundary.terminalDistance C.develop)) := by
  simpa only [AuxiliaryTest.distance, BoundaryLists.terminalDistance,
    D.boundaryIndex_source, D.boundaryIndex_target] using
    C.tendsto_d_H D.boundary.source D.boundary.target

theorem terminalDistance_mem :
    r₀ ≤ D.boundary.terminalDistance C.develop :=
  ge_of_tendsto C.tendsto_distance (.of_forall fun t => (D.mem t).2)

end CellLimits
end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Set

variable {n : ℕ}

namespace BoundaryLists

variable (A : BoundaryLists n) (p : A.Vertex → ℂ) {x y z : A.Vertex}

theorem develop_eq_of_d_H_eq_zero (h : A.d_H p x y = 0) : p x = p y :=
  dist_le_zero.mp ((A.dist_le_d_H p x y).trans_eq h)

theorem d_H_eq_zero_trans (hxy : A.d_H p x y = 0) (hyz : A.d_H p y z = 0) :
    A.d_H p x z = 0 :=
  ((A.admissible_d_H p x).eq_of_d_H_eq_zero hyz).symm.trans hxy

end BoundaryLists

namespace CellLimits

variable {M B : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem label_retainedStart_contractIndex {f : D.boundary.Vertex → ℝ}
    (hf : D.boundary.SideAdmissible C.develop f) (k : Fin (n + 1))
    (x : D.boundary.CellVertex k) :
    f (C.vertexMap k (C.retainedStart k (C.contractIndex k x))) = f (C.vertexMap k x) := by
  change f (C.vertexMap k (CyclicContraction.start _ (C.contractedNumbering k
    (C.contractIndex k x)))) = _
  rw [contractIndex, OrderIso.apply_symm_apply]
  exact CyclicContraction.value_start_index _ (f ∘ C.vertexMap k) (fun a ha =>
    hf.eq_of_d_H_eq_zero ((C.d_H_sideMap_eq_zero_iff k a).mpr
      ((C.notMem_positiveGaps k a).mp ha))) x

theorem d_H_vertexMap_eq_zero_iff (k : Fin (n + 1)) (x y : D.boundary.CellVertex k) :
    D.boundary.d_H C.develop (C.vertexMap k x) (C.vertexMap k y) = 0 ↔
      C.contractIndex k x = C.contractIndex k y := by
  constructor
  · intro h
    exact (C.vertex_eq_iff_contractIndex_eq k x y).mp
      (D.boundary.develop_eq_of_d_H_eq_zero C.develop h)
  · intro h
    have hf := D.boundary.admissible_d_H C.develop (C.vertexMap k x)
    rw [← C.label_retainedStart_contractIndex hf k y, ← h,
      C.label_retainedStart_contractIndex hf, D.boundary.d_H_self]

theorem d_H_eq_zero_iff_of_mem_cell {k : Fin (n + 1)} {x y : D.boundary.Vertex}
    (hx : x ∈ range (C.vertexMap k)) (hy : y ∈ range (C.vertexMap k)) :
    D.boundary.d_H C.develop x y = 0 ↔ C.develop x = C.develop y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact (C.d_H_vertexMap_eq_zero_iff k a b).trans (C.vertex_eq_iff_contractIndex_eq k a b).symm

variable {i j : Fin n}

private theorem adjacent_join_zero (hij : i.succ = j.castSucc) (hu : D.u i = D.u j) :
    D.boundary.d_H C.develop (D.boundary.joinLower i) (D.boundary.joinLower j) = 0 ∧
    D.boundary.d_H C.develop (D.boundary.joinUpper i) (D.boundary.joinUpper j) = 0 := by
  obtain ⟨eu, el⟩ := C.vertexMap_entry_endpoints i
  have hx := C.vertexMap_exit_endpoints j
  rw [← hij] at hx
  rw [C.d_H_eq_zero_iff_of_mem_cell ⟨_, el⟩ ⟨_, hx.1⟩,
    C.d_H_eq_zero_iff_of_mem_cell ⟨_, eu⟩ ⟨_, hx.2⟩,
    C.develop_joinLower, C.develop_joinLower, C.develop_joinUpper, C.develop_joinUpper]
  exact (C.u_eq_iff_endpoints_eq hij).mp hu

theorem d_H_join_eq_zero_of_u_eq (hu : D.u i = D.u j) :
    D.boundary.d_H C.develop (D.boundary.joinLower i) (D.boundary.joinLower j) = 0 ∧
    D.boundary.d_H C.develop (D.boundary.joinUpper i) (D.boundary.joinUpper j) = 0 := by
  have step (a b : Fin n) (hab : a ≤ b) (he : D.u a = D.u b) :
      D.boundary.d_H C.develop (D.boundary.joinLower a) (D.boundary.joinLower b) = 0 ∧
      D.boundary.d_H C.develop (D.boundary.joinUpper a) (D.boundary.joinUpper b) = 0 := by
    induction b using Fin.strong_induction_on with
    | _ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact ⟨D.boundary.d_H_self _ _, D.boundary.d_H_self _ _⟩
      have hs := Fin.succ_le_castSucc_iff.mpr hlt
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr (a.succ_pos.trans_le hs).ne'
      have hak := Fin.succ_le_succ_iff.mp (hs.trans_eq hk.symm)
      have hkb := Fin.succ_le_castSucc_iff.mp hk.le
      have ha := D.monotone_u.eq_of_ge_of_le he hak hkb.le
      obtain ⟨hl, hu⟩ := ih k hkb hak ha.symm
      obtain ⟨hl', hu'⟩ := C.adjacent_join_zero hk (ha.trans he)
      exact ⟨D.boundary.d_H_eq_zero_trans _ hl hl', D.boundary.d_H_eq_zero_trans _ hu hu'⟩
  rcases le_total i j with hij | hji
  · exact step i j hij hu
  · rw [D.boundary.d_H_comm C.develop (D.boundary.joinLower i),
      D.boundary.d_H_comm C.develop (D.boundary.joinUpper i)]
    exact step j i hji hu.symm

theorem d_H_block_endpoints (b : Fin D.blockCount) :
    D.boundary.d_H C.develop (D.boundary.joinLower (D.blockFirst b))
      (D.boundary.joinLower (D.blockLast b)) = 0 ∧
    D.boundary.d_H C.develop (D.boundary.joinUpper (D.blockFirst b))
      (D.boundary.joinUpper (D.blockLast b)) = 0 :=
  C.d_H_join_eq_zero_of_u_eq ((D.u_blockFirst b).trans (D.u_blockLast b).symm)

theorem vertex_eq_endpoint_of_notMem (hi : i.succ ∉ range D.survivingCell)
    (x : D.boundary.CellVertex i.succ) :
    C.vertex i.succ x = D.L i ∨ C.vertex i.succ x = D.U i := by
  by_contra h
  obtain ⟨hl, hu⟩ := not_or.mp h
  obtain ⟨eu, el⟩ := C.entry_endpoints i
  apply hi
  apply (C.three_le_ncard_range_vertex_iff i.succ).mp
  exact (two_lt_ncard_iff (finite_range _)).mpr
    ⟨_, _, _, mem_range_self x, ⟨_, el⟩, ⟨_, eu⟩, hl, hu, D.ne i⟩

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

variable {n : ℕ}

theorem AuxiliaryDevelopment.existsUnique_vertexMap_values {α : Type*}
    (E : AuxiliaryDevelopment n) (v : ∀ i, (E.cell i).Vertex → α)
    (h : ∀ b : Fin n,
      v b.castSucc (E.cell b.castSucc).exit = v b.succ ((E.cell b.succ).entry + 1) ∧
      v b.castSucc ((E.cell b.castSucc).exit + 1) = v b.succ (E.cell b.succ).entry) :
    ∃! g : E.boundary.Vertex → α, ∀ i x, g (E.vertexMap i x) = v i x := by
  have joins (i j : Fin (n + 1)) (hij : i.succ = j.castSucc) :
      v i (E.cell i).exit = v j (E.cell j).lowerStart ∧
      v i (E.cell i).upperEnd = v j (E.cell j).entry := by
    have hlt := Fin.succ_le_castSucc_iff.mp hij.le
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last (hlt.trans_le j.le_last).ne
    have hb : b.succ = j := Fin.castSucc_injective _ hij
    subst j
    simpa only [AuxiliaryCell.lowerStart, AuxiliaryCell.upperEnd, ← Fin.succ_castSucc,
      E.d_internal, Option.elim_some] using h b
  have hr := (E.boundary.compatible_runs_iff_existsUnique
    (fun i x => v i ((E.cell i).lower x)) (fun i y => v i ((E.cell i).upper y))).mp (by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij
        simpa only [AuxiliaryCell.lower_last, AuxiliaryCell.lower_zero] using (joins i j hij).1
      · intro i j hij
        simpa only [AuxiliaryCell.upper_last, AuxiliaryCell.upper_zero] using (joins i j hij).2
      · exact congrArg (v 0) (((E.cell 0).meet_iff _ _).mpr (.inl ⟨E.d_zero, rfl, rfl⟩))
      · exact congrArg (v _) (((E.cell (Fin.last n)).meet_iff _ _).mpr
          (.inr ⟨E.d_last, rfl, rfl⟩)))
  refine (existsUnique_congr ?_).mp hr
  intro g
  constructor
  · rintro ⟨hl, hu⟩ i x
    rcases (E.cell i).vertices x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [E.vertexMap_lower, hl]
    · rw [E.vertexMap_upper, hu]
  · intro hg
    constructor
    · intro i x
      rw [← E.vertexMap_lower, hg]
    · intro i y
      rw [← E.vertexMap_upper, hg]

namespace CellLimits

open TerminalRefinement

variable {M B : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  {f : D.boundary.Vertex → ℝ}

def contractedCellLabel (f : D.boundary.Vertex → ℝ) (k : Fin (n + 1))
    (i : C.ContractedVertex k) : ℝ :=
  f (C.vertexMap k (C.retainedStart k i))

theorem contractedCellLabel_contractIndex (hf : D.boundary.SideAdmissible C.develop f)
    (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.contractedCellLabel f k (C.contractIndex k x) = f (C.vertexMap k x) :=
  C.label_retainedStart_contractIndex hf k x

theorem contractedCellLabel_sideBounds (hf : D.boundary.SideAdmissible C.develop f)
    (k : Fin (n + 1)) :
    SideBounds (C.radius k) (C.contractedAngles k) (C.contractedCellLabel f k) := by
  intro i
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < C.gap k x ∧ C.contractIndex k x = i :=
    ⟨C.retainedStart k i, (C.mem_positiveGaps k _).mp (C.retainedStart_mem k i),
      C.contractIndex_retainedStart k i⟩
  rw [← C.contractIndex_add_one_of_pos k hx, C.contractedCellLabel_contractIndex hf,
    C.contractedCellLabel_contractIndex hf, C.gap_contractedAngles,
    C.contractedGap_contractIndex k hx]
  exact ((C.sideAdmissible_iff f).mp hf k x).trans_eq (C.dist_eq_chord k x)

theorem contractedCellLabel_join (hf : D.boundary.SideAdmissible C.develop f)
    (b : Fin D.blockCount) :
    let i := D.survivingCell b.castSucc
    let j := D.survivingCell b.succ
    C.contractedCellLabel f i (C.contractedExit i) =
        C.contractedCellLabel f j (C.contractedEntry j + 1) ∧
      C.contractedCellLabel f i (C.contractedExit i + 1) =
        C.contractedCellLabel f j (C.contractedEntry j) := by
  have hx := (C.mem_positiveGaps _ _).mp (C.survivingCell_exit_mem_positiveGaps b)
  have hy := (C.mem_positiveGaps _ _).mp (C.survivingCell_entry_mem_positiveGaps b)
  dsimp only [contractedExit, contractedEntry]
  rw [← C.contractIndex_add_one_of_pos _ hx, ← C.contractIndex_add_one_of_pos _ hy]
  simp only [C.contractedCellLabel_contractIndex hf]
  rw [D.survivingCell_castSucc, D.survivingCell_succ,
    (C.vertexMap_exit_endpoints _).1, (C.vertexMap_exit_endpoints _).2,
    (C.vertexMap_entry_endpoints _).1, (C.vertexMap_entry_endpoints _).2]
  obtain ⟨hl, hu⟩ := C.d_H_block_endpoints b
  exact ⟨hf.eq_of_d_H_eq_zero hl, hf.eq_of_d_H_eq_zero hu⟩

theorem existsUnique_contractedLabel (hf : D.boundary.SideAdmissible C.develop f) :
    ∃! g : C.contractedDevelopment.boundary.Vertex → ℝ,
      ∀ a x, g (C.contractedVertexMap a x) = f (C.vertexMap (D.survivingCell a) x) := by
  have h := C.contractedDevelopment.existsUnique_vertexMap_values
    (fun a => C.contractedCellLabel f (D.survivingCell a)) (C.contractedCellLabel_join hf)
  refine (existsUnique_congr ?_).mp h
  intro g
  constructor
  · intro hg a x
    exact (hg a (C.contractIndex _ x)).trans (C.contractedCellLabel_contractIndex hf _ x)
  · intro hg a i
    exact (congrArg g (C.contractedVertexMap_retainedStart a i).symm).trans (hg a _)

def contractedLabel (hf : D.boundary.SideAdmissible C.develop f) :
    C.contractedDevelopment.boundary.Vertex → ℝ :=
  (C.existsUnique_contractedLabel hf).exists.choose

variable (hf : D.boundary.SideAdmissible C.develop f)

@[simp] theorem contractedLabel_contractedVertexMap (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.contractedLabel hf (C.contractedVertexMap a x) = f (C.vertexMap (D.survivingCell a) x) :=
  (C.existsUnique_contractedLabel hf).exists.choose_spec a x

theorem contractedLabel_cell (a : Fin (D.blockCount + 1)) :
    C.contractedLabel hf ∘ C.contractedDevelopment.vertexMap a =
      C.contractedCellLabel f (D.survivingCell a) := by
  funext i
  exact (congrArg (C.contractedLabel hf) (C.contractedVertexMap_retainedStart a i).symm).trans
    (C.contractedLabel_contractedVertexMap hf a _)

theorem contractedLabel_sideAdmissible :
    C.contractedDevelopment.boundary.SideAdmissible C.contractedDevelopment.develop
      (C.contractedLabel hf) := by
  apply (C.contractedDevelopment.sideAdmissible_iff _).mpr
  intro a
  rw [C.contractedLabel_cell hf]
  exact C.contractedCellLabel_sideBounds hf (D.survivingCell a)

theorem d_H_le_contractedDevelopment (a b : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a))
    (y : D.boundary.CellVertex (D.survivingCell b)) :
    D.boundary.d_H C.develop (C.vertexMap (D.survivingCell a) x)
        (C.vertexMap (D.survivingCell b) y) ≤
      C.contractedDevelopment.boundary.d_H C.contractedDevelopment.develop
        (C.contractedVertexMap a x) (C.contractedVertexMap b y) := by
  refine (D.boundary.d_H_le_iff_labels _ _ _ _).mpr fun g hg => ?_
  simpa only [C.contractedLabel_contractedVertexMap] using
    (C.contractedLabel_sideAdmissible hg).le_d_H (C.contractedVertexMap a x)
      (C.contractedVertexMap b y)

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Filter Topology

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def secondPin (i : Fin (n + 1)) : (D.cell i).Vertex :=
  if i = 0 then (D.cell i).exit + 1 else (D.cell i).entry + 1

@[simp] theorem secondPin_zero : D.secondPin 0 = (D.cell 0).exit + 1 := if_pos rfl

@[simp] theorem secondPin_succ (r : Fin n) :
    D.secondPin r.succ = (D.cell r.succ).entry + 1 := if_neg r.succ_ne_zero

variable [NeZero n]

theorem first_pins :
    (D.cell 0).vertex (D.cell 0).entry = 0 ∧
    (D.cell 0).vertex (D.secondPin 0) = (D.separator 0).U := by
  rw [← D.develop_vertexMap, D.vertexMap_source, D.develop_source, D.secondPin_zero]
  exact ⟨rfl, (D.exit_endpoints 0).2⟩

theorem pins_ne (i : Fin (n + 1)) : (D.cell i).entry ≠ D.secondPin i := by
  apply ne_of_apply_ne (D.cell i).vertex
  cases i using Fin.cases with
  | zero =>
    rw [D.first_pins.1, D.first_pins.2]
    exact ne_of_apply_ne Complex.im (D.separator 0).upper.ne
  | succ r =>
    rw [D.secondPin_succ]
    exact (D.cell r.succ).side_endpoints_ne _

def pinTargets (u : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ × ℂ :=
  Fin.induction (motive := fun _ => ℂ × ℂ) (0, (D.separator 0).U) fun r p =>
    let C := D.cell r.castSucc
    let f := C.variationVertex C.entry (D.secondPin r.castSucc) p.1 p.2 (u r.castSucc)
    (f (C.exit + 1), f C.exit)

def movedCellVertex (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (D.cell i).Vertex → ℂ :=
  (D.cell i).variationVertex (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

theorem pinTargets_first (u : Fin (n + 1) → ℂ) :
    D.pinTargets u 0 = (0, (D.separator 0).U) := rfl

theorem pinTargets_succ (u : Fin (n + 1) → ℂ) (r : Fin n) :
    D.pinTargets u r.succ =
      (D.movedCellVertex u r.castSucc ((D.cell r.castSucc).exit + 1),
       D.movedCellVertex u r.castSucc (D.cell r.castSucc).exit) := rfl

theorem movedCellVertex_of_targets {u : Fin (n + 1) → ℂ} {i : Fin (n + 1)}
    (h : D.pinTargets u i =
      ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i))) :
    D.movedCellVertex u i = (D.cell i).imageVertex (D.cell i).entry (D.secondPin i) (u i) := by
  rw [movedCellVertex, h]
  exact (D.cell i).variationVertex_self (D.pins_ne i) _

theorem pinTargets_zero (i : Fin (n + 1)) :
    D.pinTargets 0 i =
      ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i)) := by
  induction i using Fin.induction with
  | zero => rw [D.pinTargets_first, D.first_pins.1, D.first_pins.2]
  | succ r ih =>
    rw [D.pinTargets_succ, D.movedCellVertex_of_targets ih, Pi.zero_apply,
      (D.cell r.castSucc).imageVertex_zero (D.pins_ne _), D.secondPin_succ,
      (D.exit_endpoints r).2, (D.exit_endpoints r).1,
      (D.entry_endpoints r).1, (D.entry_endpoints r).2]

@[simp] theorem movedCellVertex_zero (i : Fin (n + 1)) :
    D.movedCellVertex 0 i = (D.cell i).vertex := by
  rw [D.movedCellVertex_of_targets (D.pinTargets_zero i), Pi.zero_apply,
    (D.cell i).imageVertex_zero (D.pins_ne i)]

private theorem analyticAt_cell_of_targets {i : Fin (n + 1)}
    (h : AnalyticAt ℂ (fun u => D.pinTargets u i) 0) (x : (D.cell i).Vertex) :
    AnalyticAt ℂ (fun u => D.movedCellVertex u i x) 0 :=
  (D.cell i).analyticAt_variationVertex (D.pins_ne i)
    (analyticAt_fst.comp h) (analyticAt_snd.comp h)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt 0) rfl x

theorem analyticAt_pinTargets (i : Fin (n + 1)) :
    AnalyticAt ℂ (fun u => D.pinTargets u i) 0 := by
  induction i using Fin.induction with
  | zero =>
    simp only [D.pinTargets_first]
    exact analyticAt_const
  | succ r ih =>
    simp only [D.pinTargets_succ]
    exact (D.analyticAt_cell_of_targets ih _).prod (D.analyticAt_cell_of_targets ih _)

theorem analyticAt_movedCellVertex (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    AnalyticAt ℂ (fun u => D.movedCellVertex u i x) 0 :=
  D.analyticAt_cell_of_targets (D.analyticAt_pinTargets i) x

theorem tendsto_pinTargets (i : Fin (n + 1)) :
    Tendsto (fun u => D.pinTargets u i) (𝓝 0)
      (𝓝 ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i))) := by
  rw [← D.pinTargets_zero]
  exact (D.analyticAt_pinTargets i).continuousAt.tendsto

theorem eventually_pinTargets_ne :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ i, (D.pinTargets u i).1 ≠ (D.pinTargets u i).2 := by
  refine eventually_all.mpr fun i => ?_
  have ht := D.tendsto_pinTargets i
  have h := (ht.fst_nhds.sub ht.snd_nhds).eventually_ne
    (sub_ne_zero.mpr ((D.cell i).vertex_injective.ne (D.pins_ne i)))
  exact h.mono fun _ hu => sub_ne_zero.mp hu

theorem eventually_pinDomain :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), (∀ i, u i ≠ -1) ∧
      (∀ i, (D.pinTargets u i).1 ≠ (D.pinTargets u i).2) ∧
      ∀ i, ∀ z ∈ Metric.sphere (D.cell i).center (D.cell i).radius,
        TwoPin.denom ((D.cell i).vertex (D.cell i).entry)
          ((D.cell i).vertex (D.secondPin i)) (u i) z ≠ 0 := by
  have h (i : Fin (n + 1)) : Tendsto (fun u : Fin (n + 1) → ℂ => u i) (𝓝 0) (𝓝 0) :=
    (continuous_apply i).tendsto 0
  filter_upwards [D.eventually_pinTargets_ne,
    eventually_all.mpr (fun i => (h i).eventually ((D.cell i).eventually_twoPin (D.pins_ne i)))]
    with u ht hu
  exact ⟨fun i => (hu i).1, ht, fun i => (hu i).2.1⟩

variable {u : Fin (n + 1) → ℂ}

theorem movedCellVertex_pins {i : Fin (n + 1)} (hi : u i ≠ -1) :
    D.movedCellVertex u i (D.cell i).entry = (D.pinTargets u i).1 ∧
    D.movedCellVertex u i (D.secondPin i) = (D.pinTargets u i).2 :=
  (D.cell i).variationVertex_pins (D.pins_ne i) _ _ hi

theorem movedCellVertex_join (r : Fin n) (hr : u r.succ ≠ -1) :
    D.movedCellVertex u r.castSucc (D.cell r.castSucc).exit =
      D.movedCellVertex u r.succ ((D.cell r.succ).entry + 1) ∧
    D.movedCellVertex u r.castSucc ((D.cell r.castSucc).exit + 1) =
      D.movedCellVertex u r.succ (D.cell r.succ).entry := by
  have h := D.movedCellVertex_pins hr
  rw [D.secondPin_succ, D.pinTargets_succ] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem existsUnique_movedVertex (hu : ∀ i, u i ≠ -1) :
    ∃! g : D.boundary.Vertex → ℂ, ∀ i x, g (D.vertexMap i x) = D.movedCellVertex u i x :=
  D.existsUnique_vertexMap_values (D.movedCellVertex u)
    (fun r => D.movedCellVertex_join r (hu r.succ))

def movedVertex (u : Fin (n + 1) → ℂ) (v : D.boundary.Vertex) : ℂ :=
  let h := D.exists_vertexMap v
  D.movedCellVertex u h.choose h.choose_spec.choose

theorem eq_movedVertex {g : D.boundary.Vertex → ℂ}
    (hg : ∀ i x, g (D.vertexMap i x) = D.movedCellVertex u i x) : g = D.movedVertex u := by
  funext v
  have h := D.exists_vertexMap v
  exact (congrArg g h.choose_spec.choose_spec.symm).trans (hg _ _)

@[simp] theorem movedVertex_zero : D.movedVertex 0 = D.develop :=
  (D.eq_movedVertex (by simp)).symm

theorem movedVertex_vertexMap (hu : ∀ i, u i ≠ -1) (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    D.movedVertex u (D.vertexMap i x) = D.movedCellVertex u i x := by
  obtain ⟨g, hg⟩ := (D.existsUnique_movedVertex hu).exists
  rw [← D.eq_movedVertex hg, hg]

theorem pinTargets_succ_eq_join (hu : ∀ i, u i ≠ -1) (r : Fin n) :
    D.pinTargets u r.succ =
      (D.movedVertex u (D.boundary.joinUpper r), D.movedVertex u (D.boundary.joinLower r)) := by
  rw [D.pinTargets_succ, ← D.movedVertex_vertexMap hu, ← D.movedVertex_vertexMap hu,
    (D.vertexMap_exit_endpoints r).2, (D.vertexMap_exit_endpoints r).1]

theorem movedVertex_fixed (hu : ∀ i, u i ≠ -1) :
    D.movedVertex u D.boundary.source = 0 ∧
    D.movedVertex u (D.boundary.joinUpper 0) = (D.separator 0).U := by
  have h := D.movedCellVertex_pins (hu 0)
  rw [← D.movedVertex_vertexMap hu, ← D.movedVertex_vertexMap hu, D.vertexMap_source,
    D.secondPin_zero, D.pinTargets_first] at h
  have he : D.vertexMap 0 ((D.cell 0).exit + 1) = D.boundary.joinUpper 0 :=
    (D.vertexMap_exit_endpoints 0).2
  rw [he] at h
  exact h

theorem analyticAt_movedVertex_apply (v : D.boundary.Vertex) :
    AnalyticAt ℂ (fun u => D.movedVertex u v) 0 :=
  D.analyticAt_movedCellVertex _ _

theorem analyticAt_movedVertex : AnalyticAt ℂ D.movedVertex 0 :=
  AnalyticAt.pi (f := fun v u => D.movedVertex u v) D.analyticAt_movedVertex_apply

theorem tendsto_movedVertex : Tendsto D.movedVertex (𝓝 0) (𝓝 D.develop) := by
  simpa only [D.movedVertex_zero] using D.analyticAt_movedVertex.continuousAt.tendsto

theorem tendsto_movedTarget :
    Tendsto (fun u => D.movedVertex u D.boundary.target) (𝓝 0) (𝓝 1) := by
  simpa only [D.develop_target] using D.tendsto_movedVertex.apply_nhds D.boundary.target

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Metric Set Topology TerminalRefinement

namespace SegmentNormalization

theorem circleMap_div (T c : ℂ) (ρ t : ℝ) :
    circleMap c ρ t / T = circleMap (c / T) (ρ / ‖T‖) (t - T.arg) := by
  simpa only [toUnit_apply, sub_zero, dist_zero_left] using toUnit_circleMap 0 T c ρ t

end SegmentNormalization

namespace AuxiliaryDevelopment

open SegmentNormalization EuclideanGeometry

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

def normalizedVertex (u : Fin (n + 1) → ℂ) (v : D.boundary.Vertex) : ℂ :=
  D.movedVertex u v / D.movedVertex u D.boundary.target

@[simp] theorem normalizedVertex_zero : D.normalizedVertex 0 = D.develop := by
  funext v
  rw [normalizedVertex, D.movedVertex_zero, D.develop_target, div_one]

theorem analyticAt_normalizedVertex_apply (v : D.boundary.Vertex) :
    AnalyticAt ℂ (fun u => D.normalizedVertex u v) 0 :=
  (D.analyticAt_movedVertex_apply v).fun_div (D.analyticAt_movedVertex_apply D.boundary.target)
    (by simp)

theorem analyticAt_normalizedVertex : AnalyticAt ℂ D.normalizedVertex 0 :=
  AnalyticAt.pi (f := fun v u => D.normalizedVertex u v) D.analyticAt_normalizedVertex_apply

theorem tendsto_normalizedVertex : Tendsto D.normalizedVertex (𝓝 0) (𝓝 D.develop) := by
  simpa only [D.normalizedVertex_zero] using D.analyticAt_normalizedVertex.continuousAt.tendsto

theorem normalizedVertex_vertexMap {u : Fin (n + 1) → ℂ} (hu : ∀ i, u i ≠ -1)
    (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    D.normalizedVertex u (D.vertexMap i x) =
      D.movedCellVertex u i x / D.movedVertex u D.boundary.target := by
  rw [normalizedVertex, D.movedVertex_vertexMap hu]

theorem normalizedVertex_fixed {u : Fin (n + 1) → ℂ} (hu : ∀ i, u i ≠ -1)
    (ht : D.movedVertex u D.boundary.target ≠ 0) :
    D.normalizedVertex u D.boundary.source = 0 ∧ D.normalizedVertex u D.boundary.target = 1 := by
  simp only [normalizedVertex, (D.movedVertex_fixed hu).1, zero_div, div_self ht, and_self]

theorem eventually_normalizedVertex :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), AnalyticAt ℂ D.normalizedVertex u ∧
      D.normalizedVertex u D.boundary.source = 0 ∧ D.normalizedVertex u D.boundary.target = 1 := by
  filter_upwards [D.analyticAt_normalizedVertex.eventually_analyticAt, D.eventually_pinDomain,
    D.tendsto_movedTarget.eventually_ne one_ne_zero] with u ha hu ht
  exact ⟨ha, D.normalizedVertex_fixed hu.1 ht⟩

def movedCellCenter (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℂ :=
  (D.cell i).variationCenter (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

def movedCellRadius (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℝ :=
  (D.cell i).variationRadius (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

def movedCellAngles (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (D.cell i).Vertex → ℝ :=
  (D.cell i).variationAngles (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

def normalizedCenter (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℂ :=
  D.movedCellCenter u i / D.movedVertex u D.boundary.target

def normalizedRadius (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℝ :=
  D.movedCellRadius u i / ‖D.movedVertex u D.boundary.target‖

def normalizedAngles (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (D.cell i).Vertex → ℝ :=
  lifts 0 (D.movedVertex u D.boundary.target) (D.movedCellAngles u i)

omit [NeZero n] in
private theorem tendsto_param (i : Fin (n + 1)) :
    Tendsto (fun u : Fin (n + 1) → ℂ => u i) (𝓝 0) (𝓝 0) :=
  (continuous_apply i).tendsto 0

theorem eventually_normalizedOrder :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ i : Fin (n + 1),
      0 < D.normalizedRadius u i ∧ Ordered (D.normalizedAngles u i) ∧
        ∀ x, circleMap (D.normalizedCenter u i) (D.normalizedRadius u i)
          (D.normalizedAngles u i x) = D.normalizedVertex u (D.vertexMap i x) := by
  filter_upwards [D.eventually_pinDomain, D.tendsto_movedTarget.eventually_ne one_ne_zero,
    eventually_all.mpr (fun i => (tendsto_param i).eventually
      ((D.cell i).eventually_variationOrder (D.pins_ne i)))] with u hu ht hc i
  obtain ⟨hr, ho, hv⟩ := hc i _ _ (hu.2.1 i)
  refine ⟨div_pos hr (norm_pos_iff.mpr ht), ordered_lifts _ _ ho, fun x => ?_⟩
  rw [D.normalizedVertex_vertexMap hu.1, normalizedCenter, normalizedRadius,
    normalizedAngles, lifts, sub_zero, ← circleMap_div]
  exact congrArg (· / D.movedVertex u D.boundary.target) (hv x)

theorem tendsto_normalizedAngles (i : Fin (n + 1)) :
    Tendsto (fun u => D.normalizedAngles u i) (𝓝 0) (𝓝 (D.cell i).θ) := by
  have h := D.tendsto_pinTargets i
  have ha := (D.cell i).tendsto_variationAngles (D.pins_ne i) h.fst_nhds h.snd_nhds
    (tendsto_param i)
  have ht := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp D.tendsto_movedTarget
  refine tendsto_pi_nhds.mpr fun x => ?_
  simpa only [normalizedAngles, lifts, Function.comp_apply, sub_zero, Complex.arg_one] using!
    (ha.apply_nhds x).sub ht

theorem tendsto_normalizedOppositeAngles (i : Fin (n + 1)) :
    Tendsto (fun u => oppositeAngle (D.normalizedAngles u i)) (𝓝 0)
      (𝓝 (oppositeAngle (D.cell i).θ)) :=
  tendsto_oppositeAngle (D.tendsto_normalizedAngles i)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open AffineMap Filter Set Topology TerminalRefinement

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

def normalizedLower (u : Fin (n + 1) → ℂ) (r : Fin n) : ℂ :=
  D.normalizedVertex u (D.boundary.joinLower r)

def normalizedUpper (u : Fin (n + 1) → ℂ) (r : Fin n) : ℂ :=
  D.normalizedVertex u (D.boundary.joinUpper r)

def normalizedFraction (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  -(D.normalizedLower u r).im / ((D.normalizedUpper u r).im - (D.normalizedLower u r).im)

def normalizedMark (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  (lineMap (D.normalizedLower u r) (D.normalizedUpper u r) (D.normalizedFraction u r)).re

theorem tendsto_normalizedLower (r : Fin n) :
    Tendsto (fun u => D.normalizedLower u r) (𝓝 0) (𝓝 (D.separator r).L) := by
  simpa only [normalizedLower, D.develop_joinLower] using
    D.tendsto_normalizedVertex.apply_nhds (D.boundary.joinLower r)

theorem tendsto_normalizedUpper (r : Fin n) :
    Tendsto (fun u => D.normalizedUpper u r) (𝓝 0) (𝓝 (D.separator r).U) := by
  simpa only [normalizedUpper, D.develop_joinUpper] using
    D.tendsto_normalizedVertex.apply_nhds (D.boundary.joinUpper r)

theorem tendsto_normalizedFraction :
    Tendsto D.normalizedFraction (𝓝 0) (𝓝 fun r => (D.separator r).fraction) := by
  refine tendsto_pi_nhds.mpr fun r => ?_
  have hl := (D.tendsto_normalizedLower r).im
  exact hl.neg.div ((D.tendsto_normalizedUpper r).im.sub hl) (D.separator r).height_pos.ne'

theorem tendsto_normalizedMark :
    Tendsto D.normalizedMark (𝓝 0) (𝓝 fun r => (D.separator r).u) := by
  refine tendsto_pi_nhds.mpr fun r => ?_
  have h := (D.tendsto_normalizedLower r).lineMap (D.tendsto_normalizedUpper r)
    (D.tendsto_normalizedFraction.apply_nhds r)
  simpa only [Separator.lineMap_fraction, Complex.ofReal_re] using! h.re

theorem eventually_strictMono_normalizedMark :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), StrictMono (D.normalizedMark u) := by
  have h := D.tendsto_normalizedMark
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
  exact (h.apply_nhds i).eventually_lt (h.apply_nhds j) (D.strictMono_separator_u hij)

structure NormalizedCrossings (u : Fin (n + 1) → ℂ) : Prop where
  lower : ∀ r, (D.normalizedLower u r).im < 0
  upper : ∀ r, 0 < (D.normalizedUpper u r).im
  interior : ∀ r, D.normalizedMark u r ∈ Ioo 0 1
  strictMono : StrictMono (D.normalizedMark u)
  source : D.normalizedVertex u D.boundary.source = 0
  target : D.normalizedVertex u D.boundary.target = 1
  radius_pos : ∀ i, 0 < D.normalizedRadius u i
  ordered : ∀ i, Ordered (D.normalizedAngles u i)
  vertex : ∀ i x, circleMap (D.normalizedCenter u i) (D.normalizedRadius u i)
    (D.normalizedAngles u i x) = D.normalizedVertex u (D.vertexMap i x)

theorem eventually_normalizedCrossings :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), D.NormalizedCrossings u := by
  have hl := eventually_all.mpr fun r =>
    (D.tendsto_normalizedLower r).im.eventually_lt_const (D.separator r).lower
  have hh := eventually_all.mpr fun r =>
    (D.tendsto_normalizedUpper r).im.eventually_const_lt (D.separator r).upper
  have hm : ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ r, D.normalizedMark u r ∈ Ioo 0 1 :=
    eventually_all.mpr fun r => (D.tendsto_normalizedMark.apply_nhds r).eventually
      (isOpen_Ioo.eventually_mem (D.separator r).interior)
  filter_upwards [hl, hh, hm, D.eventually_strictMono_normalizedMark,
    D.eventually_normalizedVertex, D.eventually_normalizedOrder] with u hL hU hi hs hv hc
  exact ⟨hL, hU, hi, hs, hv.2.1, hv.2.2, fun i => (hc i).1, fun i => (hc i).2.1,
    fun i => (hc i).2.2⟩

namespace NormalizedCrossings

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)
include hu

theorem height_pos (r : Fin n) :
    0 < (D.normalizedUpper u r).im - (D.normalizedLower u r).im :=
  sub_pos.mpr ((hu.lower r).trans (hu.upper r))

theorem fraction_mem (r : Fin n) : D.normalizedFraction u r ∈ Ioo 0 1 := by
  refine ⟨div_pos (neg_pos.mpr (hu.lower r)) (hu.height_pos r),
    (div_lt_one (hu.height_pos r)).mpr ?_⟩
  rw [← zero_sub (D.normalizedLower u r).im, sub_lt_sub_iff_right]
  exact hu.upper r

theorem lineMap_fraction (r : Fin n) :
    lineMap (D.normalizedLower u r) (D.normalizedUpper u r) (D.normalizedFraction u r) =
      (D.normalizedMark u r : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]; rfl
  · rw [Complex.ofReal_im, lineMap_apply_module', Complex.add_im, Complex.smul_im,
      smul_eq_mul, Complex.sub_im, normalizedFraction, div_mul_cancel₀ _ (hu.height_pos r).ne',
      neg_add_cancel]

theorem onSide (r : Fin n) :
    (D.normalizedMark u r : ℂ) ∈ openSegment ℝ (D.normalizedLower u r) (D.normalizedUpper u r) :=
  (hu.lineMap_fraction r) ▸ lineMap_mem_openSegment ℝ _ _ (hu.fraction_mem r)

def separator (r : Fin n) : Separator where
  L := D.normalizedLower u r
  U := D.normalizedUpper u r
  u := D.normalizedMark u r
  lower := hu.lower r
  upper := hu.upper r
  interior := hu.interior r
  onSide := hu.onSide r

@[simp] theorem separator_L (r : Fin n) :
    (hu.separator r).L = D.normalizedVertex u (D.boundary.joinLower r) := rfl

@[simp] theorem separator_U (r : Fin n) :
    (hu.separator r).U = D.normalizedVertex u (D.boundary.joinUpper r) := rfl

@[simp] theorem separator_u (r : Fin n) : (hu.separator r).u = D.normalizedMark u r := rfl

@[simp] theorem separator_fraction (r : Fin n) :
    (hu.separator r).fraction = D.normalizedFraction u r := rfl

theorem strictMono_separator_u : StrictMono fun r => (hu.separator r).u := hu.strictMono

theorem exit_endpoints (r : Fin n) :
    let i := r.castSucc
    let k := (D.cell i).exit
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i k) =
      (hu.separator r).L ∧
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i (k + 1)) =
      (hu.separator r).U := by
  simp only [hu.vertex, (D.vertexMap_exit_endpoints r).1, (D.vertexMap_exit_endpoints r).2,
    hu.separator_L, hu.separator_U, and_self]

theorem entry_endpoints (r : Fin n) :
    let i := r.succ
    let k := (D.cell i).entry
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i k) =
      (hu.separator r).U ∧
    circleMap (D.normalizedCenter u i) (D.normalizedRadius u i) (D.normalizedAngles u i (k + 1)) =
      (hu.separator r).L := by
  simp only [hu.vertex, (D.vertexMap_entry_endpoints r).1, (D.vertexMap_entry_endpoints r).2,
    hu.separator_L, hu.separator_U, and_self]

theorem exitSide (r : Fin n) :
    let i := r.castSucc
    (hu.separator r).IsSide (D.normalizedCenter u i) (D.normalizedRadius u i)
      (D.normalizedAngles u i) (D.cell i).exit :=
  Sym2.eq_iff.mpr (.inl (hu.exit_endpoints r))

theorem entrySide (r : Fin n) :
    let i := r.succ
    (hu.separator r).IsSide (D.normalizedCenter u i) (D.normalizedRadius u i)
      (D.normalizedAngles u i) (D.cell i).entry :=
  Sym2.eq_iff.mpr (.inr (hu.entry_endpoints r))

end NormalizedCrossings

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Filter Real Set Topology TerminalRefinement SeparatorLimits

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

namespace NormalizedCrossings

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)

def cut : Fin (n + 2) → Option Separator :=
  Fin.cons none (Fin.snoc (fun r => some (hu.separator r)) none)

@[simp] theorem cut_zero : hu.cut 0 = none := Fin.cons_zero _ _

@[simp] theorem cut_last : hu.cut (Fin.last _) = none := by
  rw [cut, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem cut_internal (r : Fin n) : hu.cut r.castSucc.succ = some (hu.separator r) := by
  rw [cut, Fin.cons_succ, Fin.snoc_castSucc]

theorem cut_none_iff (a : Fin (n + 2)) :
    hu.cut a = none ↔ a = 0 ∨ a = Fin.last _ := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simp
  rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
  · simp [hu.cut_internal, Fin.succ_eq_last_succ]
  · simp [Fin.succ_last]

theorem cut_lt (i : Fin (n + 1)) :
    (hu.cut i.castSucc).elim 0 Separator.u < (hu.cut i.succ).elim 1 Separator.u := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, hu.cut_zero, Option.elim_none]
    cases hu.cut (0 : Fin (n + 1)).succ with
    | none => exact zero_lt_one
    | some d => exact d.interior.1
  | succ r =>
    rw [← Fin.succ_castSucc, hu.cut_internal, Option.elim_some]
    rcases Fin.eq_castSucc_or_eq_last r.succ with ⟨s, h⟩ | h
    · rw [h, hu.cut_internal, Option.elim_some]
      exact hu.strictMono_separator_u (Fin.succ_le_castSucc_iff.mp h.le)
    · rw [h, Fin.succ_last, hu.cut_last, Option.elim_none]
      exact (hu.separator r).interior.2

def cell (i : Fin (n + 1)) : AuxiliaryCell (hu.cut i.castSucc) (hu.cut i.succ) where
  n := (D.cell i).n
  size := (D.cell i).size
  center := D.normalizedCenter u i
  radius := D.normalizedRadius u i
  radius_pos := hu.radius_pos i
  θ := D.normalizedAngles u i
  ordered := hu.ordered i
  entry := (D.cell i).entry
  exit := (D.cell i).exit
  entryAt := by
    cases i using Fin.cases with
    | zero =>
      rw [show hu.cut (0 : Fin (n + 1)).castSucc = none from hu.cut_zero,
        Option.elim_none, hu.vertex, D.vertexMap_source]
      exact hu.source
    | succ r =>
      rw [show hu.cut r.succ.castSucc = some (hu.separator r) from hu.cut_internal r]
      exact hu.entrySide r
  exitAt := by
    cases i using Fin.lastCases with
    | last =>
      rw [show hu.cut (Fin.last n).succ = none from hu.cut_last,
        Option.elim_none, hu.vertex, D.vertexMap_target]
      exact hu.target
    | cast r =>
      rw [hu.cut_internal]
      exact hu.exitSide r
  lt := hu.cut_lt i

def development : AuxiliaryDevelopment n where
  d := hu.cut
  none_iff := hu.cut_none_iff
  cell := hu.cell

@[simp] theorem development_separator (r : Fin n) :
    hu.development.separator r = hu.separator r :=
  Option.some.inj ((hu.development.d_internal r).symm.trans (hu.cut_internal r))

theorem development_vertex (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    (hu.development.cell i).vertex x = D.normalizedVertex u (D.vertexMap i x) :=
  hu.vertex i x

theorem develop_vertexMap (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    hu.development.develop (hu.development.vertexMap i x) =
      D.normalizedVertex u (D.vertexMap i x) :=
  (hu.development.develop_vertexMap i x).trans (hu.development_vertex i x)

end NormalizedCrossings

def normalizedExitAngle (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  oppositeAngle (D.normalizedAngles u r.castSucc) (D.cell r.castSucc).exit

def normalizedEntryAngle (u : Fin (n + 1) → ℂ) (r : Fin n) : ℝ :=
  oppositeAngle (D.normalizedAngles u r.succ) (D.cell r.succ).entry

theorem tendsto_normalizedExitAngle :
    Tendsto D.normalizedExitAngle (𝓝 0) (𝓝 D.exitAngle) :=
  tendsto_pi_nhds.mpr fun r =>
    (D.tendsto_normalizedOppositeAngles r.castSucc).apply_nhds (D.cell r.castSucc).exit

theorem tendsto_normalizedEntryAngle :
    Tendsto D.normalizedEntryAngle (𝓝 0) (𝓝 D.entryAngle) :=
  tendsto_pi_nhds.mpr fun r =>
    (D.tendsto_normalizedOppositeAngles r.succ).apply_nhds (D.cell r.succ).entry

namespace NormalizedCrossings

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)

theorem strictlyLegal_iff :
    hu.development.StrictlyLegal ↔
      ∀ r, D.normalizedExitAngle u r + D.normalizedEntryAngle u r < π :=
  Iff.rfl

end NormalizedCrossings

structure NormalizedVariation (u : Fin (n + 1) → ℂ) : Prop extends D.NormalizedCrossings u where
  strictlyLegal : toNormalizedCrossings.development.StrictlyLegal

theorem eventually_normalizedVariation (h : D.StrictlyLegal) :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), D.NormalizedVariation u := by
  have hs := D.tendsto_normalizedExitAngle.add D.tendsto_normalizedEntryAngle
  have hl := eventually_all.mpr fun r => (hs.apply_nhds r).eventually_lt_const (h r)
  filter_upwards [D.eventually_normalizedCrossings, hl] with u hu hu'
  exact ⟨hu, hu.strictlyLegal_iff.mpr hu'⟩

namespace NormalizedVariation

variable {D} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedVariation u)

def test : AuxiliaryTest n := ⟨hu.development, hu.strictlyLegal⟩

theorem test_toAuxiliaryDevelopment : hu.test.toAuxiliaryDevelopment = hu.development := rfl

end NormalizedVariation

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open BoundaryRun

variable {M B n : ℕ} {r₀ : ℝ}

theorem BoundaryRun.steps_le_of_step {m : ℕ} [NeZero m] (f : Fin m → Fin (n + 1))
    (hf : ∀ x, f (x + 1) = f x ∨ f (x + 1) = f x + 1) (a b : Fin m) :
    steps (f a) (f b) ≤ (b - a).val := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    change steps (f a) (f b) ≤ steps a b
    induction h : steps a b generalizing a with
    | zero =>
      rw [(steps_eq_zero_iff _ _).mp h, (steps_eq_zero_iff _ _).mpr rfl]
    | succ t ih =>
      have hab : a ≠ b := by
        intro he
        rw [(steps_eq_zero_iff _ _).mpr he] at h
        exact Nat.succ_ne_zero _ h.symm
      have htail := ih (a + 1) (Nat.succ.inj ((steps_skip_first hab).trans h))
      by_cases he : f a = f b
      · rw [(steps_eq_zero_iff _ _).mpr he]
        exact Nat.zero_le _
      rcases hf a with hs | hs
      · rw [hs] at htail
        exact Nat.le_succ_of_le htail
      · rw [hs] at htail
        rw [← steps_skip_first he]
        exact Nat.succ_le_succ htail

namespace AuxiliaryDevelopment

variable (A : AuxiliaryDevelopment n)

private theorem steps_from_incidence {m : ℕ} {x y : Fin (m + 1)} (hxy : x ≠ y)
    {d : Option Separator} {p : Prop} [Decidable p] (hd : d = none ↔ p) :
    steps x y = steps (d.elim x (fun _ => x + 1)) y + (if p then 0 else 1) := by
  cases d with
  | none => rw [if_pos (hd.mp rfl), Option.elim_none, add_zero]
  | some _ =>
    rw [if_neg (hd.not.mp (Option.some_ne_none _)), Option.elim_some]
    exact (steps_skip_first hxy).symm

theorem steps_entry_exit (i : Fin (n + 1)) :
    steps (A.cell i).entry (A.cell i).exit =
      A.boundary.lowerSteps i + (if i = 0 then 0 else 1) :=
  steps_from_incidence (A.cell i).entry_ne_exit (A.entry_none_iff i)

theorem steps_exit_entry (i : Fin (n + 1)) :
    steps (A.cell i).exit (A.cell i).entry =
      A.boundary.upperSteps i + (if i = Fin.last n then 0 else 1) :=
  steps_from_incidence (A.cell i).entry_ne_exit.symm (A.exit_none_iff i)

end AuxiliaryDevelopment

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

@[simp] theorem survivingCell_eq_zero_iff (a : Fin (D.blockCount + 1)) :
    D.survivingCell a = 0 ↔ a = 0 := by
  rw [← D.survivingCell_zero, D.survivingCell.injective.eq_iff]

@[simp] theorem survivingCell_eq_last_iff (a : Fin (D.blockCount + 1)) :
    D.survivingCell a = Fin.last n ↔ a = Fin.last _ := by
  rw [← D.survivingCell_last, D.survivingCell.injective.eq_iff]

theorem steps_cellIndex (t : ℕ) (k : Fin (n + 1)) (x y : D.boundary.CellVertex k) :
    steps (D.cellIndex t k x) (D.cellIndex t k y) = (y - x).val := by
  simp only [steps, Fin.val_sub, Fin.coe_orderIso_apply, D.cellSize_eq t k]

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

theorem steps_contractIndex_le (k : Fin (n + 1)) (x y : D.boundary.CellVertex k) :
    steps (C.contractIndex k x) (C.contractIndex k y) ≤ (y - x).val := by
  refine steps_le_of_step (C.contractIndex k) (fun z => ?_) x y
  rcases (C.gap_mem k z).1.eq_or_lt with hz | hz
  · exact .inl ((C.contractIndex_eq_succ_iff k z).mpr hz.symm).symm
  · exact .inr (C.contractIndex_add_one_of_pos k hz)

theorem contractedDevelopment_lowerSteps_le (a : Fin (D.blockCount + 1)) :
    C.contractedDevelopment.boundary.lowerSteps a ≤ D.boundary.lowerSteps (D.survivingCell a) := by
  have h := C.steps_contractIndex_le (D.survivingCell a) (C.entry _) (C.exit _)
  change steps (C.contractedDevelopment.cell a).entry (C.contractedDevelopment.cell a).exit ≤ _ at h
  rw [← D.steps_cellIndex 0, C.index_entry, C.index_exit, C.contractedDevelopment.steps_entry_exit,
    (D.test 0).toAuxiliaryDevelopment.steps_entry_exit, D.fixed 0] at h
  simpa only [D.survivingCell_eq_zero_iff, Nat.add_le_add_iff_right] using h

theorem contractedDevelopment_upperSteps_le (a : Fin (D.blockCount + 1)) :
    C.contractedDevelopment.boundary.upperSteps a ≤ D.boundary.upperSteps (D.survivingCell a) := by
  have h := C.steps_contractIndex_le (D.survivingCell a) (C.exit _) (C.entry _)
  change steps (C.contractedDevelopment.cell a).exit (C.contractedDevelopment.cell a).entry ≤ _ at h
  rw [← D.steps_cellIndex 0, C.index_exit, C.index_entry, C.contractedDevelopment.steps_exit_entry,
    (D.test 0).toAuxiliaryDevelopment.steps_exit_entry, D.fixed 0] at h
  simpa only [D.survivingCell_eq_last_iff, Nat.add_le_add_iff_right] using h

theorem contractedDevelopment_charge_add_le (m : ℕ) :
    C.contractedDevelopment.boundary.charge m + 6 * m * (n - D.blockCount) ≤ D.boundary.charge m :=
  D.boundary.charge_add_le_of_contraction C.contractedDevelopment.boundary m
    D.survivingCell.toEmbedding C.contractedDevelopment_lowerSteps_le
    C.contractedDevelopment_upperSteps_le

theorem contractedDevelopment_charge_add_le_leastBudget :
    C.contractedDevelopment.boundary.charge M + 6 * M * (n - D.blockCount) ≤ leastBudget M B :=
  (C.contractedDevelopment_charge_add_le M).trans_eq D.charge_eq

theorem contractedDevelopment_charge_le :
    C.contractedDevelopment.boundary.charge M ≤ leastBudget M B :=
  (Nat.le_add_right _ _).trans C.contractedDevelopment_charge_add_le_leastBudget

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Set
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def projectCell (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.contractedDevelopment.boundary.Vertex := by
  classical
  exact if hk : k ∈ range D.survivingCell then
    C.contractedVertexMap hk.choose (Fin.cast (congrArg D.boundary.cellSize hk.choose_spec.symm) x)
  else
    let i := ((D.notMem_range_survivingCell_iff k).mp hk).choose
    if (C.vertex k x).im < 0 then C.contractedDevelopment.boundary.joinLower (D.blockIndex i)
    else C.contractedDevelopment.boundary.joinUpper (D.blockIndex i)

@[simp] theorem projectCell_survivingCell (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.projectCell (D.survivingCell a) x = C.contractedVertexMap a x := by
  have h : D.survivingCell a ∈ range D.survivingCell := mem_range_self a
  rw [projectCell, dif_pos h]
  suffices ∀ b (e : D.survivingCell b = D.survivingCell a),
      C.contractedVertexMap b (Fin.cast (congrArg D.boundary.cellSize e.symm) x) =
        C.contractedVertexMap a x from this _ h.choose_spec
  intro b e
  obtain rfl := D.survivingCell.injective e
  rfl

theorem projectCell_of_notMem {i : Fin n} (hi : i.succ ∉ range D.survivingCell)
    (x : D.boundary.CellVertex i.succ) :
    C.projectCell i.succ x = if (C.vertex i.succ x).im < 0 then
      C.contractedDevelopment.boundary.joinLower (D.blockIndex i)
    else C.contractedDevelopment.boundary.joinUpper (D.blockIndex i) := by
  have h := (D.notMem_range_survivingCell_iff i.succ).mp hi
  obtain ⟨_, he, _, _⟩ := h.choose_spec
  simp only [projectCell, dif_neg hi, Fin.succ_injective _ he]

theorem projectCell_exit_endpoints (j : Fin n) :
    C.projectCell j.castSucc (C.exit _) =
        C.contractedDevelopment.boundary.joinLower (D.blockIndex j) ∧
      C.projectCell j.castSucc (C.exit _ + 1) =
        C.contractedDevelopment.boundary.joinUpper (D.blockIndex j) := by
  by_cases hj : j.castSucc ∈ range D.survivingCell
  · obtain ⟨a, ha⟩ := hj
    rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
    · have he := Fin.castSucc_injective _ ((D.survivingCell_castSucc b).symm.trans ha)
      rw [← ha, ← he, D.blockIndex_blockFirst, C.projectCell_survivingCell,
        C.projectCell_survivingCell]
      exact C.contractedVertexMap_exit_endpoints b
    · exact (j.castSucc_ne_last (ha.symm.trans D.survivingCell_last)).elim
  obtain ⟨i, l, hi, hl, hu⟩ := (D.notMem_range_survivingCell_iff _).mp hj
  obtain rfl := Fin.castSucc_injective _ hl
  have hb : D.blockIndex i = D.blockIndex l :=
    D.blockMark.injective (by simpa only [D.blockMark_blockIndex] using hu)
  have he := C.exit_endpoints l
  rw [← hi] at he hj ⊢
  rw [C.projectCell_of_notMem hj, C.projectCell_of_notMem hj, hb, he.1, he.2,
    if_pos (D.heights l).1, if_neg (D.heights l).2.not_gt]
  exact ⟨rfl, rfl⟩

theorem projectCell_entry_endpoints (i : Fin n) :
    C.projectCell i.succ (C.entry _) =
        C.contractedDevelopment.boundary.joinUpper (D.blockIndex i) ∧
      C.projectCell i.succ (C.entry _ + 1) =
        C.contractedDevelopment.boundary.joinLower (D.blockIndex i) := by
  by_cases hi : i.succ ∈ range D.survivingCell
  · obtain ⟨a, ha⟩ := hi
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · exact (i.succ_ne_zero (ha.symm.trans D.survivingCell_zero)).elim
    · have he := Fin.succ_injective _ ((D.survivingCell_succ b).symm.trans ha)
      rw [← ha, ← he, D.blockIndex_blockLast, C.projectCell_survivingCell,
        C.projectCell_survivingCell]
      exact C.contractedVertexMap_entry_endpoints b
  rw [C.projectCell_of_notMem hi, C.projectCell_of_notMem hi,
    (C.entry_endpoints i).1, (C.entry_endpoints i).2,
    if_neg (D.heights i).2.not_gt, if_pos (D.heights i).1]
  exact ⟨rfl, rfl⟩

theorem develop_projectCell (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.contractedDevelopment.develop (C.projectCell k x) = C.vertex k x := by
  by_cases hk : k ∈ range D.survivingCell
  · obtain ⟨a, rfl⟩ := hk
    rw [C.projectCell_survivingCell, C.develop_contractedVertexMap]
  obtain ⟨i, _, rfl, _, _⟩ := (D.notMem_range_survivingCell_iff k).mp hk
  rw [C.projectCell_of_notMem hk]
  rcases C.vertex_eq_endpoint_of_notMem hk x with h | h
  · rw [h, if_pos (D.heights i).1, AuxiliaryDevelopment.develop_joinLower,
      C.contractedDevelopment_separator_blockIndex]
    rfl
  · rw [h, if_neg (D.heights i).2.not_gt, AuxiliaryDevelopment.develop_joinUpper,
      C.contractedDevelopment_separator_blockIndex]
    rfl

theorem projectCell_step (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.projectCell k x = C.projectCell k (x + 1) ∨
      C.contractedDevelopment.boundary.H.Adj (C.projectCell k x) (C.projectCell k (x + 1)) := by
  by_cases hk : k ∈ range D.survivingCell
  · obtain ⟨a, rfl⟩ := hk
    rw [C.projectCell_survivingCell, C.projectCell_survivingCell]
    rcases (C.gap_mem _ x).1.eq_or_lt with h | h
    · exact .inl ((C.contractedVertexMap_eq_succ_iff a x).mpr h.symm)
    · right
      rw [contractedVertexMap, contractedVertexMap, C.contractIndex_add_one_of_pos _ h]
      exact C.contractedDevelopment.adj_sideMap a _
  obtain ⟨i, _, rfl, _, _⟩ := (D.notMem_range_survivingCell_iff k).mp hk
  have e := C.contractedDevelopment.boundary.adj_join (D.blockIndex i)
  rw [C.projectCell_of_notMem hk, C.projectCell_of_notMem hk]
  split_ifs
  exacts [.inl rfl, .inr e, .inr e.symm, .inl rfl]

theorem existsUnique_vertexMap_values {α : Type*} (v : ∀ k, D.boundary.CellVertex k → α)
    (h : ∀ j : Fin n,
      v j.castSucc (C.exit _) = v j.succ (C.entry _ + 1) ∧
      v j.castSucc (C.exit _ + 1) = v j.succ (C.entry _)) :
    ∃! p : D.boundary.Vertex → α, ∀ k x, p (C.vertexMap k x) = v k x := by
  let w := fun k => v k ∘ (D.cellIndex 0 k).symm
  obtain ⟨g, hg, _⟩ := (D.test 0).existsUnique_vertexMap_values w (by
    intro j
    simpa only [w, Function.comp_apply, ← C.index_exit 0, ← C.index_entry 0,
      ← D.cellIndex_add_one, OrderIso.symm_apply_apply] using h j)
  have hv (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
      g (D.boundaryIndex 0 (C.vertexMap k x)) = v k x := by
    rw [C.index_vertexMap, hg]
    exact congrArg (v k) ((D.cellIndex 0 k).symm_apply_apply x)
  refine ⟨g ∘ D.boundaryIndex 0, hv, fun p hp => ?_⟩
  funext z
  obtain ⟨k, x, rfl⟩ := C.exists_vertexMap z
  exact (hp k x).trans (hv k x).symm

theorem existsUnique_boundaryProjection :
    ∃! p : D.boundary.Vertex → C.contractedDevelopment.boundary.Vertex,
      ∀ k x, p (C.vertexMap k x) = C.projectCell k x := by
  apply C.existsUnique_vertexMap_values
  intro j
  obtain ⟨hl, hu⟩ := C.projectCell_exit_endpoints j
  obtain ⟨hu', hl'⟩ := C.projectCell_entry_endpoints j
  exact ⟨hl.trans hl'.symm, hu.trans hu'.symm⟩

def boundaryProjection : D.boundary.Vertex → C.contractedDevelopment.boundary.Vertex :=
  C.existsUnique_boundaryProjection.exists.choose

theorem boundaryProjection_vertexMap (k : Fin (n + 1)) (x : D.boundary.CellVertex k) :
    C.boundaryProjection (C.vertexMap k x) = C.projectCell k x :=
  C.existsUnique_boundaryProjection.exists.choose_spec k x

@[simp] theorem boundaryProjection_survivingCell (a : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a)) :
    C.boundaryProjection (C.vertexMap (D.survivingCell a) x) = C.contractedVertexMap a x :=
  (C.boundaryProjection_vertexMap _ x).trans (C.projectCell_survivingCell a x)

theorem sideAdmissible_pullback {g : C.contractedDevelopment.boundary.Vertex → ℝ}
    (hg : C.contractedDevelopment.boundary.SideAdmissible C.contractedDevelopment.develop g) :
    D.boundary.SideAdmissible C.develop (g ∘ C.boundaryProjection) := by
  apply (C.sideAdmissible_iff _).mpr
  intro k x
  simp only [Function.comp_apply, C.boundaryProjection_vertexMap]
  rw [abs_sub_comm]
  rcases C.projectCell_step k x with h | e
  · rw [h, sub_self, abs_zero]
    exact dist_nonneg
  · simpa only [C.develop_projectCell] using hg e

theorem d_H_boundaryProjection_le (x y : D.boundary.Vertex) :
    C.contractedDevelopment.boundary.d_H C.contractedDevelopment.develop
      (C.boundaryProjection x) (C.boundaryProjection y) ≤ D.boundary.d_H C.develop x y := by
  apply (C.contractedDevelopment.boundary.d_H_le_iff_labels _ _ _ _).mpr
  exact fun _ hg => (C.sideAdmissible_pullback hg).le_d_H x y

theorem d_H_eq_contractedDevelopment (a b : Fin (D.blockCount + 1))
    (x : D.boundary.CellVertex (D.survivingCell a))
    (y : D.boundary.CellVertex (D.survivingCell b)) :
    D.boundary.d_H C.develop (C.vertexMap (D.survivingCell a) x)
        (C.vertexMap (D.survivingCell b) y) =
      C.contractedDevelopment.boundary.d_H C.contractedDevelopment.develop
        (C.contractedVertexMap a x) (C.contractedVertexMap b y) := by
  refine le_antisymm (C.d_H_le_contractedDevelopment a b x y) ?_
  simpa only [C.boundaryProjection_survivingCell] using
    C.d_H_boundaryProjection_le (C.vertexMap _ x) (C.vertexMap _ y)

theorem terminalDistance_eq_contractedDevelopment :
    D.boundary.terminalDistance C.develop =
      C.contractedDevelopment.boundary.terminalDistance C.contractedDevelopment.develop := by
  have h := C.d_H_eq_contractedDevelopment 0 (Fin.last _) (C.entry _) (C.exit _)
  rw [C.contractedVertexMap_source, C.contractedVertexMap_target,
    D.survivingCell_zero, D.survivingCell_last, C.vertexMap_source, C.vertexMap_target] at h
  exact h

theorem tendsto_distance_contractedDevelopment :
    Tendsto (fun t => (D.test t).distance) atTop
      (𝓝 (C.contractedDevelopment.boundary.terminalDistance C.contractedDevelopment.develop)) := by
  rw [← C.terminalDistance_eq_contractedDevelopment]
  exact C.tendsto_distance

theorem contractedDevelopment_terminalDistance_mem :
    r₀ ≤ C.contractedDevelopment.boundary.terminalDistance C.contractedDevelopment.develop := by
  rw [← C.terminalDistance_eq_contractedDevelopment]
  exact C.terminalDistance_mem

end CellLimits

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.CellLimits

open Filter Real Set
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ} {D : SeparatorLimits M B r₀ n}
  (C : CellLimits D) {i j : Fin n}

theorem exitAngle_add_entryAngle_le (i : Fin n) :
    C.exitAngle i + C.entryAngle i ≤ π :=
  le_of_tendsto' ((C.tendsto_exitAngle i).add (C.tendsto_entryAngle i))
    fun t => ((D.test t).strictlyLegal i).le

def hingeDeficit (i : Fin n) : ℝ := π - (C.exitAngle i + C.entryAngle i)

theorem hingeDeficit_nonneg (i : Fin n) : 0 ≤ C.hingeDeficit i :=
  sub_nonneg.mpr (C.exitAngle_add_entryAngle_le i)

theorem entryAngle_add_exitAngle_eq_pi_iff (hij : i.succ = j.castSucc) :
    C.entryAngle i + C.exitAngle j = π ↔ D.u i = D.u j := by
  rw [C.u_eq_iff_gap_add_eq_two_pi hij, entryAngle, exitAngle, ← add_div,
    div_eq_iff two_ne_zero, mul_comm π]

theorem sum_hingeDeficit_of_u_eq (hij : i ≤ j) (hu : D.u i = D.u j) :
    ∑ k ∈ Finset.Icc i j, C.hingeDeficit k = π - (C.exitAngle i + C.entryAngle j) := by
  induction j using Fin.strong_induction_on with
  | _ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp [hingeDeficit]
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr
      (i.succ_pos.trans_le (Fin.succ_le_castSucc_iff.mpr hlt)).ne'
    have hik := Fin.succ_le_succ_iff.mp ((Fin.succ_le_castSucc_iff.mpr hlt).trans_eq hk.symm)
    have hkj := Fin.succ_le_castSucc_iff.mp hk.le
    have he := D.monotone_u.eq_of_ge_of_le hu hik hkj.le
    have hsum := (C.entryAngle_add_exitAngle_eq_pi_iff hk).mpr (he.trans hu)
    have hs : Finset.Icc i j = insert j (Finset.Icc i k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      have hstep : k.val + 1 = j.val := congrArg Fin.val hk
      omega
    rw [hs, Finset.sum_insert (fun h => hkj.not_ge (Finset.mem_Icc.mp h).2),
      ih k hkj hik he.symm, hingeDeficit]
    linarith only [hsum]

theorem contractedDevelopment_deficit (b : Fin D.blockCount) :
    π - (C.contractedDevelopment.exitAngle b + C.contractedDevelopment.entryAngle b) =
      ∑ i ∈ Finset.Icc (D.blockFirst b) (D.blockLast b), C.hingeDeficit i := by
  rw [C.contractedDevelopment_exitAngle, C.contractedDevelopment_entryAngle]
  exact (C.sum_hingeDeficit_of_u_eq (D.blockFirst_le_last b)
    ((D.u_blockFirst b).trans (D.u_blockLast b).symm)).symm

theorem contractedDevelopment_weaklyLegal : C.contractedDevelopment.WeaklyLegal := by
  intro b
  rw [← sub_nonneg, C.contractedDevelopment_deficit]
  exact Finset.sum_nonneg fun i _ => C.hingeDeficit_nonneg i

end DelaunayDirect.SaturatedPrice.CellLimits

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Real
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)
  {m : ℕ} {T : AuxiliaryTest m}

theorem mem_thresholdFamily_of_tieSuppression
    (s : C.contractedDevelopment.TieSuppression T) :
    ⟨m, T⟩ ∈ thresholdFamily M B r₀ :=
  ⟨(s.charge_le M).trans C.contractedDevelopment_charge_le,
    C.contractedDevelopment_terminalDistance_mem.trans s.terminalDistance_le⟩

theorem counts_of_tieSuppression (s : C.contractedDevelopment.TieSuppression T) :
    D.blockCount = n ∧ m = D.blockCount := by
  have hcost := (Nat.add_le_add_right (s.charge_add_le M) _).trans
    C.contractedDevelopment_charge_add_le_leastBudget
  rw [D.threshold.charge_eq D.prices (C.mem_thresholdFamily_of_tieSuppression s)] at hcost
  have hM : 0 < M := lt_of_lt_of_le (by decide : 0 < 3) D.reserve
  refine ⟨D.blockCount_le.eq_or_lt.resolve_right fun h => ?_,
    s.le.eq_or_lt.resolve_right fun h => ?_⟩
  · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) hM) (Nat.sub_pos_of_lt h)
    omega
  · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hM) (Nat.sub_pos_of_lt h)
    omega

theorem no_deletions_or_ties :
    D.blockCount = n ∧ C.contractedDevelopment.StrictlyLegal := by
  obtain ⟨m, _, T, ⟨s⟩⟩ :=
    C.contractedDevelopment.exists_tieSuppression C.contractedDevelopment_weaklyLegal
  obtain ⟨h, hm⟩ := C.counts_of_tieSuppression s
  exact ⟨h, s.eq_iff_strictlyLegal.mp hm⟩

theorem contractedDevelopment_strictlyLegal : C.contractedDevelopment.StrictlyLegal :=
  C.no_deletions_or_ties.2

end CellLimits

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem blockCount_eq : D.blockCount = n := by
  obtain ⟨φ, ⟨C⟩⟩ := D.exists_cellLimits
  exact C.no_deletions_or_ties.1

theorem strictMono_u : StrictMono D.u :=
  D.blockCount_eq_iff.mp D.blockCount_eq

theorem strictMono_blockIndex : StrictMono D.blockIndex := by
  intro i j hij
  rw [← D.blockMark.lt_iff_lt, D.blockMark_blockIndex, D.blockMark_blockIndex]
  exact D.strictMono_u hij

def separatorEquiv : Fin n ≃o Fin D.blockCount :=
  StrictMono.orderIsoOfRightInverse D.blockIndex D.strictMono_blockIndex
    D.blockFirst D.blockIndex_blockFirst

@[simp] theorem blockFirst_blockIndex (i : Fin n) :
    D.blockFirst (D.blockIndex i) = i :=
  D.strictMono_blockIndex.injective (D.blockIndex_blockFirst _)

@[simp] theorem blockLast_blockIndex (i : Fin n) :
    D.blockLast (D.blockIndex i) = i :=
  D.strictMono_blockIndex.injective (D.blockIndex_blockLast _)

theorem survivingCell_incident (i : Fin n) :
    D.survivingCell (D.blockIndex i).castSucc = i.castSucc ∧
      D.survivingCell (D.blockIndex i).succ = i.succ := by
  rw [D.survivingCell_castSucc, D.survivingCell_succ, D.blockFirst_blockIndex,
    D.blockLast_blockIndex]
  exact ⟨rfl, rfl⟩

theorem survivingCell_surjective : Function.Surjective D.survivingCell := by
  intro k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
  · exact ⟨_, (D.survivingCell_incident i).1⟩
  · exact ⟨_, D.survivingCell_last⟩

def survivingCellEquiv : Fin (D.blockCount + 1) ≃o Fin (n + 1) :=
  StrictMono.orderIsoOfSurjective D.survivingCell D.survivingCell.strictMono
    D.survivingCell_surjective

end SeparatorLimits

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def contractedTest : AuxiliaryTest D.blockCount :=
  ⟨C.contractedDevelopment, C.contractedDevelopment_strictlyLegal⟩

theorem contractedTest_mem : ⟨D.blockCount, C.contractedTest⟩ ∈ thresholdFamily M B r₀ :=
  ⟨C.contractedDevelopment_charge_le, C.contractedDevelopment_terminalDistance_mem⟩

theorem tendsto_distance_contractedTest :
    Tendsto (fun t => (D.test t).distance) atTop (𝓝 C.contractedTest.distance) :=
  C.tendsto_distance_contractedDevelopment

@[simp] theorem contractedTest_separator (i : Fin n) :
    C.contractedTest.separator (D.separatorEquiv i) = D.separator i :=
  C.contractedDevelopment_separator_blockIndex i

theorem tendsto_separatorTriples_contractedTest :
    Tendsto (fun t => (D.test t).separatorTriples) atTop
      (𝓝 (C.contractedTest.separatorTriples ∘ D.separatorEquiv)) := by
  simp only [Function.comp_def, AuxiliaryDevelopment.separatorTriples, C.contractedTest_separator]
  exact D.converges

theorem contractedTest_separatorSumSq :
    C.contractedTest.separatorSumSq = ∑ i, (‖D.U i‖ ^ 2 + ‖D.L i‖ ^ 2) := by
  unfold AuxiliaryDevelopment.separatorSumSq
  rw [← Equiv.sum_comp D.separatorEquiv.toEquiv]
  simp only [OrderIso.coe_toEquiv, C.contractedTest_separator]
  rfl

theorem tendsto_separatorSumSq_contractedTest :
    Tendsto (fun t => (D.test t).separatorSumSq) atTop (𝓝 C.contractedTest.separatorSumSq) := by
  rw [C.contractedTest_separatorSumSq]
  exact D.tendsto_separatorSumSq

end CellLimits

theorem IsAuxiliaryThreshold.exists_contractedTest_limit (hr : IsAuxiliaryThreshold M B r₀)
    (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (F : ℕ → Σ m, AuxiliaryTest m)
    (hF : ∀ t, F t ∈ thresholdFamily M B r₀) :
    ∃ (n : ℕ) (φ : ℕ ↪o ℕ) (D : SeparatorLimits M B r₀ n) (C : CellLimits D),
      (∀ t, F (φ t) = ⟨n, D.test t⟩) ∧
      ⟨D.blockCount, C.contractedTest⟩ ∈ thresholdFamily M B r₀ ∧
      Tendsto (fun t => (F (φ t)).2.distance) atTop (𝓝 C.contractedTest.distance) ∧
      Tendsto (fun t => (D.test t).separatorTriples) atTop
        (𝓝 (C.contractedTest.separatorTriples ∘ D.separatorEquiv)) ∧
      Tendsto (fun t => (F (φ t)).2.separatorSumSq) atTop (𝓝 C.contractedTest.separatorSumSq) := by
  obtain ⟨n, φ, D, ⟨C⟩, hφ⟩ := hr.exists_cellLimits hw hM F hF
  exact ⟨n, φ, D, C, hφ, C.contractedTest_mem,
    C.tendsto_distance_contractedTest.congr fun t => by rw [hφ t],
    C.tendsto_separatorTriples_contractedTest,
    C.tendsto_separatorSumSq_contractedTest.congr fun t => by rw [hφ t]⟩

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ}

def AuxiliaryCell.perimeter {a b : Option Separator} (P : AuxiliaryCell a b) : ℝ :=
  ∑ x, dist (P.vertex x) (P.vertex (x + 1))

namespace AuxiliaryDevelopment

variable (A : AuxiliaryDevelopment n)

def perimeter : ℝ :=
  ∑ z, A.boundary.edgeLength A.develop (A.boundary.boundarySide z)

def separatorLengthSum : ℝ :=
  ∑ j, dist (A.separator j).L (A.separator j).U

theorem perimeter_nonneg : 0 ≤ A.perimeter :=
  Finset.sum_nonneg fun _ _ => A.boundary.edgeLength_nonneg A.develop _

theorem separatorSumSq_nonneg : 0 ≤ A.separatorSumSq :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem perimeter_eq_sum_runLengths :
    A.perimeter = (∑ i, A.boundary.lowerRunLength A.develop i) +
      ∑ i, A.boundary.upperRunLength A.develop i := by
  unfold perimeter
  rw [← Equiv.sum_comp A.boundary.sideStart, Fintype.sum_sum_type]
  simp only [Fintype.sum_sigma, BoundaryLists.boundarySide_lower,
    BoundaryLists.boundarySide_upper, BoundaryLists.edgeLength_mk,
    BoundaryLists.lowerRunLength, BoundaryLists.upperRunLength]

theorem sum_sideMap {α : Type*} [AddCommMonoid α] (w : Sym2 A.boundary.Vertex → α) :
    ∑ i, ∑ x, w (A.sideMap i x) =
      (∑ z, w (A.boundary.boundarySide z)) + 2 • ∑ j, w (A.boundary.joiningSide j) := by
  let copy : A.boundary.Vertex ⊕ Fin n ⊕ Fin n → A.CellSide :=
    Sum.elim (fun z => A.outerCopy (A.boundary.sideStart.symm z))
      (Sum.elim A.exitCopy A.entryCopy)
  have h : Function.Bijective copy := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
    · intro a
      rcases A.cellSide_cases a with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨.inl (A.boundary.sideStart t), by simp [copy]⟩
      · exact ⟨.inr (.inl j), rfl⟩
      · exact ⟨.inr (.inr j), rfl⟩
    · simp only [Fintype.card_sum, BoundaryLists.Vertex, CellSide, Fintype.card_sigma,
        AuxiliaryCell.Vertex, Fintype.card_fin, A.sum_cell_sizes, two_mul]
  simpa only [Fintype.sum_sigma, Fintype.sum_sum_type, copy, Sum.elim_inl, Sum.elim_inr,
    A.sideMap_outerCopy, Equiv.apply_symm_apply, exitCopy, entryCopy, A.sideMap_exit,
    A.sideMap_entry, two_nsmul] using (h.sum_comp (fun a => w (A.sideMap a.1 a.2))).symm

theorem sum_cell_perimeters :
    ∑ i, (A.cell i).perimeter = A.perimeter + 2 * A.separatorLengthSum := by
  simpa only [AuxiliaryCell.perimeter, perimeter, separatorLengthSum, sideMap,
    BoundaryLists.edgeLength_mk, A.develop_vertexMap, A.edgeLength_joiningSide,
    two_mul, two_nsmul] using A.sum_sideMap (A.boundary.edgeLength A.develop)

theorem perimeter_eq_sub :
    A.perimeter = (∑ i, (A.cell i).perimeter) - 2 * A.separatorLengthSum := by
  rw [A.sum_cell_perimeters, add_sub_cancel_right]

end AuxiliaryDevelopment

namespace CellLimits

variable {D : SeparatorLimits M B r₀ n} (C : CellLimits D)

def cellPerimeter (k : Fin (n + 1)) : ℝ :=
  ∑ x, dist (C.vertex k x) (C.vertex k (x + 1))

theorem tendsto_cellPerimeter (k : Fin (n + 1)) :
    Tendsto (fun t => ((D.test t).cell k).perimeter) atTop (𝓝 (C.cellPerimeter k)) := by
  refine (tendsto_finsetSum Finset.univ fun x _ =>
    (C.tendsto_vertex k x).dist (C.tendsto_vertex k (x + 1))).congr fun t => ?_
  simp only [D.cellIndex_add_one]
  exact Equiv.sum_comp (D.cellIndex t k).toEquiv
    (fun x => dist (((D.test t).cell k).vertex x) (((D.test t).cell k).vertex (x + 1)))

theorem sum_dist_contractedVertex (k : Fin (n + 1)) :
    ∑ i, dist (C.contractedVertex k i) (C.contractedVertex k (i + 1)) =
      C.cellPerimeter k := by
  let f := fun x => dist (C.vertex k x) (C.vertex k (x + 1))
  have h : ∑ x ∈ C.positiveGaps k, f x = C.cellPerimeter k := by
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    exact (C.dist_eq_zero_iff k x).mpr ((C.notMem_positiveGaps k x).mp hx)
  simp only [C.contractedVertex_add_one]
  exact (Equiv.sum_comp (C.contractedNumbering k).toEquiv
    (fun j => f (CyclicContraction.start (C.positiveGaps k) j))).trans
      ((CyclicContraction.sum_start _ f).trans h)

theorem contractedTest_cell_perimeter (a : Fin (D.blockCount + 1)) :
    (C.contractedTest.cell a).perimeter = C.cellPerimeter (D.survivingCell a) := by
  have hv (i : (C.contractedTest.cell a).Vertex) :
      (C.contractedTest.cell a).vertex i = C.contractedVertex (D.survivingCell a) i :=
    C.circleMap_contractedAngles _ i
  simp only [AuxiliaryCell.perimeter, hv]
  exact C.sum_dist_contractedVertex _

theorem contractedTest_sum_cell_perimeters :
    ∑ a, (C.contractedTest.cell a).perimeter = ∑ k, C.cellPerimeter k := by
  simp only [C.contractedTest_cell_perimeter]
  exact Equiv.sum_comp D.survivingCellEquiv.toEquiv C.cellPerimeter

theorem tendsto_sum_cell_perimeters_contractedTest :
    Tendsto (fun t => ∑ k, ((D.test t).cell k).perimeter) atTop
      (𝓝 (∑ a, (C.contractedTest.cell a).perimeter)) := by
  rw [C.contractedTest_sum_cell_perimeters]
  exact tendsto_finsetSum _ fun k _ => C.tendsto_cellPerimeter k

theorem contractedTest_separatorLengthSum :
    C.contractedTest.separatorLengthSum = ∑ j, dist (D.L j) (D.U j) := by
  unfold AuxiliaryDevelopment.separatorLengthSum
  rw [← Equiv.sum_comp D.separatorEquiv.toEquiv]
  simp only [OrderIso.coe_toEquiv, C.contractedTest_separator]
  rfl

theorem tendsto_separatorLengthSum_contractedTest :
    Tendsto (fun t => (D.test t).separatorLengthSum) atTop
      (𝓝 C.contractedTest.separatorLengthSum) := by
  rw [C.contractedTest_separatorLengthSum]
  exact tendsto_finsetSum _ fun j _ => (D.tendsto_L j).dist (D.tendsto_U j)

theorem tendsto_perimeter_contractedTest :
    Tendsto (fun t => (D.test t).perimeter) atTop (𝓝 C.contractedTest.perimeter) := by
  rw [C.contractedTest.perimeter_eq_sub]
  exact (C.tendsto_sum_cell_perimeters_contractedTest.sub
    (C.tendsto_separatorLengthSum_contractedTest.const_mul 2)).congr
      fun t => (D.test t).perimeter_eq_sub.symm

end CellLimits

def AuxiliaryTest.triple (T : AuxiliaryTest n) : ℝ × ℝ × ℝ :=
  (T.distance, T.perimeter, T.separatorSumSq)

def thresholdTriples (M B : ℕ) (r₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun a => a.2.triple) '' thresholdFamily M B r₀

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r₀)
include hr

theorem thresholdTriples_nonempty : (thresholdTriples M B r₀).Nonempty :=
  hr.nonempty.image _

theorem exists_triple_limit (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M)
    (F : ℕ → Σ m, AuxiliaryTest m) (hF : ∀ t, F t ∈ thresholdFamily M B r₀) :
    ∃ (m : ℕ) (φ : ℕ ↪o ℕ) (T : AuxiliaryTest m), ⟨m, T⟩ ∈ thresholdFamily M B r₀ ∧
      Tendsto (fun t => (F (φ t)).2.triple) atTop (𝓝 T.triple) := by
  obtain ⟨n, φ, D, C, hφ, hm, hd, _, hQ⟩ := hr.exists_contractedTest_limit hw hM F hF
  have hp : Tendsto (fun t => (F (φ t)).2.perimeter) atTop (𝓝 C.contractedTest.perimeter) :=
    C.tendsto_perimeter_contractedTest.congr fun t => by rw [hφ t]
  exact ⟨D.blockCount, φ, C.contractedTest, hm, hd.prodMk_nhds (hp.prodMk_nhds hQ)⟩

theorem isSeqCompact_thresholdTriples (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) :
    IsSeqCompact (thresholdTriples M B r₀) := by
  intro x hx
  change ∀ t, ∃ a ∈ thresholdFamily M B r₀, a.2.triple = x t at hx
  choose F hF heq using hx
  obtain ⟨m, φ, T, hT, ht⟩ := hr.exists_triple_limit hw hM F hF
  exact ⟨T.triple, ⟨⟨m, T⟩, hT, rfl⟩, φ, φ.strictMono, ht.congr fun t => heq (φ t)⟩

theorem isCompact_thresholdTriples (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) :
    IsCompact (thresholdTriples M B r₀) :=
  (hr.isSeqCompact_thresholdTriples hw hM).isCompact

end IsAuxiliaryThreshold

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter
open scoped Topology

variable {M B n m : ℕ} {r₀ δ ξ : ℝ}

def tripleObjective (δ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  x.1 + δ * x.2.1 + δ ^ 2 * x.2.2

theorem continuous_tripleObjective (δ : ℝ) : Continuous (tripleObjective δ) :=
  (continuous_fst.add (continuous_snd.fst.const_mul δ)).add
    (continuous_snd.snd.const_mul (δ ^ 2))

namespace AuxiliaryTest

def objective (T : AuxiliaryTest n) (δ : ℝ) : ℝ := tripleObjective δ T.triple

theorem objective_eq (T : AuxiliaryTest n) (δ : ℝ) :
    T.objective δ = T.distance + δ * T.perimeter + δ ^ 2 * T.separatorSumSq := rfl

theorem distance_le_objective (T : AuxiliaryTest n) (hδ : 0 ≤ δ) :
    T.distance ≤ T.objective δ :=
  (le_add_of_nonneg_right (mul_nonneg hδ T.perimeter_nonneg)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg δ) T.separatorSumSq_nonneg))

def Maximizes (T : AuxiliaryTest n) (M B : ℕ) (r₀ δ : ℝ) : Prop :=
  ⟨n, T⟩ ∈ thresholdFamily M B r₀ ∧
    IsMaxOn (tripleObjective δ) (thresholdTriples M B r₀) T.triple

variable {T : AuxiliaryTest n} {U : AuxiliaryTest m}

theorem Maximizes.objective_le (hT : T.Maximizes M B r₀ δ)
    (hU : ⟨m, U⟩ ∈ thresholdFamily M B r₀) :
    U.objective δ ≤ T.objective δ :=
  isMaxOn_iff.mp hT.2 U.triple ⟨⟨m, U⟩, hU, rfl⟩

theorem Maximizes.objective_le_of_distance_le (hT : T.Maximizes M B r₀ δ)
    (hc : U.boundary.charge M ≤ T.boundary.charge M) (hd : T.distance ≤ U.distance) :
    U.objective δ ≤ T.objective δ :=
  hT.objective_le ⟨hc.trans hT.1.1, hT.1.2.trans hd⟩

theorem eventually_lt_terminalDistance (T : AuxiliaryTest n) (hd : r₀ < T.distance) :
    ∀ᶠ p in 𝓝 T.develop, r₀ < T.boundary.terminalDistance p :=
  ((T.boundary.continuous_d_H T.boundary.source T.boundary.target).tendsto
    T.develop).eventually_const_lt hd

end AuxiliaryTest

def supPerimeter (M B : ℕ) (r₀ : ℝ) : ℝ :=
  sSup ((fun x => x.2.1) '' thresholdTriples M B r₀)

def supSeparatorSumSq (M B : ℕ) (r₀ : ℝ) : ℝ :=
  sSup ((fun x => x.2.2) '' thresholdTriples M B r₀)

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r₀) {T : AuxiliaryTest n}
include hr

theorem exists_maximizer (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) (δ : ℝ) :
    ∃ (n : ℕ) (T : AuxiliaryTest n), T.Maximizes M B r₀ δ := by
  obtain ⟨_, ⟨⟨n, T⟩, hT, rfl⟩, hmax⟩ :=
    (hr.isCompact_thresholdTriples hw hM).exists_isMaxOn hr.thresholdTriples_nonempty
      (continuous_tripleObjective δ).continuousOn
  exact ⟨n, T, hT, hmax⟩

theorem perimeter_le_supPerimeter (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) : T.perimeter ≤ supPerimeter M B r₀ :=
  le_csSup ((hr.isCompact_thresholdTriples hw hM).bddAbove_image
    (f := fun x => x.2.1) continuous_snd.fst.continuousOn) ⟨T.triple, ⟨⟨n, T⟩, hT, rfl⟩, rfl⟩

theorem separatorSumSq_le_supSeparatorSumSq (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) : T.separatorSumSq ≤ supSeparatorSumSq M B r₀ :=
  le_csSup ((hr.isCompact_thresholdTriples hw hM).bddAbove_image
    (f := fun x => x.2.2) continuous_snd.snd.continuousOn) ⟨T.triple, ⟨⟨n, T⟩, hT, rfl⟩, rfl⟩


theorem obtain_strict (hw : BddAbove (auxiliaryDistances M (B - 1))) (hM : 3 ≤ M) :
    ∃ (n : ℕ) (T : AuxiliaryTest n) (δ : ℝ), 0 < δ ∧ T.Maximizes M B r₀ δ ∧ r₀ < T.distance := by
  obtain ⟨⟨m,U⟩,hU,hu⟩ := hr.exists_test
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun δ : ℝ => r₀ + δ * supPerimeter M B r₀ +
      δ ^ 2 * supSeparatorSumSq M B r₀) (𝓝[>] 0) (𝓝 r₀) := by
    simpa using ((tendsto_const_nhds (x := r₀)).add
      (h0.mul_const (supPerimeter M B r₀))).add ((h0.pow 2).mul_const (supSeparatorSumSq M B r₀))
  obtain ⟨δ,hδ,he⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually_lt_const hu)).exists
  obtain ⟨n,T,hT⟩ := hr.exists_maximizer hw hM δ
  change 0 < δ at hδ
  refine ⟨n,T,δ,hδ,hT,lt_of_not_ge fun hn => ?_⟩
  exact he.not_ge (((U.distance_le_objective hδ.le).trans (hT.objective_le hU)).trans
    (add_le_add (add_le_add hn
      (mul_le_mul_of_nonneg_left (hr.perimeter_le_supPerimeter hw hM hT.1) hδ.le))
      (mul_le_mul_of_nonneg_left (hr.separatorSumSq_le_supSeparatorSumSq hw hM hT.1)
      (sq_nonneg δ))))

end IsAuxiliaryThreshold
end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter RunGluing SimpleGraph Topology
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {M B : ℕ} {r₀ δ : ℝ}

namespace AuxiliaryDevelopment.NormalizedCrossings

variable {D : AuxiliaryDevelopment n} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedCrossings u)

private theorem skip_eq {a b : Option Separator} (h : a = none ↔ b = none)
    {m : ℕ} (x : Fin (m + 1)) :
    a.elim x (fun _ => x + 1) = b.elim x (fun _ => x + 1) := by
  cases a <;> cases b <;> simp_all

theorem development_lowerStart (i : Fin (n + 1)) :
    (hu.development.cell i).lowerStart = (D.cell i).lowerStart :=
  skip_eq ((hu.development.entry_none_iff i).trans (D.entry_none_iff i).symm) (D.cell i).entry

theorem development_upperEnd (i : Fin (n + 1)) :
    (hu.development.cell i).upperEnd = (D.cell i).upperEnd :=
  skip_eq ((hu.development.exit_none_iff i).trans (D.exit_none_iff i).symm) (D.cell i).exit

theorem development_lowerSteps (i : Fin (n + 1)) :
    (hu.development.cell i).lowerSteps = (D.cell i).lowerSteps :=
  congrArg (fun x => BoundaryRun.steps x (D.cell i).exit) (hu.development_lowerStart i)

theorem development_upperSteps (i : Fin (n + 1)) :
    (hu.development.cell i).upperSteps = (D.cell i).upperSteps :=
  congrArg (fun x => BoundaryRun.steps x (D.cell i).entry) (hu.development_upperEnd i)

theorem development_boundary : hu.development.boundary = D.boundary := by
  rw [AuxiliaryDevelopment.boundary, AuxiliaryDevelopment.boundary, BoundaryLists.mk.injEq]
  exact ⟨funext hu.development_lowerSteps, funext hu.development_upperSteps⟩

theorem development_charge (M : ℕ) :
    hu.development.boundary.charge M = D.boundary.charge M :=
  congrArg (fun b => b.charge M) hu.development_boundary

def boundaryIndex : D.boundary.Vertex ≃o hu.development.boundary.Vertex :=
  Fin.castOrderIso (congrArg (fun b : BoundaryLists n => b.L + b.U) hu.development_boundary.symm)

@[simp] theorem boundaryIndex_add_one (z : D.boundary.Vertex) :
    hu.boundaryIndex (z + 1) = hu.boundaryIndex z + 1 := by
  have hs := congrArg (fun b : BoundaryLists n => b.L + b.U) hu.development_boundary
  simp only [Fin.ext_iff, Fin.coe_orderIso_apply, Fin.val_add, Fin.val_one', hs]

@[simp] theorem boundaryIndex_source :
    hu.boundaryIndex D.boundary.source = hu.development.boundary.source :=
  Fin.ext rfl

@[simp] theorem boundaryIndex_target :
    hu.boundaryIndex D.boundary.target = hu.development.boundary.target :=
  Fin.ext (congrArg BoundaryLists.L hu.development_boundary.symm)

@[simp] theorem boundaryIndex_vertexMap (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    hu.boundaryIndex (D.vertexMap i k) = hu.development.vertexMap i k := by
  rcases (D.cell i).vertices k with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · let x' := x.cast (congrArg Nat.succ (hu.development_lowerSteps i).symm)
    have hx : (hu.development.cell i).lower x' = (D.cell i).lower x :=
      congrArg (fun z => z + (x.val : (D.cell i).Vertex)) (hu.development_lowerStart i)
    rw [D.vertexMap_lower, ← hx, hu.development.vertexMap_lower]
    simp only [Fin.ext_iff, Fin.coe_orderIso_apply, BoundaryLists.val_lower, val_index,
      x', Fin.val_cast, hu.development_lowerSteps]
  · let y' := y.cast (congrArg Nat.succ (hu.development_upperSteps i).symm)
    have hy : (hu.development.cell i).upper y' = (D.cell i).upper y := rfl
    rw [D.vertexMap_upper, ← hy, hu.development.vertexMap_upper]
    simp only [BoundaryLists.val_upper, Fin.ext_iff, Fin.coe_orderIso_apply, val_index,
      y', Fin.val_cast, Fin.val_zero, hu.development_upperSteps, hu.development_boundary]

@[simp] theorem develop_boundaryIndex (z : D.boundary.Vertex) :
    hu.development.develop (hu.boundaryIndex z) = D.normalizedVertex u z := by
  obtain ⟨i, k, rfl⟩ := D.exists_vertexMap z
  rw [hu.boundaryIndex_vertexMap]
  exact hu.develop_vertexMap i k

theorem develop_comp_boundaryIndex :
    hu.development.develop ∘ hu.boundaryIndex = D.normalizedVertex u :=
  funext hu.develop_boundaryIndex

theorem edgeLength_map (e : Sym2 D.boundary.Vertex) :
    hu.development.boundary.edgeLength hu.development.develop (Sym2.map hu.boundaryIndex e) =
      D.boundary.edgeLength (D.normalizedVertex u) e := by
  induction e using Sym2.inductionOn with
  | _ x y => simp only [Sym2.map_mk, BoundaryLists.edgeLength_mk, hu.develop_boundaryIndex]

omit [NeZero n] in
private theorem d_H_cast {A F : BoundaryLists n} (h : A = F) (p : F.Vertex → ℂ)
    (x y : A.Vertex) :
    let e := Fin.castOrderIso (congrArg (fun b : BoundaryLists n => b.L + b.U) h)
    F.d_H p (e x) (e y) = A.d_H (p ∘ e) x y := by
  subst F
  rfl

theorem d_H_boundaryIndex (x y : D.boundary.Vertex) :
    hu.development.boundary.d_H hu.development.develop (hu.boundaryIndex x) (hu.boundaryIndex y) =
      D.boundary.d_H (D.normalizedVertex u) x y := by
  rw [← hu.develop_comp_boundaryIndex]
  exact d_H_cast hu.development_boundary.symm hu.development.develop x y

theorem development_terminalDistance :
    hu.development.boundary.terminalDistance hu.development.develop =
      D.boundary.terminalDistance (D.normalizedVertex u) := by
  simpa only [BoundaryLists.terminalDistance, hu.boundaryIndex_source, hu.boundaryIndex_target] using
    hu.d_H_boundaryIndex D.boundary.source D.boundary.target

theorem development_perimeter :
    hu.development.perimeter =
      ∑ z, D.boundary.edgeLength (D.normalizedVertex u) (D.boundary.boundarySide z) := by
  unfold AuxiliaryDevelopment.perimeter
  rw [← Equiv.sum_comp hu.boundaryIndex.toEquiv]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← hu.edgeLength_map, BoundaryLists.boundarySide, Sym2.map_mk,
    hu.boundaryIndex_add_one, OrderIso.coe_toEquiv]

theorem development_separatorSumSq :
    hu.development.separatorSumSq =
      ∑ r, (‖D.normalizedUpper u r‖ ^ 2 + ‖D.normalizedLower u r‖ ^ 2) := by
  unfold AuxiliaryDevelopment.separatorSumSq
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hu.development_separator]
  rfl

end AuxiliaryDevelopment.NormalizedCrossings

def BoundaryLists.objective (A : BoundaryLists n) (δ : ℝ) (p : A.Vertex → ℂ) : ℝ :=
  A.terminalDistance p + δ * (∑ z, A.edgeLength p (A.boundarySide z)) +
    δ ^ 2 * ∑ r, (‖p (A.joinUpper r)‖ ^ 2 + ‖p (A.joinLower r)‖ ^ 2)

omit [NeZero n] in
@[simp] theorem AuxiliaryTest.boundary_objective (T : AuxiliaryTest n) (δ : ℝ) :
    T.boundary.objective δ T.develop = T.objective δ := by
  simp only [BoundaryLists.objective, AuxiliaryTest.objective_eq, AuxiliaryTest.distance,
    AuxiliaryDevelopment.perimeter, AuxiliaryDevelopment.separatorSumSq,
    T.develop_joinUpper, T.develop_joinLower]

namespace AuxiliaryDevelopment.NormalizedVariation

variable {D : AuxiliaryDevelopment n} {u : Fin (n + 1) → ℂ} (hu : D.NormalizedVariation u)

theorem test_charge (M : ℕ) : hu.test.boundary.charge M = D.boundary.charge M :=
  hu.development_charge M

theorem test_distance :
    hu.test.distance = D.boundary.terminalDistance (D.normalizedVertex u) :=
  hu.development_terminalDistance

theorem test_objective (δ : ℝ) :
    hu.test.objective δ = D.boundary.objective δ (D.normalizedVertex u) := by
  rw [AuxiliaryTest.objective_eq, hu.test_distance, hu.test_toAuxiliaryDevelopment,
    hu.development_perimeter, hu.development_separatorSumSq]
  rfl

theorem test_mem_iff :
    ⟨n, hu.test⟩ ∈ thresholdFamily M B r₀ ↔
      D.boundary.charge M ≤ leastBudget M B ∧
        r₀ ≤ D.boundary.terminalDistance (D.normalizedVertex u) := by
  change hu.test.boundary.charge M ≤ leastBudget M B ∧ r₀ ≤ hu.test.distance ↔ _
  rw [hu.test_charge, hu.test_distance]

end AuxiliaryDevelopment.NormalizedVariation

namespace AuxiliaryTest

variable {T : AuxiliaryTest n}

theorem eventually_normalizedTest_mem (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (hd : r₀ < T.distance) :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∃ hu : T.toAuxiliaryDevelopment.NormalizedVariation u,
      ⟨n, hu.test⟩ ∈ thresholdFamily M B r₀ ∧ r₀ < hu.test.distance := by
  filter_upwards [T.eventually_normalizedVariation T.strictlyLegal,
    T.tendsto_normalizedVertex.eventually (T.eventually_lt_terminalDistance hd)] with u hu h
  exact ⟨hu, hu.test_mem_iff.mpr ⟨hT.1, h.le⟩, h.trans_eq hu.test_distance.symm⟩

theorem Maximizes.isLocalMax_normalizedObjective (hT : T.Maximizes M B r₀ δ)
    (hd : r₀ < T.distance) :
    IsLocalMax (T.boundary.objective δ ∘ T.normalizedVertex) 0 := by
  change ∀ᶠ u in 𝓝 0, T.boundary.objective δ (T.normalizedVertex u) ≤
    T.boundary.objective δ (T.normalizedVertex 0)
  rw [T.normalizedVertex_zero, T.boundary_objective]
  filter_upwards [eventually_normalizedTest_mem hT.1 hd] with u ⟨hu, hm, _⟩
  exact (hu.test_objective δ).symm.trans_le (hT.objective_le hm)

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open SimpleGraph
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] (D : AuxiliaryDevelopment n)

def vertexDisplacement (u : Fin (n + 1) → ℂ) (v : D.boundary.Vertex) : ℂ :=
  D.normalizedVertex u v - D.develop v

@[simp] theorem vertexDisplacement_zero (v : D.boundary.Vertex) :
    D.vertexDisplacement 0 v = 0 := by
  rw [vertexDisplacement, D.normalizedVertex_zero, sub_self]

theorem analyticAt_vertexDisplacement (v : D.boundary.Vertex) :
    AnalyticAt ℂ (fun u => D.vertexDisplacement u v) 0 :=
  (D.analyticAt_normalizedVertex_apply v).fun_sub analyticAt_const

def dartVariation (u : Fin (n + 1) → ℂ) (d : D.boundary.H.Dart) : ℂ :=
  let z := D.develop d.snd - D.develop d.fst
  conj z / (‖z‖ : ℂ) * (D.vertexDisplacement u d.snd - D.vertexDisplacement u d.fst)

@[simp] theorem dartVariation_zero (d : D.boundary.H.Dart) :
    D.dartVariation 0 d = 0 := by
  simp [dartVariation]

theorem analyticAt_dartVariation (d : D.boundary.H.Dart) :
    AnalyticAt ℂ (fun u => D.dartVariation u d) 0 :=
  analyticAt_const.fun_mul ((D.analyticAt_vertexDisplacement d.snd).fun_sub
    (D.analyticAt_vertexDisplacement d.fst))

def edgeVariation (u : Fin (n + 1) → ℂ) (e : D.boundary.H.edgeSet) : ℂ :=
  D.dartVariation u (D.boundary.orient D.develop e)

@[simp] theorem edgeVariation_zero (e : D.boundary.H.edgeSet) :
    D.edgeVariation 0 e = 0 :=
  D.dartVariation_zero _

theorem analyticAt_edgeVariation (e : D.boundary.H.edgeSet) :
    AnalyticAt ℂ (fun u => D.edgeVariation u e) 0 :=
  D.analyticAt_dartVariation _

private theorem norm_add_projection {z : ℂ} (hz : 0 < ‖z‖) (w : ℂ) :
    ‖(‖z‖ : ℂ) + conj z / (‖z‖ : ℂ) * (w - z)‖ = ‖w‖ := by
  have h : conj z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  rw [mul_sub, h, add_sub_cancel, norm_mul, norm_div, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne', one_mul]

theorem norm_add_edgeVariation (u : Fin (n + 1) → ℂ) (e : D.boundary.H.edgeSet) :
    ‖(D.boundary.edgeLength D.develop e.val : ℂ) + D.edgeVariation u e‖ =
      D.boundary.edgeLength (D.normalizedVertex u) e.val := by
  let d := D.boundary.orient D.develop e
  have h (p : D.boundary.Vertex → ℂ) :
      D.boundary.edgeLength p e.val = ‖p d.snd - p d.fst‖ := by
    rw [← D.boundary.edge_orient D.develop e, Dart.edge, BoundaryLists.edgeLength_mk,
      _root_.dist_comm, dist_eq_norm]
  rw [h, h, edgeVariation, dartVariation, vertexDisplacement, vertexDisplacement,
    sub_sub_sub_comm]
  exact norm_add_projection ((D.edgeLength_pos e.property).trans_eq (h D.develop)) _

theorem re_edgeVariation_le (u : Fin (n + 1) → ℂ) (e : D.boundary.H.edgeSet) :
    (D.edgeVariation u e).re ≤ D.boundary.edgeLength (D.normalizedVertex u) e.val -
      D.boundary.edgeLength D.develop e.val := by
  rw [le_sub_iff_add_le', ← D.norm_add_edgeVariation u e]
  simpa only [Complex.add_re, Complex.ofReal_re] using
    Complex.re_le_norm ((D.boundary.edgeLength D.develop e.val : ℂ) + D.edgeVariation u e)

def weightedVariation (u : Fin (n + 1) → ℂ) : (D.boundary.H.edgeSet → ℝ) →ₗ[ℝ] ℂ :=
  Fintype.linearCombination ℝ (D.edgeVariation u)

theorem weightedVariation_apply (u : Fin (n + 1) → ℂ) (f : D.boundary.H.edgeSet → ℝ) :
    D.weightedVariation u f = ∑ e, f e • D.edgeVariation u e := rfl

@[simp] theorem weightedVariation_zero (f : D.boundary.H.edgeSet → ℝ) :
    D.weightedVariation 0 f = 0 := by
  simp [weightedVariation_apply]

theorem analyticAt_weightedVariation (f : D.boundary.H.edgeSet → ℝ) :
    AnalyticAt ℂ (fun u => D.weightedVariation u f) 0 := by
  simp only [weightedVariation_apply, Complex.real_smul]
  exact Finset.univ.analyticAt_fun_sum fun e _ =>
    analyticAt_const.fun_mul (D.analyticAt_edgeVariation e)

theorem re_weightedVariation_le (u : Fin (n + 1) → ℂ) {f : D.boundary.H.edgeSet → ℝ}
    (hf : 0 ≤ f) :
    (D.weightedVariation u f).re ≤
      (∑ e, f e * D.boundary.edgeLength (D.normalizedVertex u) e.val) -
        ∑ e, f e * D.boundary.edgeLength D.develop e.val := by
  rw [weightedVariation_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Complex.smul_re, smul_eq_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (D.re_edgeVariation_le u e) (hf e)

variable {x y : D.boundary.Vertex}

theorem re_weightedVariation_pathVector_le (u : Fin (n + 1) → ℂ) (P : D.boundary.H.Path x y) :
    (D.weightedVariation u (D.boundary.pathVector P)).re ≤
      D.boundary.walkLength (D.normalizedVertex u) P.val -
        D.boundary.walkLength D.develop P.val := by
  have hp : 0 ≤ D.boundary.pathVector P := by
    intro e
    rcases D.boundary.pathVector_zero_or_one P e with h | h <;> simp [h]
  simpa only [D.boundary.sum_pathVector_mul_edgeLength] using D.re_weightedVariation_le u hp

def perimeterVariation (u : Fin (n + 1) → ℂ) : ℂ :=
  ∑ v, D.edgeVariation u ⟨D.boundary.boundarySide v, D.boundary.adj_boundary v⟩

@[simp] theorem perimeterVariation_zero : D.perimeterVariation 0 = 0 := by
  simp [perimeterVariation]

theorem analyticAt_perimeterVariation : AnalyticAt ℂ D.perimeterVariation 0 :=
  Finset.univ.analyticAt_fun_sum fun v _ =>
    D.analyticAt_edgeVariation ⟨D.boundary.boundarySide v, D.boundary.adj_boundary v⟩

theorem re_perimeterVariation_le (u : Fin (n + 1) → ℂ) :
    (D.perimeterVariation u).re ≤
      (∑ v, D.boundary.edgeLength (D.normalizedVertex u) (D.boundary.boundarySide v)) -
        D.perimeter := by
  rw [perimeterVariation, Complex.re_sum, perimeter, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun v _ =>
    D.re_edgeVariation_le u ⟨D.boundary.boundarySide v, D.boundary.adj_boundary v⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Filter Topology

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem exists_exit_ne_pins (i : Fin (n + 1)) :
    ∃ k : (D.cell i).Vertex, (k = (D.cell i).exit ∨ k = (D.cell i).upperEnd) ∧
      k ≠ (D.cell i).entry ∧ k ≠ D.secondPin i := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨_, .inl rfl, (D.cell 0).entry_ne_exit.symm, ?_⟩
    rw [D.secondPin_zero]
    exact ne_of_apply_ne (D.cell 0).vertex ((D.cell 0).side_endpoints_ne _)
  | succ r =>
    have hs : D.secondPin r.succ = (D.cell r.succ).lowerStart := by
      simp only [D.secondPin_succ, AuxiliaryCell.lowerStart, ← Fin.succ_castSucc,
        D.d_internal, Option.elim_some]
    rw [hs]
    rcases (D.cell r.succ).advance with hl | hu
    · exact ⟨_, .inl rfl, (D.cell r.succ).entry_ne_exit.symm,
        ((BoundaryRun.steps_pos_iff _ _).mp hl).symm⟩
    · refine ⟨_, .inr rfl, (BoundaryRun.steps_pos_iff _ _).mp hu, ?_⟩
      apply ne_of_apply_ne (D.vertexMap r.succ)
      rw [D.vertexMap_upperEnd, D.vertexMap_lowerStart]
      exact D.boundary.upper_ne_joinLower _ r

variable [NeZero n] {u : Fin (n + 1) → ℂ}

def separatorDisplacementSq (u : Fin (n + 1) → ℂ) : ℝ :=
  ∑ r, (‖D.normalizedUpper u r - (D.separator r).U‖ ^ 2 +
    ‖D.normalizedLower u r - (D.separator r).L‖ ^ 2)

theorem separatorDisplacementSq_nonneg (u : Fin (n + 1) → ℂ) :
    0 ≤ D.separatorDisplacementSq u :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem separatorDisplacementSq_eq_zero_iff_fixed :
    D.separatorDisplacementSq u = 0 ↔ ∀ r, D.normalizedUpper u r = (D.separator r).U ∧
      D.normalizedLower u r = (D.separator r).L := by
  rw [separatorDisplacementSq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_true_left, add_eq_zero_iff_of_nonneg
    (sq_nonneg (_ : ℝ)) (sq_nonneg (_ : ℝ)), sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

@[simp] theorem separatorDisplacementSq_zero : D.separatorDisplacementSq 0 = 0 := by
  simp [D.separatorDisplacementSq_eq_zero_iff_fixed, normalizedUpper, normalizedLower]

theorem normalizedUpper_first_eq_iff (hu : ∀ i, u i ≠ -1) :
    D.normalizedUpper u 0 = (D.separator 0).U ↔ D.movedVertex u D.boundary.target = 1 := by
  have hU : (D.separator 0).U ≠ 0 := ne_of_apply_ne Complex.im (D.separator 0).upper.ne'
  rw [normalizedUpper, normalizedVertex, (D.movedVertex_fixed hu).2, div_eq_mul_inv,
    mul_eq_left₀ hU, inv_eq_one]

theorem movedVertex_cuts_of_displacement_eq_zero (hu : ∀ i, u i ≠ -1)
    (h : D.separatorDisplacementSq u = 0) (a : Fin (n + 2)) :
    D.movedVertex u (D.boundary.upperCut a) = D.develop (D.boundary.upperCut a) ∧
    D.movedVertex u (D.boundary.lowerCut a) = D.develop (D.boundary.lowerCut a) := by
  have hf := D.separatorDisplacementSq_eq_zero_iff_fixed.mp h
  have ht := (D.normalizedUpper_first_eq_iff hu).mp (hf 0).1
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
  · simp [(D.movedVertex_fixed hu).1]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
  · rw [D.develop_upperCut, D.develop_lowerCut, D.atCut_internal, D.atCut_internal]
    simpa only [normalizedUpper, normalizedLower, normalizedVertex, ht, div_one,
      BoundaryLists.joinUpper, BoundaryLists.joinLower] using hf r
  · simp [Fin.succ_last, ht]

theorem pinTargets_of_displacement_eq_zero (hu : ∀ i, u i ≠ -1)
    (h : D.separatorDisplacementSq u = 0) (i : Fin (n + 1)) :
    D.pinTargets u i =
      ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i)) := by
  rw [← D.pinTargets_zero]
  cases i using Fin.cases with
  | zero => rfl
  | succ r =>
    rw [D.pinTargets_succ_eq_join hu, D.pinTargets_succ_eq_join (u := 0) (by simp),
      D.movedVertex_zero]
    obtain ⟨hU, hL⟩ := D.movedVertex_cuts_of_displacement_eq_zero hu h r.castSucc.succ
    exact Prod.ext hU hL

theorem exists_fixed_third_of_displacement_eq_zero (hu : ∀ i, u i ≠ -1)
    (h : D.separatorDisplacementSq u = 0) (i : Fin (n + 1)) :
    ∃ k : (D.cell i).Vertex, k ≠ (D.cell i).entry ∧ k ≠ D.secondPin i ∧
      D.movedCellVertex u i k = (D.cell i).vertex k := by
  obtain ⟨k, hk, ha, hb⟩ := D.exists_exit_ne_pins i
  refine ⟨k, ha, hb, ?_⟩
  rw [← D.movedVertex_vertexMap hu, ← D.develop_vertexMap]
  obtain ⟨hU, hL⟩ := D.movedVertex_cuts_of_displacement_eq_zero hu h i.succ
  rcases hk with rfl | rfl
  · rwa [D.vertexMap_exit]
  · rwa [D.vertexMap_upperEnd]

theorem separatorDisplacementSq_eq_zero_iff (hu : ∀ i, u i ≠ -1)
    (hd : ∀ i, ∀ z ∈ Metric.sphere (D.cell i).center (D.cell i).radius,
      TwoPin.denom ((D.cell i).vertex (D.cell i).entry)
        ((D.cell i).vertex (D.secondPin i)) (u i) z ≠ 0) :
    D.separatorDisplacementSq u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun e => by rw [e, D.separatorDisplacementSq_zero]⟩
  funext i
  obtain ⟨k, ha, hb, hk⟩ := D.exists_fixed_third_of_displacement_eq_zero hu h i
  rw [D.movedCellVertex_of_targets (D.pinTargets_of_displacement_eq_zero hu h i)] at hk
  have hz := hd i _ (Metric.mem_sphere.mpr ((D.cell i).dist_vertex_center k))
  exact (TwoPin.move_eq_self_iff_of_ne hz ((D.cell i).vertex_injective.ne ha)
    ((D.cell i).vertex_injective.ne hb)).mp hk

theorem eventually_separatorDisplacementSq_eq_zero_iff :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), D.separatorDisplacementSq u = 0 ↔ u = 0 := by
  filter_upwards [D.eventually_pinDomain] with u hu
  exact D.separatorDisplacementSq_eq_zero_iff hu.1 hu.2.2

theorem eventually_separatorDisplacementSq_pos :
    ∀ᶠ u in 𝓝[≠] (0 : Fin (n + 1) → ℂ), 0 < D.separatorDisplacementSq u := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [D.eventually_separatorDisplacementSq_eq_zero_iff] with u h hu
  exact (D.separatorDisplacementSq_nonneg u).lt_of_ne (Ne.symm (h.not.mpr hu))

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open scoped ComplexConjugate

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n)

def pathObjective (δ : ℝ) (p : B.Vertex → ℂ) {x y : B.Vertex} (P : B.H.Path x y) : ℝ :=
  B.walkLength p P.val + δ * (∑ v, B.edgeLength p (B.boundarySide v)) +
    δ ^ 2 * ∑ r, (‖p (B.joinUpper r)‖ ^ 2 + ‖p (B.joinLower r)‖ ^ 2)

theorem pathObjective_eq_objective_iff (δ : ℝ) (p : B.Vertex → ℂ)
    (P : B.H.Path B.source B.target) :
    B.pathObjective δ p P = B.objective δ p ↔ B.walkLength p P.val = B.terminalDistance p := by
  rw [pathObjective, objective, add_left_inj, add_left_inj]

end BoundaryLists

namespace AuxiliaryDevelopment

variable [NeZero n] (D : AuxiliaryDevelopment n)

def separatorVariation (u : Fin (n + 1) → ℂ) : ℂ :=
  ∑ r, (conj (D.separator r).U * D.vertexDisplacement u (D.boundary.joinUpper r) +
    conj (D.separator r).L * D.vertexDisplacement u (D.boundary.joinLower r))

@[simp] theorem separatorVariation_zero : D.separatorVariation 0 = 0 := by
  simp [separatorVariation]

theorem analyticAt_separatorVariation : AnalyticAt ℂ D.separatorVariation 0 :=
  Finset.univ.analyticAt_fun_sum fun r _ =>
    (analyticAt_const.fun_mul (D.analyticAt_vertexDisplacement (D.boundary.joinUpper r))).fun_add
      (analyticAt_const.fun_mul (D.analyticAt_vertexDisplacement (D.boundary.joinLower r)))

private theorem norm_sq_increment (w z : ℂ) :
    ‖w‖ ^ 2 - ‖z‖ ^ 2 = 2 * (conj z * (w - z)).re + ‖w - z‖ ^ 2 := by
  rw [sub_eq_iff_eq_add, add_comm (2 * _), add_right_comm]
  simpa only [sub_add_cancel, Complex.normSq_eq_norm_sq, mul_comm (w - z) (conj z)] using
    Complex.normSq_add (w - z) z

theorem normalized_separatorSumSq_sub (u : Fin (n + 1) → ℂ) :
    (∑ r, (‖D.normalizedUpper u r‖ ^ 2 + ‖D.normalizedLower u r‖ ^ 2)) - D.separatorSumSq =
      2 * (D.separatorVariation u).re + D.separatorDisplacementSq u := by
  rw [separatorSumSq, separatorVariation, separatorDisplacementSq, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [add_sub_add_comm, norm_sq_increment, norm_sq_increment, add_add_add_comm,
    Complex.add_re, mul_add]
  simp only [vertexDisplacement, D.develop_joinUpper, D.develop_joinLower,
    normalizedUpper, normalizedLower]

def pathVariation (δ : ℝ) (u : Fin (n + 1) → ℂ) : (D.boundary.H.edgeSet → ℝ) →ᵃ[ℝ] ℂ :=
  (D.weightedVariation u).toAffineMap + AffineMap.const ℝ _ (δ • D.perimeterVariation u) +
    AffineMap.const ℝ _ ((2 * δ ^ 2) • D.separatorVariation u)

theorem pathVariation_apply (δ : ℝ) (u : Fin (n + 1) → ℂ) (f : D.boundary.H.edgeSet → ℝ) :
    D.pathVariation δ u f = D.weightedVariation u f + δ • D.perimeterVariation u +
      (2 * δ ^ 2) • D.separatorVariation u := rfl

@[simp] theorem pathVariation_zero (δ : ℝ) (f : D.boundary.H.edgeSet → ℝ) :
    D.pathVariation δ 0 f = 0 := by
  simp [pathVariation_apply]

theorem analyticAt_pathVariation (δ : ℝ) (f : D.boundary.H.edgeSet → ℝ) :
    AnalyticAt ℂ (fun u => D.pathVariation δ u f) 0 := by
  simp only [pathVariation_apply, Complex.real_smul]
  exact ((D.analyticAt_weightedVariation f).fun_add
    (analyticAt_const.fun_mul D.analyticAt_perimeterVariation)).fun_add
      (analyticAt_const.fun_mul D.analyticAt_separatorVariation)

variable {x y : D.boundary.Vertex}

omit [NeZero n] in
theorem pathObjective_develop (δ : ℝ) (P : D.boundary.H.Path x y) :
    D.boundary.pathObjective δ D.develop P =
      D.boundary.walkLength D.develop P.val + δ * D.perimeter + δ ^ 2 * D.separatorSumSq := by
  simp only [BoundaryLists.pathObjective, perimeter, separatorSumSq, D.develop_joinUpper,
    D.develop_joinLower]

theorem re_pathVariation_add_le {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin (n + 1) → ℂ)
    (P : D.boundary.H.Path x y) :
    (D.pathVariation δ u (D.boundary.pathVector P)).re + δ ^ 2 * D.separatorDisplacementSq u ≤
      D.boundary.pathObjective δ (D.normalizedVertex u) P -
        D.boundary.pathObjective δ D.develop P := by
  have hQ := D.normalized_separatorSumSq_sub u
  unfold normalizedUpper normalizedLower at hQ
  rw [D.pathObjective_develop, BoundaryLists.pathObjective, add_sub_add_comm,
    ← mul_sub, hQ, add_sub_add_comm, ← mul_sub, D.pathVariation_apply,
    Complex.add_re, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, add_assoc]
  refine add_le_add (add_le_add (D.re_weightedVariation_pathVector_le u P)
    (mul_le_mul_of_nonneg_left (D.re_perimeterVariation_le u) hδ)) ?_
  rw [mul_add, ← mul_assoc, mul_comm (δ ^ 2) 2]

theorem objective_lt_pathObjective_of_shortest {δ : ℝ} (hδ : 0 < δ)
    {u : Fin (n + 1) → ℂ} (hu : 0 < D.separatorDisplacementSq u)
    {P : D.boundary.H.Path D.boundary.source D.boundary.target}
    (hP : D.boundary.walkLength D.develop P.val = D.boundary.terminalDistance D.develop)
    (hG : 0 ≤ (D.pathVariation δ u (D.boundary.pathVector P)).re) :
    D.boundary.objective δ D.develop < D.boundary.pathObjective δ (D.normalizedVertex u) P := by
  rw [← (D.boundary.pathObjective_eq_objective_iff δ D.develop P).mpr hP, ← sub_pos]
  exact (add_pos_of_nonneg_of_pos hG (mul_pos (sq_pos_of_pos hδ) hu)).trans_le
    (D.re_pathVariation_add_le hδ.le u P)

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Set Topology

variable {m k : ℕ}

section Padding

variable (hmk : m ≤ k) (G : Fin m → (Fin k → ℂ) → ℂ)

def pad (u : Fin k → ℂ) (j : Fin k) : ℂ :=
  Function.extend (Fin.castLE hmk) G 0 j u

@[simp] theorem pad_castLE (u : Fin k → ℂ) (i : Fin m) :
    pad hmk G u (i.castLE hmk) = G i u := by
  rw [pad, (Fin.castLE_injective hmk).extend_apply]

theorem pad_of_le (u : Fin k → ℂ) {j : Fin k} (hj : m ≤ j.val) :
    pad hmk G u j = 0 := by
  have h : j ∉ range (Fin.castLE hmk) := by
    rw [Fin.range_castLE]
    exact not_lt.mpr hj
  rw [pad, Function.extend_apply' _ _ _ h]
  rfl

theorem pad_eq_const_iff (u : Fin k → ℂ) (z : ℂ) :
    pad hmk G u = (fun _ => z) ↔ (∀ i, G i u = z) ∧ (m < k → z = 0) := by
  constructor
  · intro h
    refine ⟨fun i => (pad_castLE hmk G u i).symm.trans (congrFun h _), fun hlt => ?_⟩
    exact (congrFun h ⟨m, hlt⟩).symm.trans (pad_of_le hmk G u le_rfl)
  · rintro ⟨hG, hz⟩
    funext j
    rcases lt_or_ge j.val m with hj | hj
    · exact (pad_castLE hmk G u ⟨j.val, hj⟩).trans (hG _)
    · exact (pad_of_le hmk G u hj).trans (hz (hj.trans_lt j.isLt)).symm

@[simp] theorem pad_eq_zero_iff (u : Fin k → ℂ) :
    pad hmk G u = 0 ↔ ∀ i, G i u = 0 := by
  simpa only [Pi.zero_def, implies_true, and_true] using pad_eq_const_iff hmk G u 0

theorem analyticAt_pad {u : Fin k → ℂ} (ha : ∀ i, AnalyticAt ℂ (G i) u) :
    AnalyticAt ℂ (pad hmk G) u := by
  apply AnalyticAt.pi (f := Function.extend (Fin.castLE hmk) G 0)
  intro j
  by_cases hj : j ∈ range (Fin.castLE hmk)
  · obtain ⟨i, rfl⟩ := hj
    rw [(Fin.castLE_injective hmk).extend_apply]
    exact ha i
  · rw [Function.extend_apply' _ _ _ hj]
    exact analyticAt_const

end Padding

variable {F : (Fin k → ℂ) → Fin k → ℂ} {U : Set (Fin k → ℂ)}
    {hmk : m ≤ k} {G : Fin m → (Fin k → ℂ) → ℂ}

def HasLocalImage (F : (Fin k → ℂ) → Fin k → ℂ) : Prop :=
  ∀ U ∈ 𝓝 0, F '' U ∈ 𝓝 0

theorem eventually_diagonal_mem (hU : U ∈ 𝓝 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ (fun _ : Fin k => (t : ℂ)) ∈ U := by
  have h : Tendsto (fun t : ℝ => fun _ : Fin k => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [Pi.zero_apply, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact eventually_mem_nhdsWithin.and (h hU)

theorem eq_of_image_mem_nhds (h : pad hmk G '' U ∈ 𝓝 0) : m = k := by
  obtain ⟨t, ht, u, _, hu⟩ := (eventually_diagonal_mem h).exists
  have hz := ((pad_eq_const_iff hmk G u t).mp hu).2
  exact hmk.antisymm (le_of_not_gt fun hlt => Complex.ofReal_ne_zero.mpr ht.ne' (hz hlt))

theorem eventually_diagonal_preimage (hk : 1 ≤ k) (h0 : F 0 = 0) (h : F '' U ∈ 𝓝 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∃ u ∈ U, u ≠ 0 ∧ F u = (fun _ => (t : ℂ)) := by
  filter_upwards [eventually_diagonal_mem h] with t ht
  obtain ⟨ht, u, hu, he⟩ := ht
  refine ⟨ht, u, hu, ?_, he⟩
  rintro rfl
  exact Complex.ofReal_ne_zero.mpr ht.ne' (congrFun (he.symm.trans h0) ⟨0, hk⟩)

theorem HasLocalImage.frequently_positive (h : HasLocalImage F) (hk : 1 ≤ k)
    (h0 : F 0 = 0) :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 < t ∧ F u = (fun _ => (t : ℂ)) := by
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨t, ht, u, hu, hne, he⟩ := (eventually_diagonal_preimage hk h0 (h U hU)).exists
  exact ⟨u, hu, ⟨t, ht, he⟩, hne⟩

theorem of_nonisolated (h : ∃ᶠ u in 𝓝[≠] 0, ∀ i, G i u = 0) :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, G i u = (t : ℂ) :=
  h.mono fun _ hu => ⟨0, le_rfl, by simpa only [Complex.ofReal_zero] using hu⟩

section Reduction

variable (hm : 1 ≤ m) (hmk : m ≤ k)
    (ha : ∀ i, AnalyticAt ℂ (G i) 0) (h0 : ∀ i, G i 0 = 0)
    (himage : AnalyticAt ℂ (pad hmk G) 0 → pad hmk G 0 = 0 →
      (∀ᶠ u in 𝓝[≠] 0, pad hmk G u ≠ 0) → HasLocalImage (pad hmk G))

include hm ha h0 himage

theorem of_isolated (hi : ∀ᶠ u in 𝓝[≠] 0, ¬ ∀ i, G i u = 0) :
    m = k ∧ ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 < t ∧ ∀ i, G i u = (t : ℂ) := by
  have hz := (pad_eq_zero_iff hmk G 0).mpr h0
  have h := himage (analyticAt_pad hmk G ha) hz
    (hi.mono fun u hu => mt (pad_eq_zero_iff hmk G u).mp hu)
  refine ⟨eq_of_image_mem_nhds (h _ univ_mem), ?_⟩
  apply (h.frequently_positive (hm.trans hmk) hz).mono
  rintro u ⟨t, ht, he⟩
  exact ⟨t, ht, ((pad_eq_const_iff hmk G u t).mp he).1⟩

theorem frequently_nonneg_of_local_image :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, G i u = (t : ℂ) := by
  by_cases h : ∃ᶠ u in 𝓝[≠] 0, ∀ i, G i u = 0
  · exact of_nonisolated h
  · apply (of_isolated hm hmk ha h0 himage (not_frequently.mp h)).2.mono
    rintro u ⟨t, ht, he⟩
    exact ⟨t, ht.le, he⟩

end Reduction

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Metric Set Topology

variable {k : ℕ} {r : ℝ} {u : Fin k → ℂ}

def realCoords (k : ℕ) : (Fin k → ℂ) ≃L[ℝ] (Fin (k + k) → ℝ) where
  toFun z := Fin.append (fun i => (z i).re) (fun i => (z i).im)
  invFun x i := ⟨x (Fin.castAdd k i), x (Fin.natAdd k i)⟩
  left_inv z := by
    funext i
    simp only [Fin.append_left, Fin.append_right, Complex.eta]
  right_inv x := Fin.append_castAdd_natAdd
  map_add' z w := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Pi.add_apply, Fin.append_left, Fin.append_right, Complex.add_re, Complex.add_im]
  map_smul' a z := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Pi.smul_apply, Fin.append_left, Fin.append_right, Complex.smul_re,
        Complex.smul_im, RingHom.id_apply]
  continuous_toFun := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      exact Complex.continuous_re.comp (continuous_apply i)
    · simp only [Fin.append_right]
      exact Complex.continuous_im.comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    have h : Continuous (fun x : Fin (k + k) → ℝ => (x (Fin.castAdd k i), x (Fin.natAdd k i))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact Complex.equivRealProdCLM.symm.continuous.comp h

@[simp] theorem realCoords_castAdd (u : Fin k → ℂ) (i : Fin k) :
    realCoords k u (Fin.castAdd k i) = (u i).re :=
  Fin.append_left (fun j => (u j).re) (fun j => (u j).im) i

@[simp] theorem realCoords_natAdd (u : Fin k → ℂ) (i : Fin k) :
    realCoords k u (Fin.natAdd k i) = (u i).im :=
  Fin.append_right (fun j => (u j).re) (fun j => (u j).im) i

def cube (k : ℕ) (r : ℝ) : Set (Fin k → ℂ) :=
  realCoords k ⁻¹' closedBall 0 r

theorem image_cube (k : ℕ) (hr : 0 ≤ r) :
    realCoords k '' cube k r = Icc (fun _ => -r) (fun _ => r) := by
  rw [cube, image_preimage_eq _ (realCoords k).surjective, closedBall_pi _ hr]
  simp only [Pi.zero_apply, Real.closedBall_zero_eq_Icc]
  exact pi_univ_Icc (fun _ => -r) (fun _ => r)

theorem mem_cube_iff (hr : 0 ≤ r) :
    u ∈ cube k r ↔ ∀ i, |(u i).re| ≤ r ∧ |(u i).im| ≤ r := by
  rw [cube, mem_preimage, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]
  constructor
  · intro h i
    simpa only [realCoords_castAdd, realCoords_natAdd] using
      And.intro (h (Fin.castAdd k i)) (h (Fin.natAdd k i))
  · intro h j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [realCoords_castAdd]
      exact (h i).1
    · rw [realCoords_natAdd]
      exact (h i).2

theorem norm_le_of_mem_cube (hr : 0 ≤ r) (hu : u ∈ cube k r) : ‖u‖ ≤ 2 * r := by
  rw [two_mul, pi_norm_le_iff_of_nonneg (add_nonneg hr hr)]
  intro i
  obtain ⟨hx, hy⟩ := (mem_cube_iff hr).mp hu i
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)

theorem isCompact_cube (k : ℕ) (r : ℝ) : IsCompact (cube k r) :=
  (realCoords k).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

theorem cube_mem_nhds (k : ℕ) (hr : 0 < r) : cube k r ∈ 𝓝 0 := by
  apply (realCoords k).continuous.continuousAt.preimage_mem_nhds
  rw [map_zero]
  exact closedBall_mem_nhds _ hr

theorem frontier_cube (k : ℕ) (hr : 0 < r) :
    frontier (cube k r) = realCoords k ⁻¹' sphere 0 r := by
  rw [← frontier_closedBall _ hr.ne']
  exact ((realCoords k).toHomeomorph.preimage_frontier _).symm

theorem mem_frontier_cube_iff (hr : 0 < r) :
    u ∈ frontier (cube k r) ↔ u ∈ cube k r ∧
      ∃ j, realCoords k u j = -r ∨ realCoords k u j = r := by
  rw [frontier_cube k hr, sphere_pi _ (.inl hr), inter_comm]
  simp only [cube, mem_preimage, mem_inter_iff, mem_iUnion, Pi.zero_apply,
    Real.sphere_eq_pair _ hr.le, zero_sub, zero_add, mem_insert_iff, mem_singleton_iff,
    Function.eval]

theorem frontier_cube_nonempty (hk : 1 ≤ k) (hr : 0 < r) :
    (frontier (cube k r)).Nonempty := by
  have : Nonempty (Fin (k + k)) := ⟨⟨0, hk.trans (Nat.le_add_right _ _)⟩⟩
  rw [frontier_cube k hr]
  exact (NormedSpace.sphere_nonempty.mpr hr.le).preimage (realCoords k).surjective

variable {F : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ}

structure IsolatingCube (F : (Fin k → ℂ) → Fin k → ℂ) (r : ℝ) : Prop where
  dim : 1 ≤ k
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ F (cube k r)
  zero_iff : ∀ u ∈ cube k r, F u = 0 ↔ u = 0

theorem exists_isolatingCube (hk : 1 ≤ k) (ha : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hi : ∀ᶠ u in 𝓝[≠] 0, F u ≠ 0) {U : Set (Fin k → ℂ)} (hU : U ∈ 𝓝 0) :
    ∃ r, IsolatingCube F r ∧ cube k r ⊆ U := by
  have he : ∀ᶠ u in 𝓝 0, u ∈ U ∧ AnalyticAt ℂ F u ∧ (F u = 0 ↔ u = 0) := by
    filter_upwards [hU, ha.eventually_analyticAt, eventually_nhdsWithin_iff.mp hi] with u hu hA h
    exact ⟨hu, hA, fun hz => by_contra fun hn => h hn hz, fun e => (congrArg F e).trans h0⟩
  obtain ⟨s, hs, h⟩ := nhds_basis_closedBall.eventually_iff.mp he
  have hsub : cube k (s / 2) ⊆ closedBall 0 s := by
    intro u hu
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_of_mem_cube (half_pos hs).le hu).trans_eq (mul_div_cancel₀ _ two_ne_zero)
  exact ⟨s / 2, ⟨hk, half_pos hs, fun _ hu => (h (hsub hu)).2.1,
    fun _ hu => (h (hsub hu)).2.2⟩, fun _ hu => (h (hsub hu)).1⟩

def boundaryMin (F : (Fin k → ℂ) → Fin k → ℂ) (r : ℝ) : ℝ :=
  sInf ((fun u => ‖F u‖) '' frontier (cube k r))

namespace IsolatingCube

variable (C : IsolatingCube F r)

include C

theorem zero_mem : (0 : Fin k → ℂ) ∈ cube k r :=
  mem_of_mem_nhds (cube_mem_nhds k C.pos)

theorem map_zero : F 0 = 0 := (C.zero_iff _ C.zero_mem).mpr rfl

theorem isLeast_boundaryMin :
    IsLeast ((fun u => ‖F u‖) '' frontier (cube k r)) (boundaryMin F r) := by
  have hc := isCompact_cube k r
  have hf := hc.isClosed.frontier_subset
  have hb := hc.of_isClosed_subset isClosed_frontier hf
  exact (hb.image_of_continuousOn (C.analytic.continuousOn.mono hf).norm).isLeast_sInf
    ((frontier_cube_nonempty C.dim C.pos).image _)

theorem boundaryMin_le (hu : u ∈ frontier (cube k r)) : boundaryMin F r ≤ ‖F u‖ :=
  C.isLeast_boundaryMin.2 (mem_image_of_mem _ hu)

theorem boundaryMin_pos : 0 < boundaryMin F r := by
  obtain ⟨u, hu, he⟩ := C.isLeast_boundaryMin.1
  rw [← he, norm_pos_iff, Ne, C.zero_iff u ((isCompact_cube k r).isClosed.frontier_subset hu)]
  rintro rfl
  exact hu.2 (mem_interior_iff_mem_nhds.mpr (cube_mem_nhds k C.pos))

theorem exists_min_norm_sub_of_notMem (hy : y ∉ F '' cube k r) :
    ∃ u ∈ cube k r, 0 < ‖F u - y‖ ∧ IsMinOn (fun v => ‖F v - y‖) (cube k r) u := by
  obtain ⟨u, hu, hm⟩ := (isCompact_cube k r).exists_isMinOn ⟨0, C.zero_mem⟩
    (C.analytic.continuousOn.sub (continuousOn_const (c := y))).norm
  exact ⟨u, hu, norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hy ⟨u, hu, e⟩), hm⟩

theorem exists_radius_of_notMem (hy : y ∉ F '' cube k r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < boundaryMin F r / 2 ∧ ∀ u ∈ cube k r, ε < ‖F u - y‖ := by
  obtain ⟨u, _, hp, hm⟩ := C.exists_min_norm_sub_of_notMem hy
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (half_pos C.boundaryMin_pos) hp)
  obtain ⟨hb, hu⟩ := lt_min_iff.mp hlt
  exact ⟨ε, hε, hb, fun _ hv => hu.trans_le (hm hv)⟩

end IsolatingCube

theorem hasLocalImage_of_cube_cover (hk : 1 ≤ k) (ha : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hi : ∀ᶠ u in 𝓝[≠] 0, F u ≠ 0)
    (hcover : ∀ r, IsolatingCube F r → ball 0 (boundaryMin F r / 4) ⊆ F '' cube k r) :
    HasLocalImage F := by
  intro U hU
  obtain ⟨r, C, hsub⟩ := exists_isolatingCube hk ha h0 hi hU
  exact Metric.mem_nhds_iff.mpr ⟨_, div_pos C.boundaryMin_pos (by norm_num),
    (hcover r C).trans (image_mono hsub)⟩

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Metric Set
open scoped ContDiff

section Shifts

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem finite_singular_shifts (A : Module.End ℂ E) :
    {η : ℝ | ¬ IsUnit (A + (η : ℂ) • LinearMap.id)}.Finite := by
  have he : {η : ℝ | ¬ IsUnit (A + (η : ℂ) • LinearMap.id)} =
      Complex.ofReal ⁻¹' spectrum ℂ (-A) := by
    ext η
    rw [mem_ofPred_eq, mem_preimage, spectrum.mem_iff, sub_neg_eq_add,
      Module.algebraMap_end_eq_smul_id, add_comm]
  rw [he]
  exact (Module.End.finite_spectrum (-A)).preimage Complex.ofReal_injective.injOn

theorem exists_small_shift (A : Module.End ℂ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioo 0 ε, IsUnit (A + (η : ℂ) • LinearMap.id) := by
  obtain ⟨η, hη, hn⟩ := ((Ioo_infinite hε).sdiff (finite_singular_shifts A)).nonempty
  exact ⟨η, hη, not_not.mp hn⟩

end Shifts

variable {k : ℕ} {G : (Fin k → ℂ) → Fin k → ℂ} {u y : Fin k → ℂ} {r η t : ℝ}

def perturbation (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ)
    (η t : ℝ) (u : Fin k → ℂ) : Fin k → ℂ :=
  G u - (1 - t) • y + (t * η) • u

@[simp] theorem perturbation_zero (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ)
    (η : ℝ) (u : Fin k → ℂ) : perturbation G y η 0 u = G u - y := by
  simp [perturbation]

@[simp] theorem perturbation_one (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ)
    (η : ℝ) (u : Fin k → ℂ) : perturbation G y η 1 u = G u + η • u := by
  simp [perturbation]

theorem hasFDerivAt_perturbation (hG : DifferentiableAt ℂ G u)
    (y : Fin k → ℂ) (η t : ℝ) :
    HasFDerivAt (perturbation G y η t)
      (fderiv ℂ G u + (t * η) • ContinuousLinearMap.id ℂ (Fin k → ℂ)) u :=
  (hG.hasFDerivAt.sub_const ((1 - t) • y)).add ((hasFDerivAt_id u).const_smul (t * η))

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem exists_shift :
    ∃ η : ℝ, 0 < η ∧ η * (2 * r) < boundaryMin G r / 4 ∧
      IsUnit ((fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id) := by
  have hr := mul_pos two_pos C.pos
  obtain ⟨η, hη, hi⟩ := exists_small_shift (fderiv ℂ G 0).toLinearMap
    (div_pos (div_pos C.boundaryMin_pos (by norm_num : (0 : ℝ) < 4)) hr)
  exact ⟨η, hη.1, (lt_div_iff₀ hr).mp hη.2, hi⟩

theorem analyticOnNhd_perturbation (y : Fin k → ℂ) (η t : ℝ) :
    AnalyticOnNhd ℂ (perturbation G y η t) (cube k r) :=
  (C.analytic.sub (analyticOnNhd_const (v := (1 - t) • y))).add
    (analyticOnNhd_id.const_smul (c := t * η))

theorem contDiffAt_perturbation (hu : u ∈ cube k r) (y : Fin k → ℂ) (η t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (perturbation G y η)) (t, u) := by
  have hg : ContDiffAt ℝ ∞ G u := (C.analytic u hu).contDiffAt.restrict_scalars ℝ
  exact (hg.snd'.sub ((contDiffAt_const.sub contDiffAt_fst).smul_const y)).add
    ((contDiffAt_fst.mul contDiffAt_const).smul contDiffAt_snd)

theorem perturbation_one_zero (y : Fin k → ℂ) (η : ℝ) :
    perturbation G y η 1 0 = 0 := by
  rw [perturbation_one, C.map_zero, smul_zero, add_zero]

theorem fderiv_perturbation_one_zero (y : Fin k → ℂ) (η : ℝ) :
    (fderiv ℂ (perturbation G y η 1) 0).toLinearMap =
      (fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id := by
  rw [(hasFDerivAt_perturbation (C.analytic 0 C.zero_mem).differentiableAt y η 1).fderiv,
    one_mul]
  rw [show (η : ℂ) = algebraMap ℝ ℂ η from rfl, IsScalarTower.algebraMap_smul]
  rfl

theorem det_fderiv_perturbation_ne_zero
    (hi : IsUnit ((fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id)) (y : Fin k → ℂ) :
    (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 := by
  rw [ContinuousLinearMap.det, C.fderiv_perturbation_one_zero y η]
  exact (LinearMap.isUnit_det _ hi).ne_zero

theorem isInvertible_fderiv_perturbation
    (hi : IsUnit ((fderiv ℂ G 0).toLinearMap + (η : ℂ) • LinearMap.id)) (y : Fin k → ℂ) :
    (fderiv ℂ (perturbation G y η 1) 0).IsInvertible := by
  have hd := C.det_fderiv_perturbation_ne_zero hi y
  exact ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hd⟩

theorem norm_sub_perturbation_lt (hη : 0 < η) (hs : η * (2 * r) < boundaryMin G r / 4)
    (hy : ‖y‖ < boundaryMin G r / 4) (ht : t ∈ Icc 0 1) (hu : u ∈ cube k r) :
    ‖G u - perturbation G y η t u‖ < boundaryMin G r / 4 := by
  have hv : -(η • u) ∈ ball 0 (boundaryMin G r / 4) := by
    rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_of_mem_cube C.pos.le hu) hη.le).trans_lt hs
  rw [perturbation, sub_add_eq_sub_sub, sub_sub_cancel, mul_smul, sub_eq_add_neg, ← smul_neg]
  exact mem_ball_zero_iff.mp ((convex_ball _ _) (mem_ball_zero_iff.mpr hy) hv
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))

theorem boundary_lt_norm_perturbation (hη : 0 < η)
    (hs : η * (2 * r) < boundaryMin G r / 4) (hy : ‖y‖ < boundaryMin G r / 4)
    (ht : t ∈ Icc 0 1) (hu : u ∈ frontier (cube k r)) :
    boundaryMin G r / 2 < ‖perturbation G y η t u‖ := by
  have hd := (norm_sub_norm_le _ _).trans_lt
    (C.norm_sub_perturbation_lt hη hs hy ht ((isCompact_cube k r).isClosed.frontier_subset hu))
  linarith only [hd, C.boundaryMin_le hu, C.boundaryMin_pos]

theorem exists_perturbation :
    ∃ η : ℝ, 0 < η ∧ η * (2 * r) < boundaryMin G r / 4 ∧
      ∀ y : Fin k → ℂ, ‖y‖ < boundaryMin G r / 4 →
        (fderiv ℂ (perturbation G y η 1) 0).IsInvertible ∧
        (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier (cube k r),
          boundaryMin G r / 2 < ‖perturbation G y η t u‖ := by
  obtain ⟨η, hη, hs, hi⟩ := C.exists_shift
  exact ⟨η, hη, hs, fun y hy => ⟨C.isInvertible_fderiv_perturbation hi y,
    C.det_fderiv_perturbation_ne_zero hi y,
    fun _ ht _ hu => C.boundary_lt_norm_perturbation hη hs hy ht hu⟩⟩

end IsolatingCube

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function Metric Set Topology
open scoped ContDiff

variable {k : ℕ} {r ε η t : ℝ} {G : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ}

structure IsSmoothBump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  bounds : ∀ z, ψ z ∈ Icc 0 1
  one : ψ =ᶠ[𝓝 0] 1
  support : tsupport ψ ⊆ ball 0 ε

theorem exists_smooth_bump (k : ℕ) (hε : 0 < ε) :
    ∃ ψ : (Fin k → ℂ) → ℝ, IsSmoothBump ψ ε := by
  let ψ : ContDiffBump (0 : Fin k → ℂ) :=
    ⟨ε / 2 / 2, ε / 2, half_pos (half_pos hε), half_lt_self (half_pos hε)⟩
  refine ⟨ψ, ψ.contDiff, fun _ => ⟨ψ.nonneg, ψ.le_one⟩, ψ.eventuallyEq_one, ?_⟩
  rw [ψ.tsupport_eq]
  exact closedBall_subset_ball (half_lt_self hε)

section Cylinder

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure CylinderCutoff (K : Set E) (w : ℝ × E → ℝ) : Prop where
  bounds : ∀ p, w p ∈ Icc 0 1
  smooth : ∀ t, ∀ u ∈ K, ContDiffAt ℝ ∞ w (t, u)
  initial : ∀ u ∈ K, w =ᶠ[𝓝 (0, u)] 0
  lateral : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier K, w =ᶠ[𝓝 (t, u)] 0
  final : w =ᶠ[𝓝 (1, 0)] 1

theorem IsSmoothBump.cylinderCutoff {ψ : V → ℝ} (h : IsSmoothBump ψ ε)
    {K : Set E} (hK : IsClosed K) (h0 : 0 ∈ K) {F : ℝ × E → V}
    (hs : ∀ t, ∀ u ∈ K, ContDiffAt ℝ ∞ F (t, u))
    (hi : ∀ u ∈ K, ε ≤ ‖F (0, u)‖)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ frontier K, ε ≤ ‖F (t, u)‖)
    (hf : F (1, 0) = 0) : CylinderCutoff K (ψ ∘ F) := by
  have hzero (t : ℝ) (u : E) (hu : u ∈ K) (hle : ε ≤ ‖F (t, u)‖) :
      ψ ∘ F =ᶠ[𝓝 (t, u)] 0 := by
    have hn : F (t, u) ∉ tsupport ψ :=
      fun hm => hle.not_gt (mem_ball_zero_iff.mp (h.support hm))
    exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto (hs t u hu).continuousAt
  refine ⟨fun _ => h.bounds _, fun t u hu => h.smooth.comp_contDiffAt _ (hs t u hu),
    fun u hu => hzero 0 u hu (hi u hu),
    fun t ht u hu => hzero t u (hK.frontier_subset hu) (hl t ht u hu), ?_⟩
  have ht := (hs 1 0 h0).continuousAt.tendsto
  rw [hf] at ht
  exact h.one.comp_tendsto ht

namespace CylinderCutoff

variable {K : Set E} {w : ℝ × E → ℝ}

theorem pullback (h : CylinderCutoff K w) (e : V ≃L[ℝ] E) :
    CylinderCutoff (e ⁻¹' K) (w ∘ Prod.map id e) := by
  have he : ContDiff ℝ ∞ (Prod.map (id : ℝ → ℝ) e) :=
    contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  refine ⟨fun _ => h.bounds _, fun t x hx =>
    (h.smooth t (e x) hx).comp (f := Prod.map id e) (t, x) he.contDiffAt,
    fun x hx => (h.initial (e x) hx).comp_tendsto he.continuous.continuousAt, ?_, ?_⟩
  · intro t ht x hx
    have hf : e x ∈ frontier K := e.continuous.frontier_preimage_subset K hx
    exact (h.lateral t ht (e x) hf).comp_tendsto he.continuous.continuousAt
  · have ht : Tendsto (Prod.map (id : ℝ → ℝ) e) (𝓝 (1, 0)) (𝓝 (1, 0)) := by
      simpa only [Prod.map_apply, id_eq, map_zero] using he.continuous.tendsto (1, 0)
    exact h.final.comp_tendsto ht

end CylinderCutoff

end Cylinder

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem exists_cutoff (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ (fderiv ℂ (perturbation G y η 1) 0).IsInvertible ∧
      (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 ∧
      ∃ ε ∈ Ioo 0 (boundaryMin G r / 2), (∀ u ∈ cube k r, ε < ‖G u - y‖) ∧
        ∃ ψ : (Fin k → ℂ) → ℝ, IsSmoothBump ψ ε ∧
          CylinderCutoff (cube k r) (ψ ∘ uncurry (perturbation G y η)) := by
  obtain ⟨η, hη, _, h⟩ := C.exists_perturbation
  obtain ⟨hi, hd, hb⟩ := h y hy
  obtain ⟨ε, hε, hsmall, h₀⟩ := C.exists_radius_of_notMem hmiss
  obtain ⟨ψ, hψ⟩ := exists_smooth_bump k hε
  refine ⟨η, hη, hi, hd, ε, ⟨hε, hsmall⟩, h₀, ψ, hψ, ?_⟩
  refine hψ.cylinderCutoff (isCompact_cube k r).isClosed C.zero_mem
    (fun t _ hu => C.contDiffAt_perturbation hu y η t) ?_
    (fun t ht u hu => (hsmall.trans (hb t ht u hu)).le) (C.perturbation_one_zero y η)
  intro u hu
  rw [uncurry_apply_pair, perturbation_zero]
  exact (h₀ u hu).le

end IsolatingCube

def realBox (k : ℕ) (r : ℝ) : Set (Fin (k + k) → ℝ) :=
  Icc (fun _ => -r) (fun _ => r)

theorem realBox_eq_preimage (k : ℕ) (hr : 0 ≤ r) :
    realBox k r = (realCoords k).symm ⁻¹' cube k r :=
  (image_cube k hr).symm.trans ((realCoords k).toHomeomorph.image_eq_preimage_symm _)

variable {x : Fin (k + k) → ℝ} {ψ : (Fin k → ℂ) → ℝ}

theorem norm_realCoords_le (u : Fin k → ℂ) : ‖realCoords k u‖ ≤ ‖u‖ := by
  have hu : u ∈ cube k ‖u‖ := (mem_cube_iff (norm_nonneg u)).mpr fun i =>
    ⟨(Complex.abs_re_le_norm _).trans (norm_le_pi_norm u i),
      (Complex.abs_im_le_norm _).trans (norm_le_pi_norm u i)⟩
  exact mem_closedBall_zero_iff.mp hu

theorem IsSmoothBump.real (h : IsSmoothBump ψ ε) :
    IsSmoothBump (ψ ∘ (realCoords k).symm) ε := by
  refine ⟨h.smooth.comp (realCoords k).symm.contDiff, fun _ => h.bounds _, ?_, ?_⟩
  · have ht := (realCoords k).symm.continuous.tendsto 0
    rw [map_zero] at ht
    exact h.one.comp_tendsto ht
  · intro x hx
    have hm := tsupport_comp_subset_preimage ψ (realCoords k).symm.continuous hx
    have hle := norm_realCoords_le ((realCoords k).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hle
    exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp (h.support hm)))

theorem mem_frontier_realBox_iff (hr : 0 < r) :
    x ∈ frontier (realBox k r) ↔ x ∈ realBox k r ∧ ∃ j, x j = -r ∨ x j = r := by
  rw [realBox_eq_preimage k hr.le,
    ← (realCoords k).symm.isOpenMap.preimage_frontier_eq_frontier_preimage
      (realCoords k).symm.continuous]
  change (realCoords k).symm x ∈ frontier (cube k r) ↔ _
  rw [mem_frontier_cube_iff hr, ContinuousLinearEquiv.apply_symm_apply]
  rfl

def realPerturbation (G : (Fin k → ℂ) → Fin k → ℂ) (y : Fin k → ℂ) (η t : ℝ) :
    (Fin (k + k) → ℝ) → Fin (k + k) → ℝ :=
  realCoords k ∘ perturbation G y η t ∘ (realCoords k).symm

theorem IsolatingCube.contDiffAt_realPerturbation (C : IsolatingCube G r)
    (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (realPerturbation G y η)) (t, x) := by
  rw [realBox_eq_preimage k C.pos.le] at hx
  have he : ContDiff ℝ ∞ (Prod.map (id : ℝ → ℝ) (realCoords k).symm) :=
    contDiff_fst.prodMk ((realCoords k).symm.contDiff.comp contDiff_snd)
  exact (realCoords k).contDiff.comp_contDiffAt _
    ((C.contDiffAt_perturbation hx y η t).comp
      (f := Prod.map id (realCoords k).symm) (t, x) he.contDiffAt)

theorem CylinderCutoff.real (h : CylinderCutoff (cube k r) (ψ ∘ uncurry (perturbation G y η)))
    (hr : 0 ≤ r) :
    CylinderCutoff (realBox k r)
      ((ψ ∘ (realCoords k).symm) ∘ uncurry (realPerturbation G y η)) := by
  have he : (ψ ∘ (realCoords k).symm) ∘ uncurry (realPerturbation G y η) =
      (ψ ∘ uncurry (perturbation G y η)) ∘ Prod.map id (realCoords k).symm := by
    funext p
    exact congrArg ψ ((realCoords k).symm_apply_apply (perturbation G y η p.1
      ((realCoords k).symm p.2)))
  rw [he, realBox_eq_preimage k hr]
  exact h.pullback _

theorem CylinderCutoff.face {w : ℝ × (Fin (k + k) → ℝ) → ℝ}
    (h : CylinderCutoff (realBox k r) w) (hr : 0 < r) (ht : t ∈ Icc 0 1)
    (hx : x ∈ realBox k r) {j : Fin (k + k)} (hj : x j = -r ∨ x j = r) :
    w =ᶠ[𝓝 (t, x)] 0 :=
  h.lateral t ht x ((mem_frontier_realBox_iff hr).mpr ⟨hx, j, hj⟩)

theorem IsolatingCube.exists_real_cutoff (C : IsolatingCube G r)
    (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0 ∧
      ∃ ε ∈ Ioo 0 (boundaryMin G r / 2), ∃ φ : (Fin (k + k) → ℝ) → ℝ,
        IsSmoothBump φ ε ∧ CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)) := by
  obtain ⟨η, hη, _, hd, ε, hε, _, ψ, hψ, hw⟩ := C.exists_cutoff hy hmiss
  exact ⟨η, hη, hd, ε, hε, ψ ∘ (realCoords k).symm, hψ.real, hw.real C.pos.le⟩

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function Metric Set Topology
open scoped ContDiff

section RealCoordinates

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasFDerivAt_real_conj (e : E ≃L[ℝ] V) {f : E → E} {A : E →L[ℂ] E} {x : V}
    (h : HasFDerivAt f A (e.symm x)) :
    HasFDerivAt (e ∘ f ∘ e.symm) (e.conjContinuousAlgEquiv (A.restrictScalars ℝ)) x :=
  e.hasFDerivAt.comp x ((h.restrictScalars ℝ).comp x e.symm.hasFDerivAt)

theorem det_real_conj (e : E ≃L[ℝ] V) (A : E →L[ℂ] E) :
    (e.conjContinuousAlgEquiv (A.restrictScalars ℝ)).det = ‖A.det‖ ^ 2 := by
  refine (LinearMap.det_conj (A.toLinearMap.restrictScalars ℝ) e.toLinearEquiv).trans ?_
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

end RealCoordinates

section Integrand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {φ : E → ℝ} {F : ℝ → E → E} {t : ℝ} {x : E}

def jacobianIntegrand (F : ℝ → E → E) (φ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  φ (F t x) * (fderiv ℝ (F t) x).det

theorem contDiffAt_spatial_fderiv {p : ℝ × E} (h : ContDiffAt ℝ ∞ (uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (F q.1) q.2) p := by
  refine ContDiffAt.fderiv (n := ∞) (f := fun q : ℝ × E => F q.1) (g := Prod.snd)
    ?_ contDiffAt_snd (by simp)
  exact h.comp (p, p.2) (f := fun q : (ℝ × E) × E => (q.1.1, q.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem CylinderCutoff.continuousAt_jacobianIntegrand (h : CylinderCutoff K (φ ∘ uncurry F))
    (hx : x ∈ K) (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) :
    ContinuousAt (uncurry (jacobianIntegrand F φ)) (t, x) :=
  (h.smooth t x hx).continuousAt.mul
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (contDiffAt_spatial_fderiv hF).continuousAt)

theorem CylinderCutoff.jacobianIntegrand_initial (h : CylinderCutoff K (φ ∘ uncurry F)) :
    EqOn (jacobianIntegrand F φ 0) 0 K := by
  intro x hx
  have he : φ (F 0 x) = 0 := (h.initial x hx).eq_of_nhds
  rw [jacobianIntegrand, he, zero_mul, Pi.zero_apply]

theorem CylinderCutoff.jacobianIntegrand_final (h : CylinderCutoff K (φ ∘ uncurry F)) :
    uncurry (jacobianIntegrand F φ) =ᶠ[𝓝 (1, 0)]
      fun p : ℝ × E => (fderiv ℝ (F p.1) p.2).det := by
  filter_upwards [h.final] with p hp
  change φ (F p.1 p.2) = 1 at hp
  rw [uncurry_apply_pair, jacobianIntegrand, hp, one_mul]

end Integrand

variable {k : ℕ} {r η : ℝ} {G : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ}
    {x : Fin (k + k) → ℝ} {φ : (Fin (k + k) → ℝ) → ℝ}

theorem realBox_mem_nhds (k : ℕ) (hr : 0 < r) : realBox k r ∈ 𝓝 0 := by
  rw [realBox_eq_preimage k hr.le]
  apply (realCoords k).symm.continuous.continuousAt.preimage_mem_nhds
  rw [map_zero]
  exact cube_mem_nhds k hr

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem hasFDerivAt_realPerturbation (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    HasFDerivAt (realPerturbation G y η t)
      ((realCoords k).conjContinuousAlgEquiv
        ((fderiv ℂ (perturbation G y η t) ((realCoords k).symm x)).restrictScalars ℝ)) x := by
  rw [realBox_eq_preimage k C.pos.le] at hx
  exact hasFDerivAt_real_conj (realCoords k)
    (C.analyticOnNhd_perturbation y η t _ hx).differentiableAt.hasFDerivAt

theorem det_fderiv_realPerturbation (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    (fderiv ℝ (realPerturbation G y η t) x).det =
      ‖(fderiv ℂ (perturbation G y η t) ((realCoords k).symm x)).det‖ ^ 2 := by
  rw [(C.hasFDerivAt_realPerturbation hx y η t).fderiv, det_real_conj]

theorem det_fderiv_realPerturbation_nonneg (hx : x ∈ realBox k r) (y : Fin k → ℂ) (η t : ℝ) :
    0 ≤ (fderiv ℝ (realPerturbation G y η t) x).det := by
  rw [C.det_fderiv_realPerturbation hx]
  exact sq_nonneg _

variable (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)))

include hw

theorem continuousOn_jacobianIntegrand (t : ℝ) :
    ContinuousOn (jacobianIntegrand (realPerturbation G y η) φ t) (realBox k r) := by
  intro x hx
  have hc := hw.continuousAt_jacobianIntegrand hx (C.contDiffAt_realPerturbation hx y η t)
  exact (hc.comp (f := fun u => (t, u)) (Continuous.prodMk_right t).continuousAt).continuousWithinAt

theorem jacobianIntegrand_nonneg (t : ℝ) (hx : x ∈ realBox k r) :
    0 ≤ jacobianIntegrand (realPerturbation G y η) φ t x :=
  mul_nonneg (hw.bounds (t, x)).1 (C.det_fderiv_realPerturbation_nonneg hx y η t)

theorem jacobianIntegrand_one_zero :
    jacobianIntegrand (realPerturbation G y η) φ 1 0 =
      ‖(fderiv ℂ (perturbation G y η 1) 0).det‖ ^ 2 := by
  have h0 := mem_of_mem_nhds (realBox_mem_nhds k C.pos)
  refine hw.jacobianIntegrand_final.eq_of_nhds.trans ?_
  rw [C.det_fderiv_realPerturbation h0, _root_.map_zero]

theorem eventually_jacobianIntegrand_pos (hd : (fderiv ℂ (perturbation G y η 1) 0).det ≠ 0) :
    ∀ᶠ p : ℝ × (Fin (k + k) → ℝ) in 𝓝 (1, 0),
      0 < jacobianIntegrand (realPerturbation G y η) φ p.1 p.2 := by
  have h0 := mem_of_mem_nhds (realBox_mem_nhds k C.pos)
  have hc := hw.continuousAt_jacobianIntegrand h0 (C.contDiffAt_realPerturbation h0 y η 1)
  apply hc.tendsto.eventually_const_lt
  rw [uncurry_apply_pair, C.jacobianIntegrand_one_zero hw, sq_pos_iff, norm_ne_zero_iff]
  exact hd

omit hw in
theorem exists_jacobianIntegrand (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ ∃ ε ∈ Ioo 0 (boundaryMin G r / 2),
      ∃ φ : (Fin (k + k) → ℝ) → ℝ, IsSmoothBump φ ε ∧
        CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)) ∧
        EqOn (jacobianIntegrand (realPerturbation G y η) φ 0) 0 (realBox k r) ∧
        (∀ x ∈ realBox k r, 0 ≤ jacobianIntegrand (realPerturbation G y η) φ 1 x) ∧
        ∀ᶠ x in 𝓝 0, x ∈ realBox k r ∧ 0 < jacobianIntegrand (realPerturbation G y η) φ 1 x := by
  obtain ⟨η, hη, hd, ε, hε, φ, hφ, hw⟩ := C.exists_real_cutoff hy hmiss
  refine ⟨η, hη, ε, hε, φ, hφ, hw, hw.jacobianIntegrand_initial,
    fun _ hx => C.jacobianIntegrand_nonneg hw 1 hx, ?_⟩
  exact (eventually_mem_set.mpr (realBox_mem_nhds k C.pos)).and
    (((Continuous.prodMk_right (1 : ℝ)).tendsto 0).eventually
      (C.eventually_jacobianIntegrand_pos hw hd))

end IsolatingCube

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ι → ℝ} {φ : (ι → ℝ) → ℝ} {t : ℝ} {x : ι → ℝ}

section Partials

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (ι → ℝ) → E} {g : E → V}
    {H : ℝ → (ι → ℝ) → E}

def spatialPartial (f : (ι → ℝ) → E) (x : ι → ℝ) (j : ι) : E :=
  fderiv ℝ f x (Pi.single j 1)

theorem hasDerivAt_spatialPartial (hf : DifferentiableAt ℝ f x) (j : ι) :
    HasDerivAt (fun u => f (update x j u)) (spatialPartial f x j) (x j) :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq (x j) (hasDerivAt_update x j (x j))
    (update_eq_self j x).symm

theorem spatialPartial_comp (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (j : ι) :
    spatialPartial (g ∘ f) x j = fderiv ℝ g (f x) (spatialPartial f x j) := by
  rw [spatialPartial, fderiv_comp x hg hf]
  rfl

theorem spatialPartial_eq_fderiv_uncurry (h : DifferentiableAt ℝ (uncurry H) (t, x)) (j : ι) :
    spatialPartial (H t) x j = fderiv ℝ (uncurry H) (t, x) (0, Pi.single j 1) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    (Pi.single j 1)

theorem deriv_time_eq_fderiv_uncurry {H : ℝ → E → V} {x : E}
    (h : DifferentiableAt ℝ (uncurry H) (t, x)) :
    deriv (fun s => H s x) t = fderiv ℝ (uncurry H) (t, x) (1, 0) := by
  have ht := h.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  exact ht.hasDerivAt.deriv

theorem contDiffAt_deriv_time {H : ℝ → E → V} {p : ℝ × E} (h : ContDiffAt ℝ ∞ (uncurry H) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => deriv (fun s => H s q.2) q.1) p := by
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (fun s => H s q.2) q.1) p := by
    refine ContDiffAt.fderiv (n := ∞) (f := fun q : ℝ × E => fun s => H s q.2)
      (g := Prod.fst) ?_ contDiffAt_fst (by simp)
    exact h.comp (p, p.1) (f := fun q : (ℝ × E) × ℝ => (q.2, q.1.2))
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

end Partials

theorem contDiffAt_spatialPartial {p : ℝ × (ι → ℝ)}
    (h : ContDiffAt ℝ ∞ (uncurry F) p) (j : ι) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => spatialPartial (F q.1) q.2 j) p :=
  (contDiffAt_spatial_fderiv h).clm_apply contDiffAt_const

section Columns

variable (F t x)

def spatialJacobian : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (F t) x).toLinearMap

theorem spatialJacobian_apply (i j : ι) :
    spatialJacobian F t x i j = spatialPartial (F t) x j i :=
  LinearMap.toMatrix'_apply _ i j

theorem det_spatialJacobian :
    (spatialJacobian F t x).det = (fderiv ℝ (F t) x).det :=
  LinearMap.det_toMatrix' _

def replacedDet (j : ι) : ℝ :=
  ((spatialJacobian F t x).updateCol j (deriv (fun s => F s x) t)).det

theorem det_spatialJacobian_eq_columns :
    (spatialJacobian F t x).det = Matrix.detRowAlternating (spatialPartial (F t) x) :=
  (Matrix.det_transpose (spatialJacobian F t x)).symm

theorem replacedDet_eq_columns (j : ι) :
    replacedDet F t x j = Matrix.detRowAlternating
      (update (spatialPartial (F t) x) j (deriv (fun s => F s x) t)) := by
  rw [replacedDet, ← Matrix.det_transpose, ← Matrix.updateRow_transpose]
  rfl

theorem sum_replacedDet_smul :
    ∑ j, replacedDet F t x j • spatialPartial (F t) x j =
      (fderiv ℝ (F t) x).det • deriv (fun s => F s x) t := by
  rw [← det_spatialJacobian, ← Matrix.mulVec_cramer]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
    Matrix.cramer_apply, spatialJacobian_apply, replacedDet, mul_comm]

end Columns

theorem sum_replacedDet_mul_spatialPartial (hF : DifferentiableAt ℝ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) :
    ∑ j, replacedDet F t x j * spatialPartial (φ ∘ F t) x j =
      (fderiv ℝ (F t) x).det * deriv (fun s => φ (F s x)) t := by
  have hx : DifferentiableAt ℝ (F t) x :=
    (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt
  have ht : DifferentiableAt ℝ (fun s => F s x) t :=
    (hF.hasFDerivAt.comp (g:=uncurry F) t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).differentiableAt
  have hd : deriv (fun s => φ (F s x)) t =
      fderiv ℝ φ (F t x) (deriv (fun s => F s x) t) :=
    (hφ.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  simp_rw [spatialPartial_comp hφ hx, hd]
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fderiv ℝ φ (F t x)) (sum_replacedDet_smul F t x)

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Columns

private def columnDet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrixOf.matrix_det

theorem contDiffAt_det_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : E → ι → ι → ℝ} {p : E} {n : ℕ∞ω}
    (hC : ∀ i, ContDiffAt ℝ n (fun q => C q i) p) :
    ContDiffAt ℝ n (fun q => Matrix.detRowAlternating (C q)) p :=
  (columnDet ι).contDiffAt.comp p (contDiffAt_pi.mpr hC : ContDiffAt ℝ n C p)

variable {C : ℝ → ι → ι → ℝ} {V : ι → ι → ℝ} {t : ℝ}

theorem hasDerivAt_det_columns (hC : ∀ i, HasDerivAt (fun s => C s i) (V i) t) :
    HasDerivAt (fun s => Matrix.detRowAlternating (C s))
      (∑ i, Matrix.detRowAlternating (update (C t) i (V i))) t := by
  have h : HasDerivAt C V t := hasDerivAt_pi.mpr hC
  exact (((columnDet ι).hasFDerivAt (C t)).comp_hasDerivAt t h).congr_deriv
    ((columnDet ι).linearDeriv_apply (C t) V)

theorem hasDerivAt_det_columns_update {b : ℝ → ι → ℝ} {b' : ι → ℝ} (j : ι)
    (hC : ∀ i, i ≠ j → HasDerivAt (fun s => C s i) (V i) t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => Matrix.detRowAlternating (update (C s) j (b s)))
      (Matrix.detRowAlternating (update (C t) j b') +
        ∑ i ∈ Finset.univ.erase j,
          Matrix.detRowAlternating (update (update (C t) j (b t)) i (V i))) t := by
  have hu : ∀ i, HasDerivAt (fun s => update (C s) j (b s) i) (update V j b' i) t := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [update_self] using hb
    · simpa only [update_of_ne hi] using hC i hi
  refine (hasDerivAt_det_columns (C := fun s => update (C s) j (b s))
    (V := update V j b') hu).congr_deriv ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self, update_idem]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [update_of_ne (Finset.mem_erase.mp hi).1]

end Columns

variable {F : ℝ → (ι → ℝ) → ι → ℝ} {t : ℝ} {x : ι → ℝ} {p : ℝ × (ι → ℝ)}

theorem contDiffAt_det_spatialJacobian (hF : ContDiffAt ℝ ∞ (uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => (spatialJacobian F q.1 q.2).det) p := by
  simp_rw [det_spatialJacobian_eq_columns]
  apply contDiffAt_det_columns
  exact contDiffAt_spatialPartial hF

theorem contDiffAt_det_spatial_fderiv (hF : ContDiffAt ℝ ∞ (uncurry F) p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => (fderiv ℝ (F q.1) q.2).det) p := by
  simpa only [det_spatialJacobian] using contDiffAt_det_spatialJacobian hF

theorem contDiffAt_replacedDet (hF : ContDiffAt ℝ ∞ (uncurry F) p) (j : ι) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ι → ℝ) => replacedDet F q.1 q.2 j) p := by
  simp_rw [replacedDet_eq_columns]
  apply contDiffAt_det_columns
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [update_self] using contDiffAt_deriv_time hF
  · simpa only [update_of_ne hi] using contDiffAt_spatialPartial hF i

theorem hasDerivAt_det_spatial_fderiv (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) :
    HasDerivAt (fun s => (fderiv ℝ (F s) x).det)
      (∑ j, Matrix.detRowAlternating (update (spatialPartial (F t) x) j
        (deriv (fun s => spatialPartial (F s) x j) t))) t := by
  simp_rw [← det_spatialJacobian, det_spatialJacobian_eq_columns]
  apply hasDerivAt_det_columns
  intro j
  have hd : DifferentiableAt ℝ (fun s => spatialPartial (F s) x j) t :=
    ((contDiffAt_spatialPartial hF j).differentiableAt (by simp)).comp (g:=fun q : ℝ × (ι → ℝ) => spatialPartial (F q.1) q.2 j) t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  exact hd.hasDerivAt

variable (F t x) in
def mixedColumnTerm (j i : ι) : ℝ :=
  Matrix.detRowAlternating
    (update (update (spatialPartial (F t) x) j (deriv (fun s => F s x) t)) i
      (spatialPartial (fun y => spatialPartial (F t) y i) x j))

theorem hasDerivAt_replacedDet_update (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) (j : ι) :
    HasDerivAt (fun u => replacedDet F t (update x j u) j)
      (Matrix.detRowAlternating (update (spatialPartial (F t) x) j
          (spatialPartial (fun y => deriv (fun s => F s y) t) x j)) +
        ∑ i ∈ Finset.univ.erase j, mixedColumnTerm F t x j i) (x j) := by
  have hC (i : ι) : DifferentiableAt ℝ (fun y => spatialPartial (F t) y i) x :=
    ((contDiffAt_spatialPartial hF i).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have hb : DifferentiableAt ℝ (fun y => deriv (fun s => F s y) t) x :=
    ((contDiffAt_deriv_time hF).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  have h := hasDerivAt_det_columns_update
    (C := fun u => spatialPartial (F t) (update x j u))
    (V := fun i => spatialPartial (fun y => spatialPartial (F t) y i) x j)
    j (fun i _ => hasDerivAt_spatialPartial (hC i) j) (hasDerivAt_spatialPartial hb j)
  simpa only [replacedDet_eq_columns, mixedColumnTerm, update_eq_self] using h

theorem spatialPartial_replacedDet (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) (j : ι) :
    spatialPartial (fun y => replacedDet F t y j) x j =
      Matrix.detRowAlternating (update (spatialPartial (F t) x) j
        (spatialPartial (fun y => deriv (fun s => F s y) t) x j)) +
      ∑ i ∈ Finset.univ.erase j, mixedColumnTerm F t x j i := by
  have hd : DifferentiableAt ℝ (fun y => replacedDet F t y j) x :=
    ((contDiffAt_replacedDet hF j).differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right t x).differentiableAt
  exact (hasDerivAt_spatialPartial hd j).unique (hasDerivAt_replacedDet_update hF j)

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} {x : ι → ℝ}

section MixedPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → (ι → ℝ) → E}

omit [DecidableEq ι] in
private theorem hasFDerivAt_jointColumn (hH : ContDiffAt ℝ 2 (uncurry H) (t, x))
    (v : ℝ × (ι → ℝ)) {c : ℝ × (ι → ℝ) → E}
    (hc : ∀ s y, DifferentiableAt ℝ (uncurry H) (s, y) →
      c (s, y) = fderiv ℝ (uncurry H) (s, y) v) :
    HasFDerivAt c ((fderiv ℝ (fderiv ℝ (uncurry H)) (t, x)).flip v) (t, x) := by
  have hd := (hH.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have he := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp (t, x) hd.hasFDerivAt
  apply he.congr_of_eventuallyEq
  exact (hH.eventually (by simp)).mono fun q hq => hc q.1 q.2 (hq.differentiableAt two_ne_zero)

omit [DecidableEq ι] in
theorem hasFDerivAt_timeColumn (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) :
    HasFDerivAt (fun q : ℝ × (ι → ℝ) => deriv (fun s => H s q.2) q.1)
      ((fderiv ℝ (fderiv ℝ (uncurry H)) (t, x)).flip (1, 0)) (t, x) :=
  hasFDerivAt_jointColumn hH (1, 0) fun _ _ h => deriv_time_eq_fderiv_uncurry h

theorem hasFDerivAt_spatialColumn (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) (i : ι) :
    HasFDerivAt (fun q : ℝ × (ι → ℝ) => spatialPartial (H q.1) q.2 i)
      ((fderiv ℝ (fderiv ℝ (uncurry H)) (t, x)).flip (0, Pi.single i 1)) (t, x) :=
  hasFDerivAt_jointColumn hH (0, Pi.single i 1) fun _ _ h =>
    spatialPartial_eq_fderiv_uncurry h i

theorem spatialPartial_deriv_time (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) (j : ι) :
    spatialPartial (fun y => deriv (fun s => H s y) t) x j =
      deriv (fun s => spatialPartial (H s) x j) t := by
  have ht := (hasFDerivAt_timeColumn hH).comp x (hasFDerivAt_prodMk_right t x)
  have hj := (hasFDerivAt_spatialColumn hH j).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  calc
    _ = fderiv ℝ (fderiv ℝ (uncurry H)) (t, x) (0, Pi.single j 1) (1, 0) :=
      DFunLike.congr_fun ht.fderiv (Pi.single j 1)
    _ = fderiv ℝ (fderiv ℝ (uncurry H)) (t, x) (1, 0) (0, Pi.single j 1) :=
      (hH.isSymmSndFDerivAt (by simp)).eq _ _
    _ = _ := hj.hasDerivAt.deriv.symm

theorem spatialPartial_comm (hH : ContDiffAt ℝ 2 (uncurry H) (t, x)) (i j : ι) :
    spatialPartial (fun y => spatialPartial (H t) y i) x j =
      spatialPartial (fun y => spatialPartial (H t) y j) x i := by
  have h (a b : ι) : spatialPartial (fun y => spatialPartial (H t) y a) x b =
      fderiv ℝ (fderiv ℝ (uncurry H)) (t, x) (0, Pi.single b 1) (0, Pi.single a 1) :=
    DFunLike.congr_fun
      ((hasFDerivAt_spatialColumn hH a).comp x (hasFDerivAt_prodMk_right t x)).fderiv
      (Pi.single b 1)
  rw [h i j, h j i]
  exact (hH.isSymmSndFDerivAt (by simp)).eq _ _

end MixedPartials

variable {F : ℝ → (ι → ℝ) → ι → ℝ} {i j : ι}

theorem det_columns_update_swap (C : ι → ι → ℝ) (u v : ι → ℝ) (hij : i ≠ j) :
    Matrix.detRowAlternating (update (update C j u) i v) =
      -Matrix.detRowAlternating (update (update C i u) j v) := by
  have hs : update (update C i u) j v ∘ Equiv.swap i j = update (update C j u) i v := by
    rw [Equiv.comp_swap_eq_update, update_of_ne hij, update_self, update_self,
      update_idem, update_comm hij u u C, update_idem]
  rw [← hs]
  exact (Matrix.detRowAlternating (R := ℝ)).map_swap _ hij

theorem mixedColumnTerm_swap (hF : ContDiffAt ℝ 2 (uncurry F) (t, x)) (hij : i ≠ j) :
    mixedColumnTerm F t x j i = -mixedColumnTerm F t x i j := by
  unfold mixedColumnTerm
  rw [spatialPartial_comm hF i j]
  exact det_columns_update_swap _ _ _ hij

theorem sum_mixedColumnTerm_eq_zero (hF : ContDiffAt ℝ 2 (uncurry F) (t, x)) :
    ∑ j, ∑ i ∈ Finset.univ.erase j, mixedColumnTerm F t x j i = 0 := by
  apply self_eq_neg.mp
  calc
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, mixedColumnTerm F t x j i :=
      Finset.sum_comm' fun j i => by simp [ne_comm]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, -mixedColumnTerm F t x i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      exact mixedColumnTerm_swap hF (Finset.mem_erase.mp hj).1.symm
    _ = _ := by simp only [Finset.sum_neg_distrib]

theorem hasDerivAt_det_spatial_fderiv_sum (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x)) :
    HasDerivAt (fun s => (fderiv ℝ (F s) x).det)
      (∑ j, spatialPartial (fun y => replacedDet F t y j) x j) t := by
  have h₂ : ContDiffAt ℝ 2 (uncurry F) (t, x) := hF.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  refine (hasDerivAt_det_spatial_fderiv hF).congr_deriv ?_
  simp_rw [spatialPartial_replacedDet hF, spatialPartial_deriv_time h₂]
  rw [Finset.sum_add_distrib, sum_mixedColumnTerm_eq_zero h₂, add_zero]

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function Set Topology
open scoped ContDiff

section Divergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → (ι → ℝ) → ι → ℝ} {φ : (ι → ℝ) → ℝ} {t : ℝ} {x : ι → ℝ}

def jacobianFlux (F : ℝ → (ι → ℝ) → ι → ℝ) (φ : (ι → ℝ) → ℝ) (j : ι)
    (t : ℝ) (x : ι → ℝ) : ℝ :=
  φ (F t x) * replacedDet F t x j

theorem hasFDerivAt_jacobianFlux (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) (j : ι) :
    HasFDerivAt (jacobianFlux F φ j t)
      (φ (F t x) • fderiv ℝ (fun y => replacedDet F t y j) x +
        replacedDet F t x j • fderiv ℝ (φ ∘ F t) x) x := by
  have hi := (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  have hf : DifferentiableAt ℝ (F t) x := (hF.differentiableAt (by simp)).comp x hi
  have hd : DifferentiableAt ℝ (fun y => replacedDet F t y j) x :=
    ((contDiffAt_replacedDet hF j).differentiableAt (by simp)).comp x hi
  exact (hφ.comp x hf).hasFDerivAt.mul hd.hasFDerivAt

theorem spatialPartial_jacobianFlux (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) (j : ι) :
    spatialPartial (jacobianFlux F φ j t) x j =
      φ (F t x) * spatialPartial (fun y => replacedDet F t y j) x j +
        replacedDet F t x j * spatialPartial (φ ∘ F t) x j :=
  DFunLike.congr_fun (hasFDerivAt_jacobianFlux hF hφ j).fderiv (Pi.single j 1)

theorem hasDerivAt_jacobianIntegrand (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) :
    HasDerivAt (fun s => jacobianIntegrand F φ s x)
      (∑ j, spatialPartial (jacobianFlux F φ j t) x j) t := by
  have hf := hF.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (fun s => F s x) t :=
    hf.comp (g:=uncurry F) t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have hw : DifferentiableAt ℝ (fun s => φ (F s x)) t := hφ.comp t ht
  refine (hw.hasDerivAt.mul (hasDerivAt_det_spatial_fderiv_sum hF)).congr_deriv ?_
  simp_rw [spatialPartial_jacobianFlux hF hφ]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_replacedDet_mul_spatialPartial hf hφ,
    add_comm, mul_comm (deriv _ t)]

theorem hasDerivAt_jacobianFlux_update (hF : ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : DifferentiableAt ℝ φ (F t x)) (j : ι) :
    HasDerivAt (fun u => jacobianFlux F φ j t (update x j u))
      (spatialPartial (jacobianFlux F φ j t) x j) (x j) :=
  hasDerivAt_spatialPartial (hasFDerivAt_jacobianFlux hF hφ j).differentiableAt j

section Continuity

variable {p : ℝ × (ι → ℝ)}

theorem contDiffAt_jacobianIntegrand (hF : ContDiffAt ℝ ∞ (uncurry F) p)
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiffAt ℝ ∞ (uncurry (jacobianIntegrand F φ)) p :=
  (hφ.comp_contDiffAt p hF).mul (contDiffAt_det_spatial_fderiv hF)

theorem contDiffAt_jacobianFlux (hF : ContDiffAt ℝ ∞ (uncurry F) p)
    (hφ : ContDiff ℝ ∞ φ) (j : ι) :
    ContDiffAt ℝ ∞ (uncurry (jacobianFlux F φ j)) p :=
  (hφ.comp_contDiffAt p hF).mul (contDiffAt_replacedDet hF j)

variable {K : Set (ι → ℝ)}
    (hF : ∀ t ∈ Icc 0 1, ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : ContDiff ℝ ∞ φ)

include hF hφ

theorem continuousOn_deriv_jacobianIntegrand :
    ContinuousOn (fun q : ℝ × (ι → ℝ) => deriv (fun s => jacobianIntegrand F φ s q.2) q.1)
      (Icc 0 1 ×ˢ K) := by
  intro q hq
  have hi := contDiffAt_jacobianIntegrand (hF q.1 hq.1 q.2 hq.2) hφ
  exact (contDiffAt_deriv_time hi).continuousAt.continuousWithinAt

theorem continuousOn_spatialPartial_jacobianFlux (j : ι) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) => spatialPartial (jacobianFlux F φ j q.1) q.2 j)
      (Icc 0 1 ×ˢ K) := by
  intro q hq
  have hj := contDiffAt_jacobianFlux (hF q.1 hq.1 q.2 hq.2) hφ j
  exact (hasFDerivAt_spatialColumn (hj.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) j).continuousAt.continuousWithinAt

end Continuity

end Divergence

section Faces

variable {k : ℕ} {r t : ℝ} {x : Fin (k + k) → ℝ}
    {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ} {φ : (Fin (k + k) → ℝ) → ℝ}

theorem CylinderCutoff.eventuallyEq_jacobianFlux_face
    (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)
    (ht : t ∈ Icc 0 1) (hx : x ∈ realBox k r) {i : Fin (k + k)}
    (hi : x i = -r ∨ x i = r) (j : Fin (k + k)) :
    uncurry (jacobianFlux F φ j) =ᶠ[𝓝 (t, x)] 0 := by
  filter_upwards [hw.face hr ht hx hi] with p hp
  change φ (F p.1 p.2) = 0 at hp
  rw [uncurry_apply_pair, jacobianFlux, hp, zero_mul, Pi.zero_apply]

theorem CylinderCutoff.jacobianFlux_face
    (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)
    (ht : t ∈ Icc 0 1) (hx : x ∈ realBox k r) {j : Fin (k + k)}
    (hj : x j = -r ∨ x j = r) : jacobianFlux F φ j t x = 0 :=
  (hw.eventuallyEq_jacobianFlux_face hr ht hx hj j).eq_of_nhds

theorem update_mem_realBox (hx : x ∈ realBox k r) (j : Fin (k + k)) {u : ℝ}
    (hu : u ∈ Icc (-r) r) : update x j u ∈ realBox k r :=
  ⟨le_update_iff.mpr ⟨hu.1, fun i _ => hx.1 i⟩, update_le_iff.mpr ⟨hu.2, fun i _ => hx.2 i⟩⟩

theorem hasDerivAt_jacobianFlux_line
    (hF : ∀ y ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, y)) (hφ : ContDiff ℝ ∞ φ)
    (hx : x ∈ realBox k r) (j : Fin (k + k)) {u : ℝ} (hu : u ∈ Icc (-r) r) :
    HasDerivAt (fun v => jacobianFlux F φ j t (update x j v))
      (spatialPartial (jacobianFlux F φ j t) (update x j u) j) u := by
  have hy := update_mem_realBox hx j hu
  simpa only [update_idem, update_self] using
    hasDerivAt_jacobianFlux_update (hF _ hy) (hφ.differentiable (by simp) _) j

theorem CylinderCutoff.jacobianFlux_endpoints
    (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)
    (ht : t ∈ Icc 0 1) (hx : x ∈ realBox k r) (j : Fin (k + k)) :
    jacobianFlux F φ j t (update x j (-r)) = 0 ∧ jacobianFlux F φ j t (update x j r) = 0 := by
  have h := neg_le_self hr.le
  exact ⟨hw.jacobianFlux_face hr ht (update_mem_realBox hx j (left_mem_Icc.mpr h))
      (.inl (update_self ..)),
    hw.jacobianFlux_face hr ht (update_mem_realBox hx j (right_mem_Icc.mpr h))
      (.inr (update_self ..))⟩

end Faces

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

def jacobianIntegral (k : ℕ) (r : ℝ)
    (F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ)
    (φ : (Fin (k + k) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in realBox k r, jacobianIntegrand F φ t x

variable {k : ℕ} {r t : ℝ} {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ}
    {φ : (Fin (k + k) → ℝ) → ℝ}

namespace CylinderCutoff

theorem jacobianIntegral_initial (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) :
    jacobianIntegral k r F φ 0 = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hx => hw.jacobianIntegrand_initial hx

end CylinderCutoff

theorem jacobianIntegral_pos_of_eventually_pos
    (hi : IntegrableOn (jacobianIntegrand F φ t) (realBox k r))
    (hn : ∀ x ∈ realBox k r, 0 ≤ jacobianIntegrand F φ t x)
    (hp : ∀ᶠ x in 𝓝 0, x ∈ realBox k r ∧ 0 < jacobianIntegrand F φ t x) :
    0 < jacobianIntegral k r F φ t := by
  have hae : 0 ≤ᵐ[volume.restrict (realBox k r)] jacobianIntegrand F φ t :=
    (ae_restrict_mem measurableSet_Icc).mono hn
  apply (setIntegral_pos_iff_support_of_nonneg_ae hae hi).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := 0)
  exact hp.mono fun _ hx => ⟨hx.2.ne', hx.1⟩

def JacobianEndpointEquality (k : ℕ) (r : ℝ) : Prop :=
  ∀ (F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ) (φ : (Fin (k + k) → ℝ) → ℝ),
    (∀ t ∈ Icc 0 1, ∀ x ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, x)) →
    ContDiff ℝ ∞ φ → CylinderCutoff (realBox k r) (φ ∘ uncurry F) →
    jacobianIntegral k r F φ 0 = jacobianIntegral k r F φ 1

variable {G : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ} {η : ℝ}

namespace IsolatingCube

variable (C : IsolatingCube G r)

include C

theorem exists_jacobianIntegral (hy : ‖y‖ < boundaryMin G r / 4) (hmiss : y ∉ G '' cube k r) :
    ∃ η : ℝ, 0 < η ∧ ∃ ε ∈ Ioo 0 (boundaryMin G r / 2),
      ∃ φ : (Fin (k + k) → ℝ) → ℝ, IsSmoothBump φ ε ∧
        CylinderCutoff (realBox k r) (φ ∘ uncurry (realPerturbation G y η)) ∧
        (∀ t, IntegrableOn (jacobianIntegrand (realPerturbation G y η) φ t) (realBox k r)) ∧
        jacobianIntegral k r (realPerturbation G y η) φ 0 = 0 ∧
        0 < jacobianIntegral k r (realPerturbation G y η) φ 1 := by
  obtain ⟨η, hη, ε, hε, φ, hφ, hw, _, hn, hp⟩ := C.exists_jacobianIntegrand hy hmiss
  have hi (t : ℝ) := (C.continuousOn_jacobianIntegrand hw t).integrableOn_Icc (μ := volume)
  exact ⟨η, hη, ε, hε, φ, hφ, hw, hi, hw.jacobianIntegral_initial,
    jacobianIntegral_pos_of_eventually_pos (hi 1) hn hp⟩

theorem cover_of_jacobianEndpointEquality (heq : JacobianEndpointEquality k r) :
    ball 0 (boundaryMin G r / 4) ⊆ G '' cube k r := by
  intro y hy
  by_contra hmiss
  obtain ⟨η, _, _, _, φ, hφ, hw, _, hi, hp⟩ :=
    C.exists_jacobianIntegral (mem_ball_zero_iff.mp hy) hmiss
  have he := heq (realPerturbation G y η) φ
    (fun t _ _ hx => C.contDiffAt_realPerturbation hx y η t) hφ.smooth hw
  exact hp.ne' (he.symm.trans hi)

end IsolatingCube

theorem hasLocalImage_of_jacobianEndpointEquality (hk : 1 ≤ k)
    (heq : ∀ r, 0 < r → JacobianEndpointEquality k r)
    (ha : AnalyticAt ℂ G 0) (h0 : G 0 = 0) (hi : ∀ᶠ u in 𝓝[≠] 0, G u ≠ 0) :
    HasLocalImage G :=
  hasLocalImage_of_cube_cover hk ha h0 hi fun r C =>
    C.cover_of_jacobianEndpointEquality (heq r C.pos)

theorem frequently_nonneg_of_jacobianEndpointEquality {m : ℕ}
    {g : Fin m → (Fin k → ℂ) → ℂ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (ha : ∀ i, AnalyticAt ℂ (g i) 0) (h0 : ∀ i, g i 0 = 0)
    (heq : ∀ r, 0 < r → JacobianEndpointEquality k r) :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, g i u = (t : ℂ) :=
  frequently_nonneg_of_local_image hm hmk ha h0
    (hasLocalImage_of_jacobianEndpointEquality (hm.trans hmk) heq)

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Function MeasureTheory Set
open scoped ContDiff

section Slicing

theorem integral_Icc_eq_integral_insertNth {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IntegrableOn f (Icc a b)) (j : Fin (n + 1)) :
    (∫ x in Icc a b, f x) =
      ∫ y in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        ∫ u in Icc (a j) (b j), f (j.insertNth u y) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm _
  have hbox : e ⁻¹' Icc a b = Icc (a j) (b j) ×ˢ Icc (a ∘ j.succAbove) (b ∘ j.succAbove) :=
    Set.ext fun _ => Fin.insertNth_mem_Icc
  have hi := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hf
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding f (Icc a b)]
  rw [IntegrableOn] at hi
  rw [hbox, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi ⊢
  exact integral_prod_symm _ hi

theorem integral_Icc_eq_zero_of_integral_update_eq_zero {n : ℕ} {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) (j : Fin n)
    (hz : ∀ x ∈ Icc a b, (∫ u in Icc (a j) (b j), f (update x j u)) = 0) :
    (∫ x in Icc a b, f x) = 0 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    rw [integral_Icc_eq_integral_insertNth hf j]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hx : j.insertNth (a j) y ∈ Icc a b :=
      Fin.insertNth_mem_Icc.mpr ⟨left_mem_Icc.mpr (hab j), hy⟩
    simpa only [Fin.update_insertNth] using hz _ hx

end Slicing

variable {k : ℕ} {r t : ℝ} {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ}
    {φ : (Fin (k + k) → ℝ) → ℝ}
    (hF : ∀ t ∈ Icc 0 1, ∀ x ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : ContDiff ℝ ∞ φ)

include hF hφ

theorem continuousOn_spatialPartial_jacobianFlux_slice (ht : t ∈ Icc 0 1)
    (j : Fin (k + k)) :
    ContinuousOn (fun x => spatialPartial (jacobianFlux F φ j t) x j) (realBox k r) :=
  (continuousOn_spatialPartial_jacobianFlux hF hφ j).comp
    (Continuous.prodMk_right t).continuousOn fun _ hx => ⟨ht, hx⟩

theorem integrableOn_spatialPartial_jacobianFlux (ht : t ∈ Icc 0 1) (j : Fin (k + k)) :
    IntegrableOn (fun x => spatialPartial (jacobianFlux F φ j t) x j) (realBox k r) :=
  (continuousOn_spatialPartial_jacobianFlux_slice hF hφ ht j).integrableOn_Icc

theorem deriv_jacobianIntegrand_eqOn_divergence (ht : t ∈ Icc 0 1) :
    EqOn (fun x => deriv (fun s => jacobianIntegrand F φ s x) t)
      (fun x => ∑ j, spatialPartial (jacobianFlux F φ j t) x j) (realBox k r) :=
  fun x hx => (hasDerivAt_jacobianIntegrand (hF t ht x hx) (hφ.differentiable (by simp) _)).deriv

theorem integral_spatialPartial_jacobianFlux_line_eq_sub (ht : t ∈ Icc 0 1)
    {x : Fin (k + k) → ℝ} (hx : x ∈ realBox k r) (j : Fin (k + k)) :
    (∫ u in Icc (-r) r, spatialPartial (jacobianFlux F φ j t) (update x j u) j) =
      jacobianFlux F φ j t (update x j r) - jacobianFlux F φ j t (update x j (-r)) := by
  have h : -r ≤ r := (hx.1 j).trans (hx.2 j)
  have hc : ContinuousOn (fun u => spatialPartial (jacobianFlux F φ j t) (update x j u) j)
      (Icc (-r) r) :=
    (continuousOn_spatialPartial_jacobianFlux_slice hF hφ ht j).comp
      ((continuous_const (y := x)).update j continuous_id).continuousOn
      fun _ hu => update_mem_realBox hx j hu
  have hd (u : ℝ) (hu : u ∈ uIcc (-r) r) :=
    hasDerivAt_jacobianFlux_line (hF t ht) hφ hx j (u := u) (by rwa [uIcc_of_le h] at hu)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc h)

namespace CylinderCutoff

variable (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)

include hw hr

theorem integral_spatialPartial_jacobianFlux_line (ht : t ∈ Icc 0 1)
    {x : Fin (k + k) → ℝ} (hx : x ∈ realBox k r) (j : Fin (k + k)) :
    (∫ u in Icc (-r) r, spatialPartial (jacobianFlux F φ j t) (update x j u) j) = 0 := by
  obtain ⟨hl, hu⟩ := hw.jacobianFlux_endpoints hr ht hx j
  rw [integral_spatialPartial_jacobianFlux_line_eq_sub hF hφ ht hx j, hu, hl, sub_self]

theorem integral_spatialPartial_jacobianFlux (ht : t ∈ Icc 0 1) (j : Fin (k + k)) :
    (∫ x in realBox k r, spatialPartial (jacobianFlux F φ j t) x j) = 0 :=
  integral_Icc_eq_zero_of_integral_update_eq_zero (fun _ => neg_le_self hr.le)
    (integrableOn_spatialPartial_jacobianFlux hF hφ ht j) j fun _ hx =>
      hw.integral_spatialPartial_jacobianFlux_line hF hφ hr ht hx j

theorem integral_divergence_jacobianFlux (ht : t ∈ Icc 0 1) :
    (∫ x in realBox k r, ∑ j, spatialPartial (jacobianFlux F φ j t) x j) = 0 := by
  rw [integral_finsetSum _ (fun j _ => integrableOn_spatialPartial_jacobianFlux hF hφ ht j)]
  exact Finset.sum_eq_zero fun j _ => hw.integral_spatialPartial_jacobianFlux hF hφ hr ht j

theorem integral_deriv_jacobianIntegrand (ht : t ∈ Icc 0 1) :
    (∫ x in realBox k r, deriv (fun s => jacobianIntegrand F φ s x) t) = 0 :=
  (setIntegral_congr_fun measurableSet_Icc (deriv_jacobianIntegrand_eqOn_divergence hF hφ ht)).trans
    (hw.integral_divergence_jacobianFlux hF hφ hr ht)

end CylinderCutoff

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

variable {k : ℕ} {r : ℝ}

section TimeIntegration

variable {F : ℝ → (Fin (k + k) → ℝ) → Fin (k + k) → ℝ}
    {φ : (Fin (k + k) → ℝ) → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Icc 0 1, ∀ x ∈ realBox k r, ContDiffAt ℝ ∞ (uncurry F) (t, x))
    (hφ : ContDiff ℝ ∞ φ)

include hF hφ

theorem integrableOn_deriv_jacobianIntegrand_cylinder :
    IntegrableOn (fun p : ℝ × (Fin (k + k) → ℝ) =>
      deriv (fun s => jacobianIntegrand F φ s p.2) p.1) (Icc 0 1 ×ˢ realBox k r) :=
  (continuousOn_deriv_jacobianIntegrand hF hφ).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem intervalIntegral_deriv_jacobianIntegrand_eq_sub (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) {x : Fin (k + k) → ℝ} (hx : x ∈ realBox k r) :
    (∫ t in a..b, deriv (fun s => jacobianIntegrand F φ s x) t) =
      jacobianIntegrand F φ b x - jacobianIntegrand F φ a x := by
  have hc : ContinuousOn (deriv (fun s => jacobianIntegrand F φ s x)) (uIcc a b) :=
    (continuousOn_deriv_jacobianIntegrand hF hφ).comp
      (Continuous.prodMk_left x).continuousOn fun _ ht => ⟨uIcc_subset_Icc ha hb ht, hx⟩
  refine intervalIntegral.integral_deriv_eq_sub (fun t ht => ?_) hc.intervalIntegrable
  exact (hasDerivAt_jacobianIntegrand (hF t (uIcc_subset_Icc ha hb ht) x hx)
    (hφ.differentiable (by simp) _)).differentiableAt

theorem jacobianIntegral_sub (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    jacobianIntegral k r F φ b - jacobianIntegral k r F φ a =
      ∫ t in a..b, ∫ x in realBox k r, deriv (fun s => jacobianIntegrand F φ s x) t := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 1) :
      IntegrableOn (jacobianIntegrand F φ t) (realBox k r) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    have hc := (contDiffAt_jacobianIntegrand (hF t ht x hx) hφ).continuousAt
    exact (hc.comp (f := fun y => (t, y)) (Continuous.prodMk_right t).continuousAt).continuousWithinAt
  unfold jacobianIntegral
  rw [← integral_sub (hi b hb) (hi a ha), intervalIntegral_integral_swap]
  · exact setIntegral_congr_fun measurableSet_Icc fun _ hx =>
      (intervalIntegral_deriv_jacobianIntegrand_eq_sub hF hφ ha hb hx).symm
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (integrableOn_deriv_jacobianIntegrand_cylinder hF hφ).mono_set
      (prod_mono_left (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))

namespace CylinderCutoff

variable (hw : CylinderCutoff (realBox k r) (φ ∘ uncurry F)) (hr : 0 < r)

include hw hr

theorem jacobianIntegral_eq (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    jacobianIntegral k r F φ a = jacobianIntegral k r F φ b := by
  apply sub_eq_zero.mp
  rw [jacobianIntegral_sub hF hφ hb ha]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
    intervalIntegral.integral_zero
  exact fun _ ht => hw.integral_deriv_jacobianIntegrand hF hφ hr (uIcc_subset_Icc hb ha ht)

end CylinderCutoff

end TimeIntegration

theorem jacobianEndpointEquality (hr : 0 < r) : JacobianEndpointEquality k r :=
  fun _ _ hF hφ hw => hw.jacobianIntegral_eq hF hφ hr
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

variable {G : (Fin k → ℂ) → Fin k → ℂ}

variable {m : ℕ} {g : Fin m → (Fin k → ℂ) → ℂ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (ha : ∀ i, AnalyticAt ℂ (g i) 0) (h0 : ∀ i, g i 0 = 0)

include hm hmk ha h0

theorem frequently_nonneg :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, g i u = (t : ℂ) :=
  frequently_nonneg_of_jacobianEndpointEquality hm hmk ha h0 (fun _ => jacobianEndpointEquality)

end DelaunayDirect.SaturatedPrice.SimultaneousValue

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Filter Topology

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (δ : ℝ)

theorem continuous_pathObjective {x y : B.Vertex} (P : B.H.Path x y) :
    Continuous (fun p => B.pathObjective δ p P) := by
  unfold pathObjective
  refine ((B.continuous_walkLength P.val).add (Continuous.const_mul ?_ δ)).add
    (Continuous.const_mul ?_ (δ ^ 2))
  · simp only [boundarySide, edgeLength_mk]
    exact continuous_finsetSum _ fun v _ =>
      (continuous_apply v).dist (continuous_apply (v + 1))
  · exact continuous_finsetSum _ fun r _ =>
      ((continuous_apply (B.joinUpper r)).norm.pow 2).add
        ((continuous_apply (B.joinLower r)).norm.pow 2)

variable (p : B.Vertex → ℂ)

theorem objective_le_pathObjective (P : B.H.Path B.source B.target) :
    B.objective δ p ≤ B.pathObjective δ p P :=
  add_le_add (add_le_add (B.d_H_le_walkLength p P.val) le_rfl) le_rfl

theorem lt_objective_iff {a : ℝ} :
    a < B.objective δ p ↔
      ∀ P : B.H.Path B.source B.target, a < B.pathObjective δ p P := by
  refine ⟨fun h P => h.trans_le (B.objective_le_pathObjective δ p P), fun h => ?_⟩
  obtain ⟨P, hP⟩ := B.exists_shortest_path p B.source B.target
  exact (h P).trans_eq ((B.pathObjective_eq_objective_iff δ p P).mpr hP)

theorem eventually_objective_lt_pathObjective_of_not_shortest :
    ∀ᶠ q in 𝓝 p, ∀ P : B.H.Path B.source B.target,
      B.walkLength p P.val ≠ B.terminalDistance p →
        B.objective δ p < B.pathObjective δ q P := by
  refine eventually_all.mpr fun P => eventually_all.mpr fun hP => ?_
  have hne := (B.pathObjective_eq_objective_iff δ p P).not.mpr hP
  exact ((B.continuous_pathObjective δ P).tendsto p).eventually_const_lt
    ((B.objective_le_pathObjective δ p P).lt_of_ne (Ne.symm hne))

theorem eventually_objective_lt_iff :
    ∀ᶠ q in 𝓝 p, B.objective δ p < B.objective δ q ↔
      ∀ P : B.H.Path B.source B.target, B.walkLength p P.val = B.terminalDistance p →
        B.objective δ p < B.pathObjective δ q P := by
  filter_upwards [B.eventually_objective_lt_pathObjective_of_not_shortest δ p] with q hq
  rw [B.lt_objective_iff]
  refine ⟨fun h P _ => h P, fun h P => ?_⟩
  by_cases hP : B.walkLength p P.val = B.terminalDistance p
  · exact h P hP
  · exact hq P hP

end BoundaryLists

namespace AuxiliaryDevelopment

variable [NeZero n] (D : AuxiliaryDevelopment n)

theorem frequently_pathVariation_eq_of_proper_span (δ : ℝ)
    (hlt : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) <
      D.boundary.unitFlows D.develop) :
    ∃ᶠ u in 𝓝[≠] (0 : Fin (n + 1) → ℂ), ∃ t : ℝ, 0 ≤ t ∧
      ∀ f ∈ D.boundary.shortestPathVectors D.develop, D.pathVariation δ u f = (t : ℂ) := by
  obtain ⟨m, hm, hk, P, hP⟩ := D.exists_shortestPathBasis_of_lt hlt
  let g (i : Fin m) (u : Fin (n + 1) → ℂ) := D.pathVariation δ u (D.boundary.pathVector (P i))
  have ha : ∀ i, AnalyticAt ℂ (g i) 0 := fun i => D.analyticAt_pathVariation δ _
  have h0 : ∀ i, g i 0 = 0 := fun i => D.pathVariation_zero δ _
  refine (SimultaneousValue.frequently_nonneg hm hk ha h0).mono ?_
  rintro u ⟨t, ht, he⟩
  exact ⟨t, ht, fun _ hf => hP.eq_of_mem (D.pathVariation δ u) he hf⟩

variable {δ : ℝ}

theorem frequently_objective_lt_of_proper_span (hδ : 0 < δ)
    (hlt : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) <
      D.boundary.unitFlows D.develop) :
    ∃ᶠ u in 𝓝[≠] (0 : Fin (n + 1) → ℂ),
      D.boundary.objective δ D.develop < D.boundary.objective δ (D.normalizedVertex u) := by
  have hnear := D.tendsto_normalizedVertex.eventually
    (D.boundary.eventually_objective_lt_iff δ D.develop)
  refine ((D.frequently_pathVariation_eq_of_proper_span δ hlt).and_eventually
    (D.eventually_separatorDisplacementSq_pos.and (hnear.filter_mono nhdsWithin_le_nhds))).mono ?_
  rintro u ⟨⟨t, ht, he⟩, hu, h⟩
  refine h.mpr fun P hP => D.objective_lt_pathObjective_of_shortest hδ hu hP ?_
  rwa [he _ ⟨P, hP, rfl⟩, Complex.ofReal_re]

theorem affineSpan_shortestPathVectors_eq_unitFlows_of_isLocalMax (hδ : 0 < δ)
    (hmax : IsLocalMax (D.boundary.objective δ ∘ D.normalizedVertex) 0) :
    affineSpan ℝ (D.boundary.shortestPathVectors D.develop) =
      D.boundary.unitFlows D.develop := by
  by_contra hne
  have hlt := lt_of_le_of_ne D.affineSpan_shortestPathVectors_le_unitFlows hne
  change ∀ᶠ u in 𝓝 0, D.boundary.objective δ (D.normalizedVertex u) ≤
    D.boundary.objective δ (D.normalizedVertex 0) at hmax
  rw [D.normalizedVertex_zero] at hmax
  exact (D.frequently_objective_lt_of_proper_span hδ hlt).filter_mono nhdsWithin_le_nhds
    (hmax.mono fun _ h => h.not_gt)

end AuxiliaryDevelopment

theorem AuxiliaryTest.Maximizes.affineSpan_shortestPathVectors_eq_unitFlows
    [NeZero n] {M B : ℕ} {r₀ δ : ℝ} {T : AuxiliaryTest n}
    (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance) :
    affineSpan ℝ (T.boundary.shortestPathVectors T.develop) = T.boundary.unitFlows T.develop :=
  T.affineSpan_shortestPathVectors_eq_unitFlows_of_isLocalMax hδ
    (hT.isLocalMax_normalizedObjective hd)

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

variable {n : ℕ}

namespace BoundaryLists

variable (B : BoundaryLists n) (p : B.Vertex → ℂ)

theorem netOutflow_signed_single (e : B.H.edgeSet) {x y : B.Vertex}
    (he : e.val = s(x, y)) :
    B.netOutflow p (B.flowIncidence p x e • Pi.single e 1) =
      Pi.single x 1 - Pi.single y 1 := by
  rw [map_smul, netOutflow_single]
  rcases Sym2.eq_iff.mp ((B.edge_orient p e).trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [flowIncidence_fst, one_smul]
  · rw [flowIncidence_snd, neg_one_smul, neg_sub]

theorem exists_shortest_path_mem_edges_of_mem_affineSpan
    {f : B.H.edgeSet → ℝ} (hf : f ∈ affineSpan ℝ (B.shortestPathVectors p))
    {e : B.H.edgeSet} (he : f e ≠ 0) :
    ∃ P : B.H.Path B.source B.target,
      B.walkLength p P.val = B.terminalDistance p ∧ e.val ∈ P.val.edges := by
  by_contra h
  have hz : Set.EqOn (AffineMap.proj e : (B.H.edgeSet → ℝ) →ᵃ[ℝ] ℝ)
      (AffineMap.const ℝ _ 0) (B.shortestPathVectors p) := by
    rintro _ ⟨P, hP, rfl⟩
    exact (B.pathVector_eq_zero_iff P e).mpr fun hmem => h ⟨P, hP, hmem⟩
  exact he (AffineMap.eqOn_affineSpan hz hf)

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

def cellEdge (i : Fin (n + 1)) : (D.cell i).Vertex ↪ D.boundary.H.edgeSet where
  toFun k := ⟨D.sideMap i k, D.sideMap_mem_edgeSet i k⟩
  inj' := fun _ _ h => D.sideMap_injective i (congrArg Subtype.val h)

@[simp] theorem cellEdge_val (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    (D.cellEdge i k).val = D.sideMap i k := rfl

def cellCirculation (i : Fin (n + 1)) : D.boundary.H.edgeSet → ℝ :=
  ∑ k, D.boundary.flowIncidence D.develop (D.vertexMap i k) (D.cellEdge i k) •
    Pi.single (D.cellEdge i k) 1

theorem netOutflow_cellCirculation (i : Fin (n + 1)) :
    D.boundary.netOutflow D.develop (D.cellCirculation i) = 0 := by
  let v (k : (D.cell i).Vertex) : D.boundary.Vertex → ℝ := Pi.single (D.vertexMap i k) 1
  calc
    _ = ∑ k, (v k - v (k + 1)) := by
      rw [cellCirculation, map_sum]
      exact Finset.sum_congr rfl fun k _ =>
        D.boundary.netOutflow_signed_single D.develop (D.cellEdge i k) rfl
    _ = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (Equiv.sum_comp (Equiv.addRight 1) v).symm

theorem cellCirculation_mem (i : Fin (n + 1)) :
    D.cellCirculation i ∈ D.boundary.circulations D.develop :=
  LinearMap.mem_ker.mpr (D.netOutflow_cellCirculation i)

theorem cellCirculation_cellEdge (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    D.cellCirculation i (D.cellEdge i k) =
      D.boundary.flowIncidence D.develop (D.vertexMap i k) (D.cellEdge i k) := by
  simp [cellCirculation, Finset.sum_apply, Pi.single_apply]

theorem abs_cellCirculation_cellEdge (i : Fin (n + 1)) (k : (D.cell i).Vertex) :
    |D.cellCirculation i (D.cellEdge i k)| = 1 := by
  rw [D.cellCirculation_cellEdge]
  rcases Sym2.eq_iff.mp (D.boundary.edge_orient D.develop (D.cellEdge i k)) with
    ⟨hx, _⟩ | ⟨_, hx⟩
  · rw [← hx, BoundaryLists.flowIncidence_fst, abs_one]
  · rw [← hx, BoundaryLists.flowIncidence_snd, abs_neg, abs_one]

theorem support_cellCirculation (i : Fin (n + 1)) :
    Function.support (D.cellCirculation i) = Set.range (D.cellEdge i) := by
  ext e
  rw [Function.mem_support]
  constructor
  · intro he
    by_contra h
    apply he
    rw [cellCirculation, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : e ≠ D.cellEdge i k := fun heq => h ⟨k, heq.symm⟩
    simp [hne]
  · rintro ⟨k, rfl⟩ h
    have ha := D.abs_cellCirculation_cellEdge i k
    simp [h] at ha

theorem unitFlows_apply_surjective (e : D.boundary.H.edgeSet) :
    ∀ a : ℝ, ∃ f ∈ D.boundary.unitFlows D.develop, f e = a := by
  obtain ⟨i, k, he⟩ := (D.mem_edgeSet_iff e.val).mp e.property
  apply (D.boundary.unitFlows_apply_surjective_iff D.develop e).mpr
  refine ⟨D.cellCirculation i, D.cellCirculation_mem i, ?_⟩
  rw [← Function.mem_support, D.support_cellCirculation]
  exact ⟨k, Subtype.ext he⟩

def SeparatorsTight : Prop :=
  ∀ j, |D.boundary.sourceLabel D.develop (D.boundary.joinUpper j) -
      D.boundary.sourceLabel D.develop (D.boundary.joinLower j)| =
    dist (D.separator j).L (D.separator j).U

variable (hspan : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) =
  D.boundary.unitFlows D.develop)

include hspan

theorem exists_shortest_path_mem_edges_of_span {e : Sym2 D.boundary.Vertex}
    (he : e ∈ D.boundary.H.edgeSet) :
    ∃ P : D.boundary.H.Path D.boundary.source D.boundary.target,
      D.boundary.walkLength D.develop P.val = D.boundary.terminalDistance D.develop ∧
      e ∈ P.val.edges := by
  obtain ⟨f, hf, h1⟩ := D.unitFlows_apply_surjective ⟨e, he⟩ 1
  rw [← hspan] at hf
  exact D.boundary.exists_shortest_path_mem_edges_of_mem_affineSpan D.develop hf
    (h1.trans_ne one_ne_zero)

theorem sourceLabel_tight_of_span {x y : D.boundary.Vertex} (hxy : D.boundary.H.Adj x y) :
    |D.boundary.sourceLabel D.develop x - D.boundary.sourceLabel D.develop y| =
      dist (D.develop x) (D.develop y) := by
  obtain ⟨P, hP, he⟩ := D.exists_shortest_path_mem_edges_of_span hspan (e := s(x, y)) hxy
  exact D.boundary.sourceLabel_tight_of_mem_edges D.develop hP he

theorem separatorsTight_of_span : D.SeparatorsTight := by
  intro j
  rw [abs_sub_comm, D.sourceLabel_tight_of_span hspan (D.boundary.adj_join j),
    D.develop_joinLower, D.develop_joinUpper]

end AuxiliaryDevelopment

namespace AuxiliaryTest.Maximizes

variable [NeZero n] {M B : ℕ} {r₀ δ : ℝ} {T : AuxiliaryTest n}
  (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance)

include hT hδ hd

theorem separatorsTight : T.SeparatorsTight :=
  T.separatorsTight_of_span (hT.affineSpan_shortestPathVectors_eq_unitFlows hδ hd)

end AuxiliaryTest.Maximizes

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open SimpleGraph TerminalRefinement

variable {n : ℕ}

namespace BoundaryLists

open Set

variable (B : BoundaryLists n) {a b x y : B.Vertex}

private theorem not_oppositeArcs_boundary (z x y : B.Vertex) :
    ¬ OppositeArcs z (z + 1) x y := by
  have hsize : 1 < B.L + B.U := Nat.add_le_add B.L_pos B.U_pos
  simp only [OppositeArcs, uIoo_eq_union, mem_union, mem_Ioo, mem_uIcc,
    Fin.lt_def, Fin.le_def, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hsize]
  split <;> omega

private theorem not_oppositeArcs_nested {i j : Fin n} (h : i < j) :
    ¬ OppositeArcs (B.joinLower i) (B.joinUpper i) (B.joinLower j) (B.joinUpper j) := by
  obtain ⟨hl, hm, hu, _⟩ := B.joiningSides_nested h
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · exact h (mem_uIcc_of_le (hl.trans hm.le) hu)
  · exact h (mem_uIcc_of_le hl (hm.le.trans hu))

theorem not_oppositeArcs_of_adj (hab : B.H.Adj a b) (hxy : B.H.Adj x y) :
    ¬ OppositeArcs a b x y := by
  intro h
  rcases (B.mem_edges_iff _).mp ((B.adj_iff _ _).mp hab) with ⟨z, hz⟩ | ⟨i, hi⟩
  · exact B.not_oppositeArcs_boundary z x y (h.of_pair hz.symm)
  rcases (B.mem_edges_iff _).mp ((B.adj_iff _ _).mp hxy) with ⟨z, hz⟩ | ⟨j, hj⟩
  · exact B.not_oppositeArcs_boundary z a b (h.cross.of_pair hz.symm)
  have ho := (h.of_pair hi.symm).cross.of_pair hj.symm
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact B.not_oppositeArcs_nested hij ho.cross
  · exact ho.distinct.1 rfl
  · exact B.not_oppositeArcs_nested hji ho

private theorem exists_dart_oppositeArcs (q : B.H.Walk x y)
    (ha : a ∉ q.support) (hb : b ∉ q.support) (ho : OppositeArcs a b x y) :
    ∃ d ∈ q.darts, OppositeArcs a b d.fst d.snd := by
  have inside {v : B.Vertex} (hv : v ∈ q.support) (h : v ∈ uIcc a b) : v ∈ uIoo a b := by
    have hva : v ≠ a := fun e => ha (e ▸ hv)
    have hvb : v ≠ b := fun e => hb (e ▸ hv)
    rcases mem_uIcc.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact mem_uIoo_of_lt (hl.lt_of_ne hva.symm) (hr.lt_of_ne hvb)
    · exact mem_uIoo_of_gt (hl.lt_of_ne hvb.symm) (hr.lt_of_ne hva)
  rcases ho with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨d, hd, h₁, h₂⟩ := q.exists_boundary_dart (uIcc a b) (uIoo_subset_uIcc_self hx) hy
    exact ⟨d, hd, .inl ⟨inside (q.dart_fst_mem_support_of_mem_darts hd) h₁, h₂⟩⟩
  · obtain ⟨d, hd, h₁, h₂⟩ := q.exists_boundary_dart (uIcc a b)ᶜ hx
      (notMem_compl_iff.mpr (uIoo_subset_uIcc_self hy))
    exact ⟨d, hd, .inr ⟨inside (q.dart_snd_mem_support_of_mem_darts hd)
      (notMem_compl_iff.mp h₂), h₁⟩⟩

theorem not_oppositeArcs_of_disjoint {p : B.H.Walk a b} {q : B.H.Walk x y}
    (hd : p.support.Disjoint q.support) : ¬ OppositeArcs a b x y := by
  intro ho
  obtain ⟨d, hdq, h⟩ := B.exists_dart_oppositeArcs q
    (hd p.start_mem_support) (hd p.end_mem_support) ho
  obtain ⟨e, _, he⟩ := B.exists_dart_oppositeArcs p
    (hd.symm (q.dart_fst_mem_support_of_mem_darts hdq))
    (hd.symm (q.dart_snd_mem_support_of_mem_darts hdq)) h.cross
  exact B.not_oppositeArcs_of_adj d.adj e.adj he

variable (P : B.H.Path B.source B.target)

private theorem not_reverse_of_order (hab : B.H.Adj a b)
    (ho : B.source ≠ a → b ≠ B.target → OppositeArcs B.source b a B.target) :
    ¬ hab.symm.toWalk.IsSubwalk P.val := by
  rintro ⟨p, q, he⟩
  have hp := P.property
  rw [he, ← Walk.append_assoc] at hp
  change (p.append (q.cons hab.symm)).IsPath at hp
  have hd := hp.disjoint_support_of_append Walk.not_nil_cons
  rw [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, List.tail_cons] at hd
  have hne := List.disjoint_iff_ne.mp hd
  exact B.not_oppositeArcs_of_disjoint hd (ho
    (hne _ p.start_mem_support _ q.start_mem_support)
    (hne _ p.end_mem_support _ q.end_mem_support))

theorem lower_step_not_reverse (i : Fin B.L) :
    ¬ (B.adj_lower i).symm.toWalk.IsSubwalk P.val := by
  refine B.not_reverse_of_order P (B.adj_lower i) ?_
  intro hs ht
  have ha : B.source < B.lower i.castSucc := lt_of_le_of_ne (Fin.zero_le _) hs
  have hb : B.lower i.succ < B.target :=
    lt_of_le_of_ne (B.strictMono_lower.monotone i.succ.le_last) ht
  exact .inl ⟨mem_uIoo_of_lt ha (B.strictMono_lower i.castSucc_lt_succ),
    notMem_uIcc_of_gt B.source_lt_target hb⟩

theorem upper_step_not_reverse (i : Fin B.U) :
    ¬ (B.adj_upper i).symm.toWalk.IsSubwalk P.val := by
  refine B.not_reverse_of_order P (B.adj_upper i) ?_
  intro hs ht
  have hi : 0 < i.castSucc := lt_of_le_of_ne (Fin.zero_le _) fun h =>
    hs (B.upper_zero.symm.trans (congrArg B.upper h))
  have hj : i.succ < Fin.last _ := lt_of_le_of_ne i.succ.le_last fun h =>
    ht ((congrArg B.upper h).trans B.upper_last)
  have hb := B.upper_lt_upper i.succ_pos hj
  rw [B.upper_last] at hb
  have ha := B.upper_lt_upper hi i.castSucc_lt_succ
  exact .inr ⟨mem_uIoo_of_lt B.source_lt_target hb,
    notMem_uIcc_of_gt (B.source_lt_target.trans (hb.trans ha)) ha⟩

theorem lower_step_forward_iff (i : Fin B.L) :
    (B.adj_lower i).toWalk.IsSubwalk P.val ↔
      s(B.lower i.castSucc, B.lower i.succ) ∈ P.val.edges := by
  rw [← Walk.isSubwalk_toWalk_iff_mem_edges (B.adj_lower i),
    or_iff_left (B.lower_step_not_reverse P i)]

theorem upper_step_forward_iff (i : Fin B.U) :
    (B.adj_upper i).toWalk.IsSubwalk P.val ↔
      s(B.upper i.castSucc, B.upper i.succ) ∈ P.val.edges := by
  rw [← Walk.isSubwalk_toWalk_iff_mem_edges (B.adj_upper i),
    or_iff_left (B.upper_step_not_reverse P i)]

theorem shortest_of_sourceLabel_steps (p : B.Vertex → ℂ) {k : ℕ}
    {v : Fin (k + 1) → B.Vertex} (hv : P.val.support = List.ofFn v)
    (h : ∀ i : Fin k, B.sourceLabel p (v i.succ) - B.sourceLabel p (v i.castSucc) =
      dist (p (v i.castSucc)) (p (v i.succ))) :
    B.walkLength p P.val = B.terminalDistance p := by
  have hc : P.val.support.IsChain
      (fun a b => B.sourceLabel p b - B.sourceLabel p a = dist (p a) (p b)) := by
    rw [hv]
    exact List.isChain_ofFn.mpr fun i hi => h ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  apply (B.shortest_iff_sourceLabel_darts p P.val).mpr
  intro d hd
  obtain ⟨l,r,he⟩ := Walk.mem_darts_iff_fst_snd_infix_support.mp hd
  rw [← he] at hc
  simp only [List.append_assoc,List.isChain_append] at hc
  have hpair := hc.2.1.1
  rw [List.isChain_pair] at hpair
  exact hpair

end BoundaryLists

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

def OuterPathsShortest : Prop :=
  D.boundary.walkLength D.develop D.boundary.lowerPath.val =
    D.boundary.terminalDistance D.develop ∧
  D.boundary.walkLength D.develop D.boundary.upperPath.val =
    D.boundary.terminalDistance D.develop

variable (hspan : affineSpan ℝ (D.boundary.shortestPathVectors D.develop) =
  D.boundary.unitFlows D.develop)

include hspan

private theorem sourceLabel_step_of_span {x y : D.boundary.Vertex}
    (hxy : D.boundary.H.Adj x y)
    (hf : ∀ P : D.boundary.H.Path D.boundary.source D.boundary.target,
      hxy.toWalk.IsSubwalk P.val ↔ s(x, y) ∈ P.val.edges) :
    D.boundary.sourceLabel D.develop y - D.boundary.sourceLabel D.develop x =
      dist (D.develop x) (D.develop y) := by
  obtain ⟨P, hP, he⟩ := D.exists_shortest_path_mem_edges_of_span hspan (e := s(x, y)) hxy
  have hd := (P.val.isSubwalk_toWalk_iff_mem_darts hxy).mp ((hf P).mpr he)
  exact D.boundary.sourceLabel_sub_of_mem_darts D.develop hP hd

theorem sourceLabel_lower_step_of_span (i : Fin D.boundary.L) :
    D.boundary.sourceLabel D.develop (D.boundary.lower i.succ) -
      D.boundary.sourceLabel D.develop (D.boundary.lower i.castSucc) =
    dist (D.develop (D.boundary.lower i.castSucc)) (D.develop (D.boundary.lower i.succ)) :=
  D.sourceLabel_step_of_span hspan (D.boundary.adj_lower i)
    (fun P => D.boundary.lower_step_forward_iff P i)

theorem sourceLabel_upper_step_of_span (i : Fin D.boundary.U) :
    D.boundary.sourceLabel D.develop (D.boundary.upper i.succ) -
      D.boundary.sourceLabel D.develop (D.boundary.upper i.castSucc) =
    dist (D.develop (D.boundary.upper i.castSucc)) (D.develop (D.boundary.upper i.succ)) :=
  D.sourceLabel_step_of_span hspan (D.boundary.adj_upper i)
    (fun P => D.boundary.upper_step_forward_iff P i)

theorem outerPathsShortest_of_span : D.OuterPathsShortest :=
  ⟨D.boundary.shortest_of_sourceLabel_steps D.boundary.lowerPath D.develop
      D.boundary.support_lowerPath (D.sourceLabel_lower_step_of_span hspan),
    D.boundary.shortest_of_sourceLabel_steps D.boundary.upperPath D.develop
      D.boundary.support_upperPath (D.sourceLabel_upper_step_of_span hspan)⟩

end AuxiliaryDevelopment

theorem AuxiliaryTest.Maximizes.outerPathsShortest [NeZero n] {M B : ℕ} {r₀ δ : ℝ}
    {T : AuxiliaryTest n} (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance) :
    T.OuterPathsShortest :=
  T.outerPathsShortest_of_span (hT.affineSpan_shortestPathVectors_eq_unitFlows hδ hd)

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect

open Real Set

namespace TerminalRefinement

theorem strictConcaveOn_chord {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConcaveOn ℝ (Icc 0 (2 * π)) (chord ρ) := by
  have half_mem {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) : x / 2 ∈ Icc 0 π :=
    ⟨div_nonneg hx.1 zero_le_two, by linarith only [hx.2]⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := strictConcaveOn_sin_Icc.2 (half_mem hx) (half_mem hy)
    (fun he => hxy (by linarith only [he])) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold chord
  rw [show (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2) by ring]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h (mul_pos two_pos hρ))

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

namespace BoundaryRun

variable {ρ g : ℝ} {n m : ℕ} {α : Fin n → ℝ}

def maxChordSum (ρ g : ℝ) (n : ℕ) : ℝ := n * chord ρ (g / n)

theorem equal_subdivision (ρ : ℝ) (hg : 0 < g) (hn : 0 < n) :
    0 < g / n ∧ (∑ _ : Fin n, g / n) = g ∧
      (∑ _ : Fin n, chord ρ (g / n)) = maxChordSum ρ g n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨div_pos hg hn', ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne']
  · simp [maxChordSum]

theorem sum_chord_optimal (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) (hn : 0 < n)
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = g) :
    (∑ i, chord ρ (α i)) ≤ maxChordSum ρ g n ∧
      ((∑ i, chord ρ (α i)) = maxChordSum ρ g n ↔ ∀ i, α i = g / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn.ne']
  have hm : ∑ i, (n : ℝ)⁻¹ • α i = g / n := by
    rw [← Finset.smul_sum, hs, smul_eq_mul, inv_mul_eq_div]
  have hmem (i) (_ : i ∈ Finset.univ) : α i ∈ Icc 0 (2 * π) := by
    have hi := Finset.single_le_sum (f := α) (fun j _ => (hα j).le) (Finset.mem_univ i)
    exact ⟨(hα i).le, hi.trans (hs.le.trans hg.2.le)⟩
  have hc := strictConcaveOn_chord hρ
  have hj := hc.concaveOn.le_map_sum (fun _ _ => (inv_pos.mpr hn').le) hw hmem
  have he := hc.map_sum_eq_iff (fun _ _ => inv_pos.mpr hn') hw hmem
  rw [hm, ← Finset.smul_sum, smul_eq_mul, inv_mul_le_iff₀ hn'] at hj
  rw [hm, ← Finset.smul_sum, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hn'.ne'] at he
  exact ⟨hj, by simpa only [maxChordSum, Finset.mem_univ, forall_true_left] using he⟩

theorem strictMonoOn_maxChordSum (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) :
    StrictMonoOn (maxChordSum ρ g) (Ioi 0) := by
  have hgap {k : ℕ} (hk : 0 < k) : g / k ∈ Ioo 0 (2 * π) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_of_lt hk
    exact ⟨div_pos hg.1 (zero_lt_one.trans_le hk'), (div_le_self hg.1.le hk').trans_lt hg.2⟩
  intro n hn m hm hnm
  have hlt : g / m < g / n :=
    div_lt_div_of_pos_left hg.1 (by exact_mod_cast (show 0 < n from hn)) (by exact_mod_cast hnm)
  have h := (strictConcaveOn_chord hρ).secant_strict_mono
    (left_mem_Icc.mpr (mul_pos two_pos pi_pos).le)
    (Ioo_subset_Icc_self (hgap hm)) (Ioo_subset_Icc_self (hgap hn))
    (hgap hm).1.ne' (hgap hn).1.ne' hlt
  have hz : chord ρ 0 = 0 := by simp [chord]
  simp only [hz, sub_zero, div_div_eq_mul_div, div_lt_div_iff_of_pos_right hg.1] at h
  rw [mul_comm _ (n : ℝ), mul_comm _ (m : ℝ)] at h
  exact h

theorem sum_chord_lt_maxChordSum_iff (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π))
    (hn : 0 < n) (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = g) (hnm : n ≤ m) :
    (∑ i, chord ρ (α i)) < maxChordSum ρ g m ↔ n < m ∨ ∃ i j, α i ≠ α j := by
  obtain ⟨hle, heq⟩ := sum_chord_optimal hρ hg hn hα hs
  rcases hnm.eq_or_lt with rfl | hlt
  · rw [hle.lt_iff_ne, Ne, heq, lt_self_iff_false, false_or]
    constructor
    · contrapose!
      intro h i
      have hi : (n : ℝ) * α i = g := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_congr rfl (fun j _ => h i j)).trans hs
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm, hi]
    · rintro ⟨i, j, hij⟩ h
      exact hij ((h i).trans (h j).symm)
  · exact iff_of_true (hle.trans_lt (strictMonoOn_maxChordSum hρ hg hn (hn.trans hlt) hlt))
      (Or.inl hlt)

theorem sum_chord_reserved (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) (hn : 0 < n)
    (hα : ∀ i, 0 < α i) (hs : ∑ i, α i = g) (M : ℕ) :
    (∑ i, chord ρ (α i)) ≤ maxChordSum ρ g (max M n) ∧
      ((∑ i, chord ρ (α i)) = maxChordSum ρ g (max M n) ↔
        M ≤ n ∧ ∀ i, α i = g / n) := by
  rcases le_or_gt M n with h | h
  · rw [max_eq_right h, and_iff_right h]
    exact sum_chord_optimal hρ hg hn hα hs
  · have hlt := (sum_chord_lt_maxChordSum_iff hρ hg hn hα hs h.le).mpr (.inl h)
    rw [max_eq_left h.le]
    exact ⟨hlt.le, iff_of_false hlt.ne (fun he => h.not_ge he.1)⟩

end BoundaryRun

namespace AuxiliaryCell

open BoundaryRun

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def lowerGap (x : Fin C.lowerSteps) : ℝ := gap C.θ (C.lower x.castSucc)

def upperGap (y : Fin C.upperSteps) : ℝ := gap C.θ (C.upper y.succ)

theorem lowerGap_pos (x : Fin C.lowerSteps) : 0 < C.lowerGap x :=
  (C.ordered.gap_mem _).1

theorem upperGap_pos (y : Fin C.upperSteps) : 0 < C.upperGap y :=
  (C.ordered.gap_mem _).1

private theorem sum_runGap_mem {m : ℕ} (hm : 0 < m) (f : Fin m → C.Vertex)
    (hf : Function.Injective f) {k : C.Vertex} (hk : k ∉ range f) :
    (∑ i, gap C.θ (f i)) ∈ Ioo 0 (2 * π) := by
  refine ⟨Finset.sum_pos (fun i _ => (C.ordered.gap_mem (f i)).1)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩, ?_⟩
  let e : Fin m ↪ C.Vertex := ⟨f, hf⟩
  have hout : k ∉ Finset.univ.map e := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact hk ⟨i, hi⟩
  rw [← sum_gap C.θ]
  exact (Finset.sum_map Finset.univ e (gap C.θ)).symm.trans_lt
    (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k) hout
      (C.ordered.gap_mem k).1 (fun j _ _ => (C.ordered.gap_mem j).1.le))

theorem sum_lowerGap_mem (h : 0 < C.lowerSteps) :
    (∑ x, C.lowerGap x) ∈ Ioo 0 (2 * π) := by
  apply C.sum_runGap_mem h (forwardSide C.lowerStart C.exit) _ (k := C.exit)
  · exact fun he => ((mem_range_forwardSide _ _ _).mp he).2 rfl
  · exact C.lower_injective.comp (Fin.castSucc_injective _)

theorem sum_upperGap_mem (h : 0 < C.upperSteps) :
    (∑ y, C.upperGap y) ∈ Ioo 0 (2 * π) := by
  apply C.sum_runGap_mem h (backwardSide C.entry C.upperEnd) _ (k := C.entry)
  · exact fun he => ((mem_range_backwardSide _ _ _).mp he).2 rfl
  · exact C.upper_injective.comp (Fin.succ_injective _)

theorem dist_lowerPoint (x : Fin C.lowerSteps) :
    dist (C.lowerPoint x.castSucc) (C.lowerPoint x.succ) = chord C.radius (C.lowerGap x) := by
  rw [lowerPoint, lowerPoint, C.lower_step]
  exact C.ordered.dist_eq_chord C.center C.radius_pos _

theorem dist_upperPoint (y : Fin C.upperSteps) :
    dist (C.upperPoint y.castSucc) (C.upperPoint y.succ) = chord C.radius (C.upperGap y) := by
  rw [_root_.dist_comm, upperPoint, upperPoint, ← C.upper_step]
  exact C.ordered.dist_eq_chord C.center C.radius_pos _

end AuxiliaryCell

namespace AuxiliaryDevelopment

open BoundaryRun

variable {n : ℕ} (D : AuxiliaryDevelopment n) (i : Fin (n + 1))

theorem lowerRunLength_eq_sum_chord :
    D.boundary.lowerRunLength D.develop i =
      ∑ x, chord (D.cell i).radius ((D.cell i).lowerGap x) := by
  unfold BoundaryLists.lowerRunLength
  exact Finset.sum_congr rfl fun x _ => by
    rw [D.develop_lower, D.develop_lower, AuxiliaryCell.dist_lowerPoint]

theorem upperRunLength_eq_sum_chord :
    D.boundary.upperRunLength D.develop i =
      ∑ y, chord (D.cell i).radius ((D.cell i).upperGap y) := by
  unfold BoundaryLists.upperRunLength
  exact Finset.sum_congr rfl fun y _ => by
    rw [D.develop_upper, D.develop_upper, AuxiliaryCell.dist_upperPoint]

theorem lowerRunLength_reserved (h : 0 < (D.cell i).lowerSteps) (M : ℕ) :
    let C := D.cell i
    let g := ∑ x, C.lowerGap x
    let L := maxChordSum C.radius g (max M C.lowerSteps)
    D.boundary.lowerRunLength D.develop i ≤ L ∧
      (D.boundary.lowerRunLength D.develop i = L ↔
        M ≤ C.lowerSteps ∧ ∀ x, C.lowerGap x = g / C.lowerSteps) := by
  rw [D.lowerRunLength_eq_sum_chord]
  exact sum_chord_reserved (D.cell i).radius_pos ((D.cell i).sum_lowerGap_mem h) h
    (D.cell i).lowerGap_pos rfl M

theorem upperRunLength_reserved (h : 0 < (D.cell i).upperSteps) (M : ℕ) :
    let C := D.cell i
    let g := ∑ y, C.upperGap y
    let L := maxChordSum C.radius g (max M C.upperSteps)
    D.boundary.upperRunLength D.develop i ≤ L ∧
      (D.boundary.upperRunLength D.develop i = L ↔
        M ≤ C.upperSteps ∧ ∀ y, C.upperGap y = g / C.upperSteps) := by
  rw [D.upperRunLength_eq_sum_chord]
  exact sum_chord_reserved (D.cell i).radius_pos ((D.cell i).sum_upperGap_mem h) h
    (D.cell i).upperGap_pos rfl M

end AuxiliaryDevelopment

end SaturatedPrice

end DelaunayDirect

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryCell

open Real Set TerminalRefinement

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def entryGap : ℝ := a.elim 0 (fun _ => gap C.θ C.entry)

def exitGap : ℝ := b.elim 0 (fun _ => gap C.θ C.exit)

theorem entryGap_nonneg : 0 ≤ C.entryGap := by
  cases a
  · exact le_rfl
  · exact (C.ordered.gap_mem C.entry).1.le

theorem exitGap_nonneg : 0 ≤ C.exitGap := by
  cases b
  · exact le_rfl
  · exact (C.ordered.gap_mem C.exit).1.le

@[simp] theorem entryGap_eq_zero_iff : C.entryGap = 0 ↔ a = none := by
  cases a
  · exact iff_of_true rfl rfl
  · exact iff_of_false (C.ordered.gap_mem C.entry).1.ne' (by simp)

@[simp] theorem exitGap_eq_zero_iff : C.exitGap = 0 ↔ b = none := by
  cases b
  · exact iff_of_true rfl rfl
  · exact iff_of_false (C.ordered.gap_mem C.exit).1.ne' (by simp)

theorem sum_sides {α : Type*} [AddCommMonoid α] (w : C.Vertex → α) :
    (∑ x : Fin C.lowerSteps, w (C.lower x.castSucc)) +
      (∑ y : Fin C.upperSteps, w (C.upper y.succ)) +
      (a.elim 0 (fun _ => w C.entry) + b.elim 0 (fun _ => w C.exit)) = ∑ k, w k := by
  let e : C.Step ↪ C.Vertex := ⟨C.sideStart, C.sideStart_injective⟩
  have hc : (Finset.univ.map e)ᶜ =
      a.elim ∅ (fun _ => {C.entry}) ∪ b.elim ∅ (fun _ => {C.exit}) := by
    ext k
    have hk : k ∈ Finset.univ.map e ↔ k ∈ range C.sideStart := by
      simp [e, Set.mem_range]
    rw [Finset.mem_compl, hk, C.mem_range_sideStart]
    cases a <;> cases b <;> simp
    exact or_iff_not_imp_left.symm
  have hs : (∑ k ∈ (Finset.univ.map e)ᶜ, w k) =
      a.elim 0 (fun _ => w C.entry) + b.elim 0 (fun _ => w C.exit) := by
    rw [hc]
    cases a <;> cases b <;> simp [C.entry_ne_exit]
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e) w, hs, Finset.sum_map,
    Fintype.sum_sum_type]
  rfl

theorem runGaps_total :
    (∑ x, C.lowerGap x) + C.exitGap + (∑ y, C.upperGap y) + C.entryGap = 2 * π := by
  rw [← sum_gap C.θ, ← C.sum_sides]
  unfold lowerGap upperGap entryGap exitGap
  ac_rfl

private theorem sum_mem_Ico {n : ℕ} {g : Fin n → ℝ}
    (h : 0 < n → (∑ i, g i) ∈ Ioo 0 (2 * π)) :
    (∑ i, g i) ∈ Ico 0 (2 * π) := by
  cases n with
  | zero => simpa using mul_pos two_pos pi_pos
  | succ n => exact Ioo_subset_Ico_self (h n.succ_pos)

theorem sum_lowerGap_mem_Ico : (∑ x, C.lowerGap x) ∈ Ico 0 (2 * π) :=
  sum_mem_Ico C.sum_lowerGap_mem

theorem sum_upperGap_mem_Ico : (∑ y, C.upperGap y) ∈ Ico 0 (2 * π) :=
  sum_mem_Ico C.sum_upperGap_mem

def lowerLift (t : ℝ) (i : Fin (C.lowerSteps + 1)) : ℝ :=
  t + Fin.partialSum C.lowerGap i

def upperLift (t : ℝ) (j : Fin (C.upperSteps + 1)) : ℝ :=
  t - Fin.partialSum C.upperGap j

@[simp] theorem lowerLift_zero (t : ℝ) : C.lowerLift t 0 = t := by
  rw [lowerLift, Fin.partialSum_zero, add_zero]

@[simp] theorem upperLift_zero (t : ℝ) : C.upperLift t 0 = t := by
  rw [upperLift, Fin.partialSum_zero, sub_zero]

theorem lowerLift_succ (t : ℝ) (x : Fin C.lowerSteps) :
    C.lowerLift t x.succ = C.lowerLift t x.castSucc + C.lowerGap x := by
  rw [lowerLift, Fin.partialSum_succ, lowerLift, add_assoc]

theorem upperLift_succ (t : ℝ) (y : Fin C.upperSteps) :
    C.upperLift t y.succ = C.upperLift t y.castSucc - C.upperGap y := by
  rw [upperLift, Fin.partialSum_succ, upperLift, sub_sub]

theorem lowerLift_last (t : ℝ) :
    C.lowerLift t (Fin.last _) = t + ∑ x, C.lowerGap x := by
  rw [lowerLift, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]

theorem upperLift_last (t : ℝ) :
    C.upperLift t (Fin.last _) = t - ∑ y, C.upperGap y := by
  rw [upperLift, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]

variable {t : ℝ}

theorem circleMap_lowerStart :
    circleMap C.center C.radius (C.θ C.lowerStart) = a.elim 0 Separator.L := by
  rw [← C.lowerPoint_zero, lowerPoint, C.lower_zero, vertex]

theorem circleMap_upperStart :
    circleMap C.center C.radius (C.θ C.entry) = a.elim 0 Separator.U := by
  rw [← C.upperPoint_zero, upperPoint, C.upper_zero, vertex]

theorem circleMap_lowerLift (ht : circleMap C.center C.radius t = a.elim 0 Separator.L)
    (i : Fin (C.lowerSteps + 1)) :
    circleMap C.center C.radius (C.lowerLift t i) = C.lowerPoint i := by
  induction i using Fin.induction with
  | zero => rw [C.lowerLift_zero, ht, C.lowerPoint_zero]
  | succ x ih =>
    unfold lowerPoint at ih ⊢
    rw [C.lowerLift_succ, C.lower_step, ← sub_left_inj (a := C.center), ← C.rotate_gap,
      ← ih, circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul, one_mul, add_comm]
    rfl

private theorem circleMap_sub_gap (k : C.Vertex)
    (ht : circleMap C.center C.radius t = C.vertex (k + 1)) :
    circleMap C.center C.radius (t - gap C.θ k) = C.vertex k := by
  rw [← sub_left_inj (a := C.center), ← C.rotate_complement_gap k, ← ht,
    circleMap_sub_center, circleMap_sub_center, circleMap_zero_mul, one_mul,
    sub_add_eq_add_sub, add_comm (2 * π), add_sub_right_comm, periodic_circleMap]

theorem circleMap_upperLift (ht : circleMap C.center C.radius t = a.elim 0 Separator.U)
    (j : Fin (C.upperSteps + 1)) :
    circleMap C.center C.radius (C.upperLift t j) = C.upperPoint j := by
  induction j using Fin.induction with
  | zero => rw [C.upperLift_zero, ht, C.upperPoint_zero]
  | succ y ih =>
    rw [C.upperLift_succ]
    apply C.circleMap_sub_gap (C.upper y.succ)
    rw [C.upper_step]
    exact ih

theorem circleMap_lowerExit (ht : circleMap C.center C.radius t = a.elim 0 Separator.L) :
    circleMap C.center C.radius (t + ∑ x, C.lowerGap x) = b.elim 1 Separator.L := by
  rw [← C.lowerLift_last, C.circleMap_lowerLift ht, C.lowerPoint_last]

theorem circleMap_upperExit (ht : circleMap C.center C.radius t = a.elim 0 Separator.U) :
    circleMap C.center C.radius (t - ∑ y, C.upperGap y) = b.elim 1 Separator.U := by
  rw [← C.upperLift_last, C.circleMap_upperLift ht, C.upperPoint_last]

theorem circleMap_upperEntry (ht : circleMap C.center C.radius t = a.elim 0 Separator.L) :
    circleMap C.center C.radius (t + 2 * π - C.entryGap) = a.elim 0 Separator.U := by
  rw [← C.lowerPoint_zero, lowerPoint, C.lower_zero] at ht
  rw [← C.circleMap_upperStart]
  cases a with
  | none =>
    rw [entryGap, Option.elim_none, sub_zero, periodic_circleMap]
    exact ht
  | some d =>
    rw [add_sub_right_comm, periodic_circleMap]
    exact C.circleMap_sub_gap C.entry ht

private theorem abs_sub_lt_turn {g h : ℝ} (hg : g ∈ Ico 0 (2 * π)) (hh : h ∈ Ico 0 (2 * π)) :
    |g - h| < 2 * π :=
  abs_sub_lt_iff.mpr ⟨(sub_le_self _ hh.1).trans_lt hg.2, (sub_le_self _ hg.1).trans_lt hh.2⟩

theorem circleMap_add_eq_lowerExit_iff (ht : circleMap C.center C.radius t = a.elim 0 Separator.L)
    {g : ℝ} (hg : g ∈ Ico 0 (2 * π)) :
    circleMap C.center C.radius (t + g) = b.elim 1 Separator.L ↔ g = ∑ x, C.lowerGap x := by
  rw [← C.circleMap_lowerExit ht]
  refine ⟨fun h => add_left_cancel (eq_of_circleMap_eq C.radius_pos.ne' ?_ h), fun h => by rw [h]⟩
  rw [add_sub_add_left_eq_sub]
  exact abs_sub_lt_turn hg C.sum_lowerGap_mem_Ico

theorem circleMap_sub_eq_upperExit_iff (ht : circleMap C.center C.radius t = a.elim 0 Separator.U)
    {g : ℝ} (hg : g ∈ Ico 0 (2 * π)) :
    circleMap C.center C.radius (t - g) = b.elim 1 Separator.U ↔ g = ∑ y, C.upperGap y := by
  rw [← C.circleMap_upperExit ht]
  refine ⟨fun h => sub_right_inj.mp (eq_of_circleMap_eq C.radius_pos.ne' ?_ h), fun h => by rw [h]⟩
  rw [sub_sub_sub_cancel_left]
  exact abs_sub_lt_turn C.sum_upperGap_mem_Ico hg

@[simp] theorem sum_lowerGap_eq_zero_iff : (∑ x, C.lowerGap x) = 0 ↔ C.lowerSteps = 0 := by
  rw [eq_comm, ← C.circleMap_add_eq_lowerExit_iff C.circleMap_lowerStart
    (left_mem_Ico.mpr (mul_pos two_pos pi_pos)), add_zero, C.circleMap_lowerStart,
    C.lowerSteps_eq_zero_iff]

@[simp] theorem sum_upperGap_eq_zero_iff : (∑ y, C.upperGap y) = 0 ↔ C.upperSteps = 0 := by
  rw [eq_comm, ← C.circleMap_sub_eq_upperExit_iff C.circleMap_upperStart
    (left_mem_Ico.mpr (mul_pos two_pos pi_pos)), sub_zero, C.circleMap_upperStart,
    C.upperSteps_eq_zero_iff]

end DelaunayDirect.SaturatedPrice.AuxiliaryCell

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryCell

open Real TerminalRefinement BoundaryRun
open scoped Fin.NatCast

variable {a b : Option Separator}

structure RunSubdivision (C : AuxiliaryCell a b) where
  l : ℕ
  u : ℕ
  lowerGap : Fin l → ℝ
  upperGap : Fin u → ℝ
  lower_pos : ∀ x, 0 < lowerGap x
  upper_pos : ∀ y, 0 < upperGap y
  lower_sum : ∑ x, lowerGap x = ∑ x, C.lowerGap x
  upper_sum : ∑ y, upperGap y = ∑ y, C.upperGap y
  size : 3 ≤ l + u + separatorCount a b

namespace RunSubdivision

variable {C : AuxiliaryCell a b} (P : C.RunSubdivision)

def n : ℕ := P.l + P.u + separatorCount a b - 1

theorem n_add_one : P.n + 1 = P.l + b.isSome.toNat + P.u + a.isSome.toNat := by
  have := P.size
  unfold n separatorCount at *
  omega

theorem three_le_size : 3 ≤ P.n + 1 := by
  have := P.size
  unfold n
  omega

abbrev Vertex := Fin (P.n + 1)

abbrev Step := ((Fin P.l ⊕ Fin b.isSome.toNat) ⊕ Fin P.u) ⊕ Fin a.isSome.toNat

def sideStart : P.Step ≃ P.Vertex :=
  ((Equiv.sumCongr ((Equiv.sumCongr finSumFinEquiv Fin.revPerm).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr P.n_add_one.symm)

def stepGap : P.Step → ℝ :=
  Sum.elim (Sum.elim (Sum.elim P.lowerGap (fun _ => C.exitGap)) P.upperGap)
    (fun _ => C.entryGap)

def gaps (k : P.Vertex) : ℝ := P.stepGap (P.sideStart.symm k)

@[simp] theorem gaps_sideStart (s : P.Step) : P.gaps (P.sideStart s) = P.stepGap s := by
  rw [gaps, Equiv.symm_apply_apply]

theorem gaps_pos (k : P.Vertex) : 0 < P.gaps k := by
  obtain ⟨s, rfl⟩ := P.sideStart.surjective k
  rw [P.gaps_sideStart]
  rcases s with ((x | i) | y) | j
  · exact P.lower_pos x
  · cases b with
    | none => exact Fin.elim0 i
    | some _ => exact (C.ordered.gap_mem C.exit).1
  · exact P.upper_pos y
  · cases a with
    | none => exact Fin.elim0 j
    | some _ => exact (C.ordered.gap_mem C.entry).1

theorem sum_gaps : ∑ k, P.gaps k = 2 * π := by
  rw [← Equiv.sum_comp P.sideStart P.gaps]
  simp only [P.gaps_sideStart, Fintype.sum_sum_type, stepGap, Sum.elim_inl, Sum.elim_inr,
    P.lower_sum, P.upper_sum]
  have he : ∑ _ : Fin a.isSome.toNat, C.entryGap = C.entryGap := by
    cases a <;> simp [entryGap]
  have hf : ∑ _ : Fin b.isSome.toNat, C.exitGap = C.exitGap := by
    cases b <;> simp [exitGap]
  rw [he, hf, C.runGaps_total]

def θ : P.Vertex → ℝ := anglesOfGaps (C.θ C.lowerStart) P.gaps

theorem ordered : Ordered P.θ :=
  anglesOfGaps_ordered _ _ P.gaps_pos P.sum_gaps

@[simp] theorem θ_zero : P.θ 0 = C.θ C.lowerStart := anglesOfGaps_zero _ _

theorem gap_θ (k : P.Vertex) : gap P.θ k = P.gaps k :=
  gap_anglesOfGaps _ _ P.sum_gaps k

def lower (x : Fin (P.l + 1)) : P.Vertex := x.val

def upperOffset (y : Fin (P.u + 1)) : ℕ := P.l + b.isSome.toNat + y.rev.val

def upper (y : Fin (P.u + 1)) : P.Vertex := P.upperOffset y

def entry : P.Vertex := P.upper 0

def exit : P.Vertex := P.lower (Fin.last _)

theorem upperOffset_step (y : Fin P.u) :
    P.upperOffset y.succ + 1 = P.upperOffset y.castSucc := by
  simp only [upperOffset, Fin.rev_succ, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc,
    Nat.add_assoc]

theorem upperOffset_succ_lt (y : Fin P.u) : P.upperOffset y.succ < P.n + 1 := by
  rw [upperOffset, Fin.rev_succ, Fin.val_castSucc, P.n_add_one]
  have := y.rev.isLt
  omega

theorem upper_eq_sub (y : Fin (P.u + 1)) : P.upper y = P.entry - (y.val : P.Vertex) := by
  rw [eq_sub_iff_add_eq, entry, upper, upper, ← Nat.cast_add, upperOffset, upperOffset,
    Nat.add_assoc, Fin.rev_add_cast, Fin.rev_zero, Fin.val_last]

theorem sideStart_lower (x : Fin P.l) :
    P.sideStart (.inl (.inl (.inl x))) = P.lower x.castSucc :=
  (Fin.cast_val_eq_self (P.sideStart (.inl (.inl (.inl x))))).symm

theorem sideStart_upper (y : Fin P.u) :
    P.sideStart (.inl (.inr y)) = P.upper y.succ := by
  rw [upper, upperOffset, Fin.rev_succ]
  exact (Fin.cast_val_eq_self (P.sideStart (.inl (.inr y)))).symm

theorem gap_lower (x : Fin P.l) : gap P.θ (P.lower x.castSucc) = P.lowerGap x := by
  rw [P.gap_θ, ← P.sideStart_lower, P.gaps_sideStart]
  rfl

theorem gap_upper (y : Fin P.u) : gap P.θ (P.upper y.succ) = P.upperGap y := by
  rw [P.gap_θ, ← P.sideStart_upper, P.gaps_sideStart]
  rfl

theorem entry_eq_last (ha : a ≠ none) : P.entry = Fin.last _ := by
  have hs := P.n_add_one
  rw [Option.isSome_iff_ne_none.mpr ha, Bool.toNat_true] at hs
  rw [entry, upper, upperOffset, Fin.rev_zero, Fin.val_last, ← Nat.succ.inj hs]
  exact Fin.cast_val_eq_self (Fin.last _)

theorem entry_eq_zero (ha : a = none) : P.entry = 0 := by
  subst a
  have hs : P.n + 1 = P.l + b.isSome.toNat + P.u := P.n_add_one
  rw [entry, upper, upperOffset, Fin.rev_zero, Fin.val_last, ← hs, Fin.natCast_self]

theorem lowerStart_eq_zero : a.elim P.entry (fun _ => P.entry + 1) = 0 := by
  cases a with
  | none => exact P.entry_eq_zero rfl
  | some _ => rw [Option.elim_some, P.entry_eq_last (by simp), Fin.last_add_one]

theorem upper_last : P.upper (Fin.last _) = b.elim P.exit (fun _ => P.exit + 1) := by
  cases b <;> simp [upper, upperOffset, exit, lower]

private theorem separator_index {d : Option Separator} (i : Fin d.isSome.toNat) : i.val = 0 :=
  Nat.lt_one_iff.mp (i.isLt.trans_le (by cases d <;> simp))

theorem sideStart_entry (i : Fin a.isSome.toNat) : P.sideStart (.inr i) = P.entry := by
  rw [entry, upper, upperOffset, Fin.rev_zero, Fin.val_last]
  refine (Fin.cast_val_eq_self (P.sideStart (.inr i))).symm.trans ?_
  change (↑(P.l + b.isSome.toNat + P.u + i.val) : P.Vertex) = _
  rw [separator_index i, Nat.add_zero (P.l + b.isSome.toNat + P.u)]

theorem sideStart_exit (i : Fin b.isSome.toNat) :
    P.sideStart (.inl (.inl (.inr i))) = P.exit := by
  refine (Fin.cast_val_eq_self (P.sideStart (.inl (.inl (.inr i))))).symm.trans ?_
  change (↑(P.l + i.val) : P.Vertex) = _
  rw [separator_index i, Nat.add_zero P.l]
  rfl

theorem gap_entry (ha : a ≠ none) : gap P.θ P.entry = gap C.θ C.entry := by
  obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.mp ha
  rw [P.gap_θ, ← P.sideStart_entry (0 : Fin 1), P.gaps_sideStart]
  rfl

theorem gap_exit (hb : b ≠ none) : gap P.θ P.exit = gap C.θ C.exit := by
  obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.mp hb
  rw [P.gap_θ, ← P.sideStart_exit (0 : Fin 1), P.gaps_sideStart]
  rfl

private theorem sum_eq_zero_iff {m : ℕ} {f : Fin m → ℝ} (hp : ∀ i, 0 < f i) :
    (∑ i, f i) = 0 ↔ m = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    exact iff_of_false (Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty).ne' (by omega)

theorem lower_empty_iff : P.l = 0 ↔ C.lowerSteps = 0 := by
  rw [← sum_eq_zero_iff P.lower_pos, P.lower_sum, C.sum_lowerGap_eq_zero_iff]

theorem upper_empty_iff : P.u = 0 ↔ C.upperSteps = 0 := by
  rw [← sum_eq_zero_iff P.upper_pos, P.upper_sum, C.sum_upperGap_eq_zero_iff]

theorem counts_lt : P.l < P.n + 1 ∧ P.u < P.n + 1 := by
  rw [P.n_add_one]
  cases b with
  | some _ =>
    simp only [Option.isSome_some, Bool.toNat_true]
    omega
  | none =>
    obtain ⟨hl, hu⟩ := C.terminal_steps_pos (.inr rfl)
    have := mt P.lower_empty_iff.mp hl.ne'
    have := mt P.upper_empty_iff.mp hu.ne'
    omega

theorem steps_lower : steps 0 P.exit = P.l := by
  rw [steps, sub_zero, exit, lower, Fin.val_last, Fin.val_cast_of_lt P.counts_lt.1]

theorem steps_upper : steps (P.upper (Fin.last _)) P.entry = P.u := by
  rw [steps, P.upper_eq_sub, sub_sub_cancel, Fin.val_last, Fin.val_cast_of_lt P.counts_lt.2]

def lift (k : ℕ) : ℝ :=
  if k = P.n + 1 then C.θ C.lowerStart + 2 * π else P.θ k

theorem lift_step {k : ℕ} (hk : k < P.n + 1) :
    P.lift (k + 1) = P.lift k + gap P.θ (k : P.Vertex) := by
  have h : (k : P.Vertex) = Fin.last _ ↔ k + 1 = P.n + 1 := by
    rw [Fin.ext_iff, Fin.val_cast_of_lt hk, Fin.val_last, Nat.succ_inj]
  rw [lift, lift, if_neg hk.ne, gap, add_sub_cancel, if_congr h rfl rfl,
    P.θ_zero, Nat.cast_add, Nat.cast_one]

theorem lift_lower (x : Fin (P.l + 1)) :
    P.lift x.val = C.θ C.lowerStart + Fin.partialSum P.lowerGap x := by
  induction x using Fin.induction with
  | zero => simp [lift]
  | succ x ih =>
    rw [Fin.val_succ, P.lift_step (x.isLt.trans P.counts_lt.1), Fin.partialSum_succ, ← add_assoc]
    exact congrArg₂ (· + ·) ih (P.gap_lower x)

theorem lift_upper_zero :
    P.lift (P.upperOffset 0) = C.θ C.lowerStart + 2 * π - C.entryGap := by
  have h : P.upperOffset 0 + a.isSome.toNat = P.n + 1 := by
    rw [upperOffset, Fin.rev_zero, Fin.val_last, P.n_add_one]
  cases a with
  | none =>
    change P.upperOffset 0 = P.n + 1 at h
    rw [h, lift, if_pos rfl, entryGap, Option.elim_none, sub_zero]
  | some d =>
    change P.upperOffset 0 + 1 = P.n + 1 at h
    have hs := P.lift_step (show P.upperOffset 0 < P.n + 1 by omega)
    change P.lift (P.upperOffset 0 + 1) = P.lift (P.upperOffset 0) + gap P.θ P.entry at hs
    rw [h, P.gap_entry (by simp)] at hs
    exact eq_sub_of_add_eq (hs.symm.trans (if_pos rfl))

theorem lift_upper (y : Fin (P.u + 1)) :
    P.lift (P.upperOffset y) =
      C.θ C.lowerStart + 2 * π - C.entryGap - Fin.partialSum P.upperGap y := by
  induction y using Fin.induction with
  | zero => rw [P.lift_upper_zero, Fin.partialSum_zero, sub_zero]
  | succ y ih =>
    have hs := P.lift_step (P.upperOffset_succ_lt y)
    rw [P.upperOffset_step, ih] at hs
    rw [Fin.partialSum_succ, ← sub_sub]
    exact eq_sub_of_add_eq ((congrArg (P.lift (P.upperOffset y.succ) + ·)
      (P.gap_upper y).symm).trans hs.symm)

def vertex (k : P.Vertex) : ℂ := circleMap C.center C.radius (P.θ k)

theorem vertex_cast (k : ℕ) : P.vertex k = circleMap C.center C.radius (P.lift k) := by
  rw [vertex, lift]
  split
  · subst k
    rw [Fin.natCast_self, P.θ_zero, periodic_circleMap]
  · rfl

theorem vertex_lower (x : Fin (P.l + 1)) :
    P.vertex (P.lower x) =
      circleMap C.center C.radius (C.θ C.lowerStart + Fin.partialSum P.lowerGap x) := by
  rw [lower, P.vertex_cast, P.lift_lower]

theorem vertex_upper (y : Fin (P.u + 1)) :
    P.vertex (P.upper y) = circleMap C.center C.radius
      (C.θ C.lowerStart + 2 * π - C.entryGap - Fin.partialSum P.upperGap y) := by
  rw [upper, P.vertex_cast, P.lift_upper]

theorem vertex_zero : P.vertex 0 = a.elim 0 Separator.L := by
  rw [vertex, P.θ_zero, C.circleMap_lowerStart]

theorem vertex_entry : P.vertex P.entry = a.elim 0 Separator.U := by
  rw [entry, P.vertex_upper, Fin.partialSum_zero, sub_zero]
  exact C.circleMap_upperEntry C.circleMap_lowerStart

theorem vertex_exit : P.vertex P.exit = b.elim 1 Separator.L := by
  rw [exit, P.vertex_lower, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, P.lower_sum]
  exact C.circleMap_lowerExit C.circleMap_lowerStart

theorem vertex_upper_last : P.vertex (P.upper (Fin.last _)) = b.elim 1 Separator.U := by
  rw [P.vertex_upper, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    Fin.sum_ofFn, P.upper_sum]
  exact C.circleMap_upperExit (C.circleMap_upperEntry C.circleMap_lowerStart)

end RunSubdivision

end DelaunayDirect.SaturatedPrice.AuxiliaryCell

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.AuxiliaryCell.RunSubdivision

open Real Set TerminalRefinement BoundaryRun
open scoped Fin.NatCast

variable {a b : Option Separator} {C : AuxiliaryCell a b} (P : C.RunSubdivision)

theorem entryAt : a.elim (P.vertex P.entry = 0)
    (fun d => d.IsSide C.center C.radius P.θ P.entry) := by
  cases a with
  | none => exact P.vertex_entry
  | some d =>
    exact Sym2.eq_iff.mpr (.inr ⟨P.vertex_entry,
      (congrArg P.vertex P.lowerStart_eq_zero).trans P.vertex_zero⟩)

theorem exitAt : b.elim (P.vertex P.exit = 1)
    (fun d => d.IsSide C.center C.radius P.θ P.exit) := by
  cases b with
  | none => exact P.vertex_exit
  | some d =>
    exact Sym2.eq_iff.mpr (.inl ⟨P.vertex_exit,
      (congrArg P.vertex P.upper_last.symm).trans P.vertex_upper_last⟩)

def cell : AuxiliaryCell a b where
  n := P.n
  size := P.three_le_size
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  θ := P.θ
  ordered := P.ordered
  entry := P.entry
  exit := P.exit
  entryAt := P.entryAt
  exitAt := P.exitAt
  lt := C.lt

theorem oppositeAngle_cell_entry (ha : a ≠ none) :
    oppositeAngle P.cell.θ P.cell.entry = oppositeAngle C.θ C.entry :=
  congrArg (· / 2) (P.gap_entry ha)

theorem oppositeAngle_cell_exit (hb : b ≠ none) :
    oppositeAngle P.cell.θ P.cell.exit = oppositeAngle C.θ C.exit :=
  congrArg (· / 2) (P.gap_exit hb)

theorem cell_lowerSteps : P.cell.lowerSteps = P.l := by
  change steps (a.elim P.entry (fun _ => P.entry + 1)) P.exit = P.l
  rw [P.lowerStart_eq_zero, P.steps_lower]

theorem cell_upperSteps : P.cell.upperSteps = P.u := by
  change steps (b.elim P.exit (fun _ => P.exit + 1)) P.entry = P.u
  rw [← P.upper_last, P.steps_upper]

theorem cell_lower (x : Fin (P.l + 1)) :
    P.cell.lower (Fin.cast (congrArg Nat.succ P.cell_lowerSteps.symm) x) = P.lower x := by
  change a.elim P.entry (fun _ => P.entry + 1) + (x.val : P.Vertex) = P.lower x
  rw [P.lowerStart_eq_zero, zero_add]
  rfl

theorem cell_upper (y : Fin (P.u + 1)) :
    P.cell.upper (Fin.cast (congrArg Nat.succ P.cell_upperSteps.symm) y) = P.upper y :=
  (P.upper_eq_sub y).symm

theorem cell_lowerGap (x : Fin P.l) :
    P.cell.lowerGap (Fin.cast P.cell_lowerSteps.symm x) = P.lowerGap x :=
  (congrArg (gap P.θ) (P.cell_lower x.castSucc)).trans (P.gap_lower x)

theorem cell_upperGap (y : Fin P.u) :
    P.cell.upperGap (Fin.cast P.cell_upperSteps.symm y) = P.upperGap y :=
  (congrArg (gap P.θ) (P.cell_upper y.succ)).trans (P.gap_upper y)

theorem sum_chord_cell_lowerGap :
    (∑ x, chord P.cell.radius (P.cell.lowerGap x)) = ∑ x, chord C.radius (P.lowerGap x) := by
  rw [← Equiv.sum_comp (finCongr P.cell_lowerSteps.symm)]
  exact Finset.sum_congr rfl fun x _ => congrArg (chord C.radius) (P.cell_lowerGap x)

theorem sum_chord_cell_upperGap :
    (∑ y, chord P.cell.radius (P.cell.upperGap y)) = ∑ y, chord C.radius (P.upperGap y) := by
  rw [← Equiv.sum_comp (finCongr P.cell_upperSteps.symm)]
  exact Finset.sum_congr rfl fun y _ => congrArg (chord C.radius) (P.cell_upperGap y)

end DelaunayDirect.SaturatedPrice.AuxiliaryCell.RunSubdivision

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open SimpleGraph

namespace BoundaryLists

open RunGluing

variable {n : ℕ} (B : BoundaryLists n)

def lowerRunVertex (i : Fin (n + 1)) (x : Fin (B.lowerSteps i + 1)) : B.Vertex :=
  B.lower (index B.lowerSteps i x)

def upperRunVertex (i : Fin (n + 1)) (x : Fin (B.upperSteps i + 1)) : B.Vertex :=
  B.upper (index B.upperSteps i x)

@[simp] theorem lowerRunVertex_zero (i : Fin (n + 1)) :
    B.lowerRunVertex i 0 = B.lowerCut i.castSucc := by
  rw [lowerRunVertex, index_zero, lowerCut]

@[simp] theorem lowerRunVertex_last (i : Fin (n + 1)) :
    B.lowerRunVertex i (Fin.last _) = B.lowerCut i.succ := by
  rw [lowerRunVertex, index_last, lowerCut]

@[simp] theorem upperRunVertex_zero (i : Fin (n + 1)) :
    B.upperRunVertex i 0 = B.upperCut i.castSucc := by
  rw [upperRunVertex, index_zero, upperCut]

@[simp] theorem upperRunVertex_last (i : Fin (n + 1)) :
    B.upperRunVertex i (Fin.last _) = B.upperCut i.succ := by
  rw [upperRunVertex, index_last, upperCut]

def lowerRunEdge (i : Fin (n + 1)) (x : Fin (B.lowerSteps i)) : Sym2 B.Vertex :=
  s(B.lowerRunVertex i x.castSucc, B.lowerRunVertex i x.succ)

def upperRunEdge (i : Fin (n + 1)) (x : Fin (B.upperSteps i)) : Sym2 B.Vertex :=
  s(B.upperRunVertex i x.castSucc, B.upperRunVertex i x.succ)

end BoundaryLists

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice.BoundaryLists

variable {n : ℕ} {B C : BoundaryLists n} {p : B.Vertex → ℂ} {q : C.Vertex → ℂ}

theorem exists_runLabel {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a b : ℝ} (hab : |a - b| ≤ ∑ i, w i) :
    ∃ f : Fin (k + 1) → ℝ, f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, |f i.castSucc - f i.succ| ≤ w i := by
  have hlast : Fin.partialSum w (Fin.last k) = ∑ i, w i := by
    rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), Fin.sum_ofFn]
  obtain ⟨ha, hb⟩ := abs_sub_le_iff.mp hab
  refine ⟨fun j => min (a + Fin.partialSum w j) (b + (∑ i, w i) - Fin.partialSum w j),
    ?_, ?_, fun i => ?_⟩
  all_goals dsimp only
  · rw [Fin.partialSum_zero, add_zero, sub_zero, min_eq_left (sub_le_iff_le_add'.mp ha)]
  · rw [hlast, add_sub_cancel_right, min_eq_right (sub_le_iff_le_add'.mp hb)]
  · rw [Fin.partialSum_succ]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_of_nonneg (hw i)]
    · rw [sub_sub_sub_cancel_left, add_sub_cancel_left, abs_of_nonneg (hw i)]

variable {h : B.Vertex → ℝ}

theorem SideAdmissible.neg (hh : B.SideAdmissible p h) : B.SideAdmissible p (-h) := by
  intro x y e
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hh e

theorem SideAdmissible.abs_sub_le_lowerRunLength (hh : B.SideAdmissible p h)
    (i : Fin (n + 1)) :
    |h (B.lowerCut i.castSucc) - h (B.lowerCut i.succ)| ≤ B.lowerRunLength p i := by
  refine abs_sub_le_iff.mpr ⟨?_, hh.sub_le_lowerRunLength i⟩
  simpa only [Pi.neg_apply, neg_sub_neg] using hh.neg.sub_le_lowerRunLength i

theorem SideAdmissible.abs_sub_le_upperRunLength (hh : B.SideAdmissible p h)
    (i : Fin (n + 1)) :
    |h (B.upperCut i.castSucc) - h (B.upperCut i.succ)| ≤ B.upperRunLength p i := by
  refine abs_sub_le_iff.mpr ⟨?_, hh.sub_le_upperRunLength i⟩
  simpa only [Pi.neg_apply, neg_sub_neg] using hh.neg.sub_le_upperRunLength i

theorem sideAdmissible_iff_runs (B : BoundaryLists n) (p : B.Vertex → ℂ) (h : B.Vertex → ℝ) :
    B.SideAdmissible p h ↔
      (∀ i (x : Fin (B.lowerSteps i)),
        |h (B.lowerRunVertex i x.castSucc) - h (B.lowerRunVertex i x.succ)| ≤
          B.edgeLength p (B.lowerRunEdge i x)) ∧
      (∀ i (y : Fin (B.upperSteps i)),
        |h (B.upperRunVertex i y.castSucc) - h (B.upperRunVertex i y.succ)| ≤
          B.edgeLength p (B.upperRunEdge i y)) ∧
      ∀ j, |h (B.joinLower j) - h (B.joinUpper j)| ≤ B.edgeLength p (B.joiningSide j) := by
  constructor
  · exact fun hh => ⟨fun i x => hh (B.adj_lower_run i x), fun i y => hh (B.adj_upper_run i y),
      fun j => hh (B.adj_join j)⟩
  · intro hs x y e
    let diff : Sym2 B.Vertex → ℝ :=
      Sym2.lift ⟨fun v w => |h v - h w|, fun _ _ => abs_sub_comm _ _⟩
    exact (B.forall_edges_iff (fun z => diff z ≤ B.edgeLength p z)).mpr hs
      s(x, y) ((B.adj_iff x y).mp e)

structure CutAdmissible (B : BoundaryLists n) (p : B.Vertex → ℂ)
    (l u : Fin (n + 2) → ℝ) : Prop where
  source : l 0 = u 0
  target : l (Fin.last _) = u (Fin.last _)
  lower : ∀ i : Fin (n + 1), |l i.castSucc - l i.succ| ≤ B.lowerRunLength p i
  upper : ∀ i : Fin (n + 1), |u i.castSucc - u i.succ| ≤ B.upperRunLength p i
  join : ∀ j : Fin n, |l j.castSucc.succ - u j.castSucc.succ| ≤ B.edgeLength p (B.joiningSide j)

theorem SideAdmissible.cutAdmissible (hh : B.SideAdmissible p h) :
    B.CutAdmissible p (h ∘ B.lowerCut) (h ∘ B.upperCut) :=
  ⟨by simp, by simp, hh.abs_sub_le_lowerRunLength, hh.abs_sub_le_upperRunLength,
    fun j => hh (B.adj_join j)⟩

variable {l u : Fin (n + 2) → ℝ}

theorem CutAdmissible.exists_extension (hc : B.CutAdmissible p l u) :
    ∃ f, B.SideAdmissible p f ∧ f ∘ B.lowerCut = l ∧ f ∘ B.upperCut = u := by
  choose L L₀ L₁ hL using fun i => exists_runLabel
    (fun x => B.edgeLength p (B.lowerRunEdge i x)) (fun _ => B.edgeLength_nonneg p _) (hc.lower i)
  choose U U₀ U₁ hU using fun i => exists_runLabel
    (fun y => B.edgeLength p (B.upperRunEdge i y)) (fun _ => B.edgeLength_nonneg p _) (hc.upper i)
  have glue := (B.compatible_runs_iff_existsUnique L U).mp
    ⟨fun i j hij => by rw [L₁, L₀, hij], fun i j hij => by rw [U₁, U₀, hij],
      by rw [L₀, U₀, Fin.castSucc_zero, hc.source], by rw [L₁, U₁, Fin.succ_last, hc.target]⟩
  obtain ⟨f, ⟨fl, fu⟩, _⟩ := glue
  change ∀ i x, f (B.lowerRunVertex i x) = L i x at fl
  change ∀ i y, f (B.upperRunVertex i y) = U i y at fu
  have hl : f ∘ B.lowerCut = l := by
    funext a
    cases a using Fin.cases with
    | zero => simpa only [Function.comp_apply, lowerRunVertex_zero, Fin.castSucc_zero]
        using (fl 0 0).trans (L₀ 0)
    | succ i => simpa only [Function.comp_apply, lowerRunVertex_last]
        using (fl i (Fin.last _)).trans (L₁ i)
  have hu : f ∘ B.upperCut = u := by
    funext a
    cases a using Fin.cases with
    | zero => simpa only [Function.comp_apply, upperRunVertex_zero, Fin.castSucc_zero]
        using (fu 0 0).trans (U₀ 0)
    | succ i => simpa only [Function.comp_apply, upperRunVertex_last]
        using (fu i (Fin.last _)).trans (U₁ i)
  refine ⟨f, (B.sideAdmissible_iff_runs p f).mpr ⟨?_, ?_, ?_⟩, hl, hu⟩
  · intro i x
    rw [fl, fl]
    exact hL i x
  · intro i y
    rw [fu, fu]
    exact hU i y
  · intro j
    rw [← hl, ← hu] at hc
    exact hc.join j

theorem terminalDistance_isGreatest_cutLabels (B : BoundaryLists n) (p : B.Vertex → ℂ) :
    IsGreatest {d | ∃ l u, B.CutAdmissible p l u ∧ l 0 = 0 ∧ l (Fin.last _) = d}
      (B.terminalDistance p) := by
  refine ⟨⟨_, _, (B.sourceLabel_admissible p).cutAdmissible, by simp, by simp⟩, ?_⟩
  rintro d ⟨l, u, hc, hs, ht⟩
  obtain ⟨f, hf, rfl, rfl⟩ := hc.exists_extension
  exact (B.terminalDistance_isGreatest p).2 ⟨f, hf, by simpa using hs, by simpa using ht⟩

theorem CutAdmissible.mono (hc : B.CutAdmissible p l u)
    (hl : B.lowerRunLength p ≤ C.lowerRunLength q)
    (hu : B.upperRunLength p ≤ C.upperRunLength q)
    (hj : ∀ j, B.edgeLength p (B.joiningSide j) ≤ C.edgeLength q (C.joiningSide j)) :
    C.CutAdmissible q l u :=
  ⟨hc.source, hc.target, fun i => (hc.lower i).trans (hl i),
    fun i => (hc.upper i).trans (hu i), fun j => (hc.join j).trans (hj j)⟩

theorem terminalDistance_le_of_lengths_le
    (hl : B.lowerRunLength p ≤ C.lowerRunLength q)
    (hu : B.upperRunLength p ≤ C.upperRunLength q)
    (hj : ∀ j, B.edgeLength p (B.joiningSide j) ≤ C.edgeLength q (C.joiningSide j)) :
    B.terminalDistance p ≤ C.terminalDistance q := by
  obtain ⟨l, u, hc, hs, ht⟩ := (B.terminalDistance_isGreatest_cutLabels p).1
  exact (C.terminalDistance_isGreatest_cutLabels q).2 ⟨l, u, hc.mono hl hu hj, hs, ht⟩

theorem terminalDistance_le_of_runLengths_le
    (hL : ∀ a, p (B.lowerCut a) = q (C.lowerCut a))
    (hU : ∀ a, p (B.upperCut a) = q (C.upperCut a))
    (hl : B.lowerRunLength p ≤ C.lowerRunLength q)
    (hu : B.upperRunLength p ≤ C.upperRunLength q) :
    B.terminalDistance p ≤ C.terminalDistance q := by
  refine terminalDistance_le_of_lengths_le hl hu fun j => ?_
  rw [joiningSide, joiningSide, edgeLength_mk, edgeLength_mk, joinLower, joinUpper, hL, hU]
  exact le_rfl

private theorem sum_dist_eq_of_points {k m : ℕ} {f : Fin (k + 1) → ℂ} {g : Fin (m + 1) → ℂ}
    (hfg : List.ofFn f = List.ofFn g) :
    ∑ i : Fin k, dist (f i.castSucc) (f i.succ) =
      ∑ j : Fin m, dist (g j.castSucc) (g j.succ) := by
  have hkm : k = m := by
    simpa only [List.length_ofFn, Nat.succ.injEq] using congrArg List.length hfg
  subst m
  rw [List.ofFn_injective hfg]

theorem lowerRunLength_eq_of_points {i : Fin (n + 1)}
    (hi : List.ofFn (p ∘ B.lowerRunVertex i) = List.ofFn (q ∘ C.lowerRunVertex i)) :
    B.lowerRunLength p i = C.lowerRunLength q i :=
  sum_dist_eq_of_points hi

theorem upperRunLength_eq_of_points {i : Fin (n + 1)}
    (hi : List.ofFn (p ∘ B.upperRunVertex i) = List.ofFn (q ∘ C.upperRunVertex i)) :
    B.upperRunLength p i = C.upperRunLength q i :=
  sum_dist_eq_of_points hi

end DelaunayDirect.SaturatedPrice.BoundaryLists

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set TerminalRefinement

variable {n M : ℕ}

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n) (i : Fin (n + 1)) (P : (D.cell i).RunSubdivision)

def resubdivide : AuxiliaryDevelopment n where
  d := D.d
  none_iff := D.none_iff
  cell := Function.update D.cell i P.cell

theorem resubdivide_cell : (D.resubdivide i P).cell i = P.cell := by
  simp only [resubdivide, Function.update_self]

theorem resubdivide_cell_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).cell j = D.cell j := by
  simp only [resubdivide, Function.update_of_ne hj]

theorem resubdivide_develop_lowerCut (a : Fin (n + 2)) :
    (D.resubdivide i P).develop ((D.resubdivide i P).boundary.lowerCut a) =
      D.develop (D.boundary.lowerCut a) :=
  ((D.resubdivide i P).develop_lowerCut a).trans (D.develop_lowerCut a).symm

theorem resubdivide_develop_upperCut (a : Fin (n + 2)) :
    (D.resubdivide i P).develop ((D.resubdivide i P).boundary.upperCut a) =
      D.develop (D.boundary.upperCut a) :=
  ((D.resubdivide i P).develop_upperCut a).trans (D.develop_upperCut a).symm

theorem resubdivide_exitAngle (j : Fin n) :
    (D.resubdivide i P).exitAngle j = D.exitAngle j := by
  unfold exitAngle
  rcases eq_or_ne j.castSucc i with rfl | hj
  · rw [D.resubdivide_cell]
    exact P.oppositeAngle_cell_exit ((D.exit_none_iff _).not.mpr j.castSucc_ne_last)
  · rw [D.resubdivide_cell_of_ne i P hj]

theorem resubdivide_entryAngle (j : Fin n) :
    (D.resubdivide i P).entryAngle j = D.entryAngle j := by
  unfold entryAngle
  rcases eq_or_ne j.succ i with rfl | hj
  · rw [D.resubdivide_cell]
    exact P.oppositeAngle_cell_entry ((D.entry_none_iff _).not.mpr j.succ_ne_zero)
  · rw [D.resubdivide_cell_of_ne i P hj]

theorem resubdivide_strictlyLegal_iff :
    (D.resubdivide i P).StrictlyLegal ↔ D.StrictlyLegal := by
  simp only [StrictlyLegal, D.resubdivide_exitAngle, D.resubdivide_entryAngle]

theorem resubdivide_lowerSteps : (D.resubdivide i P).boundary.lowerSteps i = P.l :=
  (congrArg AuxiliaryCell.lowerSteps (D.resubdivide_cell i P)).trans P.cell_lowerSteps

theorem resubdivide_upperSteps : (D.resubdivide i P).boundary.upperSteps i = P.u :=
  (congrArg AuxiliaryCell.upperSteps (D.resubdivide_cell i P)).trans P.cell_upperSteps

theorem resubdivide_lowerSteps_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.lowerSteps j = D.boundary.lowerSteps j :=
  congrArg AuxiliaryCell.lowerSteps (D.resubdivide_cell_of_ne i P hj)

theorem resubdivide_upperSteps_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.upperSteps j = D.boundary.upperSteps j :=
  congrArg AuxiliaryCell.upperSteps (D.resubdivide_cell_of_ne i P hj)

theorem resubdivide_charge
    (hl : (D.cell i).lowerSteps ≤ P.l ∧ P.l ≤ max M (D.cell i).lowerSteps)
    (hu : (D.cell i).upperSteps ≤ P.u ∧ P.u ≤ max M (D.cell i).upperSteps) :
    (D.resubdivide i P).boundary.charge M = D.boundary.charge M := by
  apply D.boundary.charge_eq_of_reserved
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [D.resubdivide_lowerSteps]
      exact hl
    · rw [D.resubdivide_lowerSteps_of_ne i P hj]
      exact ⟨le_rfl, le_max_right _ _⟩
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [D.resubdivide_upperSteps]
      exact hu
    · rw [D.resubdivide_upperSteps_of_ne i P hj]
      exact ⟨le_rfl, le_max_right _ _⟩

theorem ofFn_develop_lowerRunVertex :
    List.ofFn (D.develop ∘ D.boundary.lowerRunVertex i) = List.ofFn (D.cell i).lowerPoint :=
  congrArg List.ofFn (funext (D.develop_lower i))

theorem ofFn_develop_upperRunVertex :
    List.ofFn (D.develop ∘ D.boundary.upperRunVertex i) = List.ofFn (D.cell i).upperPoint :=
  congrArg List.ofFn (funext (D.develop_upper i))

theorem resubdivide_lowerPoints_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    List.ofFn ((D.resubdivide i P).develop ∘ (D.resubdivide i P).boundary.lowerRunVertex j) =
      List.ofFn (D.develop ∘ D.boundary.lowerRunVertex j) := by
  rw [ofFn_develop_lowerRunVertex, D.ofFn_develop_lowerRunVertex, D.resubdivide_cell_of_ne i P hj]
  rfl

theorem resubdivide_upperPoints_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    List.ofFn ((D.resubdivide i P).develop ∘ (D.resubdivide i P).boundary.upperRunVertex j) =
      List.ofFn (D.develop ∘ D.boundary.upperRunVertex j) := by
  rw [ofFn_develop_upperRunVertex, D.ofFn_develop_upperRunVertex, D.resubdivide_cell_of_ne i P hj]
  rfl

theorem resubdivide_lowerRunLength_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.lowerRunLength (D.resubdivide i P).develop j =
      D.boundary.lowerRunLength D.develop j :=
  BoundaryLists.lowerRunLength_eq_of_points (D.resubdivide_lowerPoints_of_ne i P hj)

theorem resubdivide_upperRunLength_of_ne {j : Fin (n + 1)} (hj : j ≠ i) :
    (D.resubdivide i P).boundary.upperRunLength (D.resubdivide i P).develop j =
      D.boundary.upperRunLength D.develop j :=
  BoundaryLists.upperRunLength_eq_of_points (D.resubdivide_upperPoints_of_ne i P hj)

theorem resubdivide_lowerRunLength :
    (D.resubdivide i P).boundary.lowerRunLength (D.resubdivide i P).develop i =
      ∑ x, chord (D.cell i).radius (P.lowerGap x) := by
  rw [lowerRunLength_eq_sum_chord, D.resubdivide_cell]
  exact P.sum_chord_cell_lowerGap

theorem resubdivide_upperRunLength :
    (D.resubdivide i P).boundary.upperRunLength (D.resubdivide i P).develop i =
      ∑ y, chord (D.cell i).radius (P.upperGap y) := by
  rw [upperRunLength_eq_sum_chord, D.resubdivide_cell]
  exact P.sum_chord_cell_upperGap

theorem resubdivide_perimeter_sub :
    (D.resubdivide i P).perimeter - D.perimeter =
      ((∑ x, chord (D.cell i).radius (P.lowerGap x)) - D.boundary.lowerRunLength D.develop i) +
      ((∑ y, chord (D.cell i).radius (P.upperGap y)) - D.boundary.upperRunLength D.develop i) := by
  rw [perimeter_eq_sum_runLengths, D.perimeter_eq_sum_runLengths, add_sub_add_comm,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← D.resubdivide_lowerRunLength i P, ← D.resubdivide_upperRunLength i P]
  exact congrArg₂ (· + ·)
    (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ hj =>
      sub_eq_zero.mpr (D.resubdivide_lowerRunLength_of_ne i P hj))
    (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun _ _ hj =>
      sub_eq_zero.mpr (D.resubdivide_upperRunLength_of_ne i P hj))

end AuxiliaryDevelopment

namespace AuxiliaryTest

variable (T : AuxiliaryTest n) (i : Fin (n + 1)) (P : (T.cell i).RunSubdivision)

def resubdivide : AuxiliaryTest n where
  toAuxiliaryDevelopment := T.toAuxiliaryDevelopment.resubdivide i P
  strictlyLegal := (T.resubdivide_strictlyLegal_iff i P).mpr T.strictlyLegal

theorem resubdivide_toAuxiliaryDevelopment :
    (T.resubdivide i P).toAuxiliaryDevelopment = T.toAuxiliaryDevelopment.resubdivide i P := rfl

theorem resubdivide_separatorSumSq :
    (T.resubdivide i P).separatorSumSq = T.separatorSumSq := rfl

theorem resubdivide_charge
    (hl : (T.cell i).lowerSteps ≤ P.l ∧ P.l ≤ max M (T.cell i).lowerSteps)
    (hu : (T.cell i).upperSteps ≤ P.u ∧ P.u ≤ max M (T.cell i).upperSteps) :
    (T.resubdivide i P).boundary.charge M = T.boundary.charge M :=
  T.toAuxiliaryDevelopment.resubdivide_charge i P hl hu

theorem distance_le_resubdivide
    (hl : T.boundary.lowerRunLength T.develop i ≤ ∑ x, chord (T.cell i).radius (P.lowerGap x))
    (hu : T.boundary.upperRunLength T.develop i ≤ ∑ y, chord (T.cell i).radius (P.upperGap y)) :
    T.distance ≤ (T.resubdivide i P).distance := by
  refine BoundaryLists.terminalDistance_le_of_runLengths_le
    (fun a => (T.resubdivide_develop_lowerCut i P a).symm)
    (fun a => (T.resubdivide_develop_upperCut i P a).symm) ?_ ?_
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · exact hl.trans_eq (T.resubdivide_lowerRunLength _ P).symm
    · exact (T.resubdivide_lowerRunLength_of_ne i P hj).ge
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · exact hu.trans_eq (T.resubdivide_upperRunLength _ P).symm
    · exact (T.resubdivide_upperRunLength_of_ne i P hj).ge

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open TerminalRefinement BoundaryRun

def BoundaryRun.Spaced {k : ℕ} (M : ℕ) (α : Fin k → ℝ) : Prop :=
  0 < k → M ≤ k ∧ ∀ x, α x = (∑ y, α y) / k

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b) (M : ℕ)

def equalLowerSubdivision (h : 0 < C.lowerSteps) : C.RunSubdivision where
  l := max M C.lowerSteps
  u := C.upperSteps
  lowerGap := fun _ => (∑ x, C.lowerGap x) / ↑(max M C.lowerSteps)
  upperGap := C.upperGap
  lower_pos := fun _ => (equal_subdivision C.radius (C.sum_lowerGap_mem h).1
    (h.trans_le (le_max_right M _))).1
  upper_pos := C.upperGap_pos
  lower_sum := (equal_subdivision C.radius (C.sum_lowerGap_mem h).1
    (h.trans_le (le_max_right M _))).2.1
  upper_sum := rfl
  size := (C.size.trans_eq C.steps_total.symm).trans
    (add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl)

def equalUpperSubdivision (h : 0 < C.upperSteps) : C.RunSubdivision where
  l := C.lowerSteps
  u := max M C.upperSteps
  lowerGap := C.lowerGap
  upperGap := fun _ => (∑ y, C.upperGap y) / ↑(max M C.upperSteps)
  lower_pos := C.lowerGap_pos
  upper_pos := fun _ => (equal_subdivision C.radius (C.sum_upperGap_mem h).1
    (h.trans_le (le_max_right M _))).1
  lower_sum := rfl
  upper_sum := (equal_subdivision C.radius (C.sum_upperGap_mem h).1
    (h.trans_le (le_max_right M _))).2.1
  size := (C.size.trans_eq C.steps_total.symm).trans
    (add_le_add (add_le_add le_rfl (le_max_right _ _)) le_rfl)

end AuxiliaryCell

namespace AuxiliaryTest

variable {n m : ℕ} (T : AuxiliaryTest n)

def RunSpacing (M : ℕ) : Prop :=
  ∀ i, Spaced M (T.cell i).lowerGap ∧ Spaced M (T.cell i).upperGap

variable (i : Fin (n + 1)) (M : ℕ)

theorem equalLower_competitor (h : 0 < (T.cell i).lowerSteps) :
    let U := T.resubdivide i ((T.cell i).equalLowerSubdivision M h)
    U.boundary.charge M = T.boundary.charge M ∧ U.separatorSumSq = T.separatorSumSq ∧
      T.distance ≤ U.distance ∧ T.perimeter ≤ U.perimeter ∧
      (T.perimeter < U.perimeter ↔ ¬ Spaced M (T.cell i).lowerGap) := by
  let C := T.cell i
  let P := C.equalLowerSubdivision M h
  have hl : (∑ x, chord C.radius (P.lowerGap x)) =
      maxChordSum C.radius (∑ x, C.lowerGap x) (max M C.lowerSteps) :=
    (equal_subdivision C.radius (C.sum_lowerGap_mem h).1 (h.trans_le (le_max_right M _))).2.2
  have hu : (∑ y, chord C.radius (P.upperGap y)) = T.boundary.upperRunLength T.develop i :=
    (T.upperRunLength_eq_sum_chord i).symm
  have hs := T.lowerRunLength_reserved i h M
  dsimp only at hs ⊢
  refine ⟨T.resubdivide_charge i P ⟨le_max_right _ _, le_rfl⟩ ⟨le_rfl, le_max_right _ _⟩,
    T.resubdivide_separatorSumSq i P, T.distance_le_resubdivide i P (hs.1.trans_eq hl.symm) hu.ge,
    ?_⟩
  rw [← sub_nonneg, ← sub_pos, resubdivide_toAuxiliaryDevelopment,
    T.resubdivide_perimeter_sub i P, hu, sub_self, add_zero, hl, sub_nonneg, sub_pos,
    hs.1.lt_iff_ne, Ne, hs.2, Spaced, imp_iff_right h]
  exact ⟨hs.1, Iff.rfl⟩

theorem equalUpper_competitor (h : 0 < (T.cell i).upperSteps) :
    let U := T.resubdivide i ((T.cell i).equalUpperSubdivision M h)
    U.boundary.charge M = T.boundary.charge M ∧ U.separatorSumSq = T.separatorSumSq ∧
      T.distance ≤ U.distance ∧ T.perimeter ≤ U.perimeter ∧
      (T.perimeter < U.perimeter ↔ ¬ Spaced M (T.cell i).upperGap) := by
  let C := T.cell i
  let P := C.equalUpperSubdivision M h
  have hl : (∑ x, chord C.radius (P.lowerGap x)) = T.boundary.lowerRunLength T.develop i :=
    (T.lowerRunLength_eq_sum_chord i).symm
  have hu : (∑ y, chord C.radius (P.upperGap y)) =
      maxChordSum C.radius (∑ y, C.upperGap y) (max M C.upperSteps) :=
    (equal_subdivision C.radius (C.sum_upperGap_mem h).1 (h.trans_le (le_max_right M _))).2.2
  have hs := T.upperRunLength_reserved i h M
  dsimp only at hs ⊢
  refine ⟨T.resubdivide_charge i P ⟨le_rfl, le_max_right _ _⟩ ⟨le_max_right _ _, le_rfl⟩,
    T.resubdivide_separatorSumSq i P, T.distance_le_resubdivide i P hl.ge (hs.1.trans_eq hu.symm),
    ?_⟩
  rw [← sub_nonneg, ← sub_pos, resubdivide_toAuxiliaryDevelopment,
    T.resubdivide_perimeter_sub i P, hl, sub_self, zero_add, hu, sub_nonneg, sub_pos,
    hs.1.lt_iff_ne, Ne, hs.2, Spaced, imp_iff_right h]
  exact ⟨hs.1, Iff.rfl⟩

namespace Maximizes

variable {T M} {B : ℕ} {r₀ δ : ℝ} (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ)
include hT hδ

theorem perimeter_le_of_distance_le {U : AuxiliaryTest m}
    (hc : U.boundary.charge M ≤ T.boundary.charge M) (hQ : U.separatorSumSq = T.separatorSumSq)
    (hd : T.distance ≤ U.distance) : U.perimeter ≤ T.perimeter := by
  by_contra! hp
  apply (hT.objective_le_of_distance_le hc hd).not_gt
  rw [T.objective_eq, U.objective_eq, hQ]
  exact add_lt_add_left (add_lt_add_of_le_of_lt hd (mul_lt_mul_of_pos_left hp hδ)) _

theorem lowerRun_spaced (i : Fin (n + 1)) : Spaced M (T.cell i).lowerGap := by
  intro h
  obtain ⟨hc, hQ, hd, _, hp⟩ := T.equalLower_competitor i M h
  have hle := hT.perimeter_le_of_distance_le hδ hc.le hQ hd
  exact (not_not.mp (hp.not.mp hle.not_gt)) h

theorem upperRun_spaced (i : Fin (n + 1)) : Spaced M (T.cell i).upperGap := by
  intro h
  obtain ⟨hc, hQ, hd, _, hp⟩ := T.equalUpper_competitor i M h
  have hle := hT.perimeter_le_of_distance_le hδ hc.le hQ hd
  exact (not_not.mp (hp.not.mp hle.not_gt)) h

theorem runSpacing : T.RunSpacing M :=
  fun i => ⟨hT.lowerRun_spaced hδ i, hT.upperRun_spaced hδ i⟩

end Maximizes

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice

end
noncomputable section




namespace DelaunayDirect.SaturatedPrice

open Set

variable {n M B j : ℕ} {r₀ δ ξ d : ℝ}

namespace AuxiliaryTest

structure SelectionProperties (T : AuxiliaryTest n) (M : ℕ) : Prop where
  runSpacing : T.RunSpacing M
  separatorsTight : T.SeparatorsTight
  outerPathsShortest : T.OuterPathsShortest

theorem Maximizes.selectionProperties [NeZero n] {T : AuxiliaryTest n}
    (hT : T.Maximizes M B r₀ δ) (hδ : 0 < δ) (hd : r₀ < T.distance) :
    T.SelectionProperties M :=
  ⟨hT.runSpacing hδ, hT.separatorsTight hδ hd, hT.outerPathsShortest hδ hd⟩

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice

end
noncomputable section
namespace DelaunayDirect.SaturatedPrice
open Real Set AffineMap TerminalRefinement
def Z (a r : ℝ) : ℂ := (cos a : ℂ) + (sin a * r : ℝ) * Complex.I

def J (w : ℝ → ℝ → ℝ) (σ a r : ℝ) : ℝ := sin a * w a (σ * r) - a

def Δ (σ τ e b : ℝ) : ℝ := τ * sin b - σ * sin e

def markDistance (δ e b r s : ℝ) : ℝ :=
  ‖Z e r - Complex.exp (↑(-δ) * Complex.I) * Z b s‖

structure AdmissiblePair (σ τ e b : ℝ) : Prop where
  nonneg : 0 ≤ e
  lt : e < b
  le_pi : b ≤ π
  left_sign : |σ| = 1
  right_sign : |τ| = 1
  gap : |Δ σ τ e b| ≤ b - e

def PairComparison (V : ℝ) (w : ℝ → ℝ → ℝ) (σ τ e b : ℝ) : Prop :=
  ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
    J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s

def LocalComparison (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃σ τ e b : ℝ⦄, AdmissiblePair σ τ e b → PairComparison V w σ τ e b

theorem markDistance_self (a r s : ℝ) :
    markDistance 0 a a r s = |sin a| * |r - s| := by
  have h : Z a r - Z a s = ((sin a * (r - s) : ℝ) : ℂ) * Complex.I := by
    rw [Z, Z, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, ← mul_sub]
  rw [markDistance, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]

theorem Z_eq_exp_sub (a r : ℝ) :
    Z a r = Complex.exp (a * Complex.I) - (sin a * (1 - r) : ℝ) * Complex.I := by
  rw [Z, Complex.exp_ofReal_mul_I, mul_sub, mul_one, Complex.ofReal_sub]
  ring

def chordMark (φ a r : ℝ) : ℂ := Complex.exp (↑(-φ) * Complex.I) * Z a r

@[simp] theorem Z_re (a r : ℝ) : (Z a r).re = cos a := by
  rw [Z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

@[simp] theorem Z_im (a r : ℝ) : (Z a r).im = sin a * r := by
  rw [Z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

@[simp] theorem chordMark_zero (a r : ℝ) : chordMark 0 a r = Z a r := by
  simp [chordMark]

theorem exp_mul_chordMark (ψ φ a r : ℝ) :
    Complex.exp (ψ * Complex.I) * chordMark φ a r =
      Complex.exp (↑(ψ - φ) * Complex.I) * Z a r := by
  rw [chordMark, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← sub_eq_add_neg]

@[simp] theorem exp_mul_chordMark_self (φ a r : ℝ) :
    Complex.exp (φ * Complex.I) * chordMark φ a r = Z a r := by
  simp [exp_mul_chordMark]

theorem norm_chordMark_sq (φ a r : ℝ) :
    ‖chordMark φ a r‖ ^ 2 = cos a ^ 2 + sin a ^ 2 * r ^ 2 := by
  rw [chordMark, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
    Complex.normSq_apply, Z_re, Z_im, ← sq, ← sq, mul_pow]

theorem dist_chordMark (φ ψ e b r s : ℝ) :
    dist (chordMark φ e r) (chordMark ψ b s) = markDistance (ψ - φ) e b r s := by
  calc
    _ = ‖Complex.exp (φ * Complex.I) * (chordMark φ e r - chordMark ψ b s)‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, dist_eq_norm]
    _ = _ := by
      rw [mul_sub, exp_mul_chordMark_self, exp_mul_chordMark, markDistance, neg_sub]

theorem circleMap_sub_eq_chordMark (φ a : ℝ) :
    circleMap 0 1 (a - φ) = chordMark φ a 1 := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, chordMark, Z_eq_exp_sub,
    sub_self, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero, ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add, neg_add_eq_sub]

theorem circleMap_turn_sub_eq_chordMark (φ a : ℝ) :
    circleMap 0 1 (2 * π - a - φ) = chordMark φ a (-1) := by
  rw [show 2 * π - a - φ = -a - φ + 2 * π by ring, periodic_circleMap,
    circleMap_sub_eq_chordMark]
  simp [chordMark, Z]

theorem lineMap_chordMark (φ a r s t : ℝ) :
    lineMap (chordMark φ a r) (chordMark φ a s) t = chordMark φ a (lineMap r s t) := by
  apply mul_left_cancel₀ (Complex.exp_ne_zero (φ * Complex.I))
  simp only [lineMap_apply_module, mul_add, Algebra.mul_smul_comm, exp_mul_chordMark_self]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, Z_re, smul_eq_mul]
    ring
  · simp only [Complex.add_im, Complex.smul_im, Z_im, smul_eq_mul]
    ring

theorem lineMap_traceChord (φ a r : ℝ) :
    lineMap (circleMap 0 1 (2 * π - a - φ)) (circleMap 0 1 (a - φ)) ((1 + r) / 2) =
      chordMark φ a r := by
  rw [circleMap_turn_sub_eq_chordMark, circleMap_sub_eq_chordMark, lineMap_chordMark,
    lineMap_apply_ring]
  congr 1
  ring

variable {V σ τ a e b r : ℝ} {w : ℝ → ℝ → ℝ}

theorem sign_mul_mem (hσ : |σ| = 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    σ * r ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, hσ, one_mul]
  exact abs_le.mpr hr

def kappa (M : ℕ) : ℝ := sin (π / M) / (π / M)

variable {M j : ℕ} {V P d : ℝ}

theorem kappa_lower (hM : 3 ≤ M) : 1 - (π / M) ^ 2 / 6 ≤ kappa M := by
  have h : 0 < π / M := div_pos pi_pos (Nat.cast_pos.mpr (by omega))
  rw [kappa, le_div_iff₀ h]
  linarith only [sin_gt_sub_cube h]

theorem kappa_mem (hM : 3 ≤ M) : kappa M ∈ Icc (2 / 3 : ℝ) 1 := by
  have hm : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith only [hm]
  have hy := div_pos pi_pos hp
  have hu : π / M ≤ 4 / 3 := (div_le_iff₀ hp).mpr (by linarith only [pi_lt_four, hm])
  refine ⟨le_trans ?_ (kappa_lower hM), (div_le_one hy).mpr (sin_le hy.le)⟩
  linarith only [pow_le_pow_left₀ hy.le hu 2]

theorem inv_kappa_sub_one_mem (hM : 3 ≤ M) :
    (kappa M)⁻¹ - 1 ∈ Icc (0 : ℝ) ((π / M) ^ 2 / 4) := by
  obtain ⟨hl, hu⟩ := kappa_mem hM
  have hp : 0 < kappa M := lt_of_lt_of_le (by norm_num) hl
  refine ⟨sub_nonneg.mpr ((one_le_inv₀ hp).mpr hu), ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  linarith only [kappa_lower hM, mul_le_mul_of_nonneg_left hl (sq_nonneg (π / M))]

variable {m : ℕ} {g σ τ e b : ℝ}

theorem kappa_pos (hm : 3 ≤ m) : 0 < kappa m :=
  lt_of_lt_of_le (by norm_num) (kappa_mem hm).1

theorem kappa_mul_le_chord (hm : 3 ≤ m) (hg : 0 ≤ g) (hle : g / 2 ≤ π / m) :
    kappa m * g ≤ chord 1 g := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hp := div_pos pi_pos (zero_lt_one.trans_le hm')
  have ht := div_nonneg (div_nonneg hg zero_le_two) hp.le
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
    ⟨hp.le, div_le_self pi_pos.le hm'⟩ (sub_nonneg.mpr ((div_le_one hp).mpr hle)) ht
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hp.ne'] at hs
  calc
    _ = 2 * (g / 2 / (π / m) * sin (π / m)) := by unfold kappa; ring
    _ ≤ _ := by rw [chord, mul_one]; exact mul_le_mul_of_nonneg_left hs zero_le_two


variable {n : ℕ}
def Passes (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  V ∈ Icc (1:ℝ) 2 ∧ (∀ r ∈ Icc (-1 : ℝ) 1, AntitoneOn (fun a => w a r) (Ioo 0 π)) ∧
  LocalComparison V w
theorem sum_reading_increments (incoming outgoing : Fin (n + 1) → ℝ) :
    ∑ i, (outgoing i - incoming i) = outgoing (Fin.last n) - incoming 0 +
      ∑ j : Fin n, (outgoing j.castSucc - incoming j.succ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Fin.sum_univ_castSucc outgoing, Fin.sum_univ_succ incoming]
  abel


end DelaunayDirect.SaturatedPrice
end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap

namespace AuxiliaryCell

variable {a b : Option Separator} (C : AuxiliaryCell a b)

def exitHalfGap : ℝ := C.exitGap / 2

def entrySupplement : ℝ := π - C.entryGap / 2

def runRotation : ℝ := ((∑ x, C.lowerGap x) - ∑ y, C.upperGap y) / 2

@[simp] theorem exitHalfGap_eq_zero_iff : C.exitHalfGap = 0 ↔ b = none := by
  simp [exitHalfGap]

@[simp] theorem entrySupplement_eq_pi_iff : C.entrySupplement = π ↔ a = none := by
  simp [entrySupplement]

theorem exitHalfGap_nonneg : 0 ≤ C.exitHalfGap := div_nonneg C.exitGap_nonneg zero_le_two

theorem entrySupplement_le_pi : C.entrySupplement ≤ π :=
  sub_le_self _ (div_nonneg C.entryGap_nonneg zero_le_two)

theorem sum_runGaps :
    (∑ x, C.lowerGap x) + (∑ y, C.upperGap y) =
      2 * (C.entrySupplement - C.exitHalfGap) := by
  unfold entrySupplement exitHalfGap
  linarith only [C.runGaps_total]

theorem exitHalfGap_lt_entrySupplement : C.exitHalfGap < C.entrySupplement := by
  have hp : 0 < (∑ x, C.lowerGap x) + (∑ y, C.upperGap y) := by
    rcases C.advance with hl | hu
    · exact add_pos_of_pos_of_nonneg (C.sum_lowerGap_mem hl).1 C.sum_upperGap_mem_Ico.1
    · exact add_pos_of_nonneg_of_pos C.sum_lowerGap_mem_Ico.1 (C.sum_upperGap_mem hu).1
  rw [C.sum_runGaps] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp zero_le_two)

theorem sum_lowerGap_eq :
    ∑ x, C.lowerGap x = C.entrySupplement - C.exitHalfGap + C.runRotation := by
  unfold runRotation
  linarith only [C.sum_runGaps]

def exitMidpointAngle : ℝ := C.θ C.lowerStart + (∑ x, C.lowerGap x) + C.exitHalfGap

def unitFrame : ℂ →ᵃ[ℝ] ℂ :=
  SegmentNormalization.toUnit C.center (circleMap C.center C.radius C.exitMidpointAngle)

theorem unitFrame_circleMap (t : ℝ) :
    C.unitFrame (circleMap C.center C.radius t) = circleMap 0 1 (t - C.exitMidpointAngle) := by
  rw [unitFrame, SegmentNormalization.toUnit_apply, circleMap_sub_center, circleMap_sub_center,
    circleMap_zero_div, div_self C.radius_pos.ne']

theorem dist_unitFrame (z w : ℂ) :
    dist (C.unitFrame z) (C.unitFrame w) = dist z w / C.radius := by
  rw [unitFrame, SegmentNormalization.dist_toUnit, _root_.dist_comm C.center, dist_eq_norm _ C.center,
    circleMap_sub_center, norm_circleMap_zero, abs_of_pos C.radius_pos]

theorem dist_eq_radius_mul (z w : ℂ) :
    dist z w = C.radius * dist (C.unitFrame z) (C.unitFrame w) := by
  rw [C.dist_unitFrame, mul_div_cancel₀ _ C.radius_pos.ne']

private theorem lower_endpoint (φ α : ℝ) :
    circleMap 0 1 (-α - φ) = chordMark φ α (-1) := by
  rw [← circleMap_turn_sub_eq_chordMark, show 2 * π - α - φ = -α - φ + 2 * π by ring,
    periodic_circleMap]

theorem unitFrame_lowerExit :
    C.unitFrame (b.elim 1 Separator.L) = Z C.exitHalfGap (-1) := by
  rw [← C.circleMap_lowerExit C.circleMap_lowerStart, C.unitFrame_circleMap,
    ← chordMark_zero, ← lower_endpoint, exitMidpointAngle]
  congr 1
  ring

theorem unitFrame_upperExit :
    C.unitFrame (b.elim 1 Separator.U) = Z C.exitHalfGap 1 := by
  rw [← C.circleMap_upperExit (C.circleMap_upperEntry C.circleMap_lowerStart),
    C.unitFrame_circleMap, ← chordMark_zero, ← circleMap_sub_eq_chordMark]
  congr 1
  unfold exitMidpointAngle exitHalfGap
  linarith only [C.runGaps_total]

theorem unitFrame_lowerEntry :
    C.unitFrame (a.elim 0 Separator.L) = chordMark C.runRotation C.entrySupplement (-1) := by
  rw [← C.circleMap_lowerStart, C.unitFrame_circleMap, ← lower_endpoint, exitMidpointAngle,
    C.sum_lowerGap_eq]
  congr 1
  ring

theorem unitFrame_upperEntry :
    C.unitFrame (a.elim 0 Separator.U) = chordMark C.runRotation C.entrySupplement 1 := by
  rw [← C.circleMap_upperEntry C.circleMap_lowerStart, C.unitFrame_circleMap,
    ← circleMap_sub_eq_chordMark, exitMidpointAngle, C.sum_lowerGap_eq, entrySupplement]
  congr 1
  ring

private theorem dist_chord_endpoints (φ : ℝ) {α : ℝ} (ha : α ∈ Icc 0 π) :
    dist (chordMark φ α (-1)) (chordMark φ α 1) = 2 * sin α := by
  rw [dist_chordMark, sub_self, markDistance_self, abs_of_nonneg (sin_nonneg_of_mem_Icc ha),
    show |(-1 : ℝ) - 1| = 2 by norm_num, mul_comm]

theorem dist_exit_endpoints :
    dist (b.elim 1 Separator.L) (b.elim 1 Separator.U) = 2 * C.radius * sin C.exitHalfGap := by
  have he : C.exitHalfGap ∈ Icc 0 π :=
    ⟨C.exitHalfGap_nonneg, C.exitHalfGap_lt_entrySupplement.le.trans C.entrySupplement_le_pi⟩
  rw [C.dist_eq_radius_mul, C.unitFrame_lowerExit, C.unitFrame_upperExit,
    ← chordMark_zero, ← chordMark_zero _ 1, dist_chord_endpoints 0 he, mul_left_comm, mul_assoc]

theorem dist_entry_endpoints :
    dist (a.elim 0 Separator.L) (a.elim 0 Separator.U) = 2 * C.radius * sin C.entrySupplement := by
  have hb : C.entrySupplement ∈ Icc 0 π :=
    ⟨C.exitHalfGap_nonneg.trans C.exitHalfGap_lt_entrySupplement.le, C.entrySupplement_le_pi⟩
  rw [C.dist_eq_radius_mul, C.unitFrame_lowerEntry, C.unitFrame_upperEntry,
    dist_chord_endpoints _ hb, mul_left_comm, mul_assoc]

def cutPosition (d : Option Separator) : ℝ := d.elim 0 fun p => 2 * p.fraction - 1

theorem cutPosition_mem_Ioo (d : Option Separator) : cutPosition d ∈ Ioo (-1 : ℝ) 1 := by
  cases d with
  | none => exact ⟨neg_one_lt_zero, zero_lt_one⟩
  | some p =>
    rw [cutPosition, Option.elim_some]
    constructor <;> linarith only [p.fraction_mem.1, p.fraction_mem.2]

theorem cutPosition_mem (d : Option Separator) : cutPosition d ∈ Icc (-1 : ℝ) 1 :=
  Ioo_subset_Icc_self (cutPosition_mem_Ioo d)

theorem lineMap_cutPosition (d : Option Separator) (tip : ℝ) :
    lineMap (d.elim (tip : ℂ) Separator.L) (d.elim (tip : ℂ) Separator.U)
      ((1 + cutPosition d) / 2) = Complex.ofReal (d.elim tip Separator.u) := by
  cases d with
  | none => exact lineMap_same_apply _ _
  | some p =>
    simp only [cutPosition, Option.elim_some]
    rw [show (1 + (2 * p.fraction - 1)) / 2 = p.fraction by ring, p.lineMap_fraction]

private theorem unitFrame_mark (d : Option Separator) (tip φ α : ℝ)
    (hl : C.unitFrame (d.elim (tip : ℂ) Separator.L) = chordMark φ α (-1))
    (hu : C.unitFrame (d.elim (tip : ℂ) Separator.U) = chordMark φ α 1) :
    C.unitFrame (Complex.ofReal (d.elim tip Separator.u)) = chordMark φ α (cutPosition d) := by
  rw [← lineMap_cutPosition, apply_lineMap, hl, hu, ← circleMap_turn_sub_eq_chordMark,
    ← circleMap_sub_eq_chordMark, lineMap_traceChord]

theorem unitFrame_exitMark :
    C.unitFrame (Complex.ofReal (b.elim 1 Separator.u)) = Z C.exitHalfGap (cutPosition b) := by
  rw [← chordMark_zero]
  apply C.unitFrame_mark
  · rw [Complex.ofReal_one, C.unitFrame_lowerExit, chordMark_zero]
  · rw [Complex.ofReal_one, C.unitFrame_upperExit, chordMark_zero]

theorem unitFrame_entryMark :
    C.unitFrame (Complex.ofReal (a.elim 0 Separator.u)) =
      chordMark C.runRotation C.entrySupplement (cutPosition a) := by
  apply C.unitFrame_mark
  · rw [Complex.ofReal_zero, C.unitFrame_lowerEntry]
  · rw [Complex.ofReal_zero, C.unitFrame_upperEntry]

theorem piece_length_eq_markDistance :
    dist (Complex.ofReal (a.elim 0 Separator.u)) (Complex.ofReal (b.elim 1 Separator.u)) =
      C.radius * markDistance C.runRotation C.exitHalfGap C.entrySupplement
        (cutPosition b) (cutPosition a) := by
  rw [C.dist_eq_radius_mul, C.unitFrame_entryMark, C.unitFrame_exitMark, _root_.dist_comm, dist_eq_norm]
  rfl

end AuxiliaryCell

namespace AuxiliaryDevelopment

open AuxiliaryCell

variable {n : ℕ} (D : AuxiliaryDevelopment n)

theorem piece_length_eq_markDistance (i : Fin (n + 1)) :
    dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) =
      (D.cell i).radius * markDistance (D.cell i).runRotation (D.cell i).exitHalfGap
        (D.cell i).entrySupplement (cutPosition (D.d i.succ)) (cutPosition (D.d i.castSucc)) := by
  rw [mark, D.atCut_castSucc, D.atCut_succ]
  exact (D.cell i).piece_length_eq_markDistance

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real TerminalRefinement

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def lowerLabel (a : Fin (n + 2)) : ℝ :=
  D.boundary.sourceLabel D.develop (D.boundary.lowerCut a)

def upperLabel (a : Fin (n + 2)) : ℝ :=
  D.boundary.sourceLabel D.develop (D.boundary.upperCut a)

def cutMean (a : Fin (n + 2)) : ℝ := (D.upperLabel a + D.lowerLabel a) / 2

def cutSign (a : Fin (n + 2)) : ℝ := if D.lowerLabel a ≤ D.upperLabel a then 1 else -1

def cutHalfLength (a : Fin (n + 2)) : ℝ :=
  dist (D.atCut Separator.L a) (D.atCut Separator.U a) / 2

@[simp] theorem abs_cutSign (a : Fin (n + 2)) : |D.cutSign a| = 1 := by
  unfold cutSign
  split <;> simp

@[simp] theorem cutMean_zero : D.cutMean 0 = 0 := by
  simp [cutMean, lowerLabel, upperLabel]

@[simp] theorem cutMean_last :
    D.cutMean (Fin.last _) = D.boundary.terminalDistance D.develop := by
  simp [cutMean, lowerLabel, upperLabel, add_self_div_two]

@[simp] theorem cutHalfLength_zero : D.cutHalfLength 0 = 0 := by simp [cutHalfLength]

@[simp] theorem cutHalfLength_last : D.cutHalfLength (Fin.last _) = 0 := by
  simp [cutHalfLength]

theorem cutHalfLength_internal (j : Fin n) :
    D.cutHalfLength j.castSucc.succ = dist (D.separator j).L (D.separator j).U / 2 := by
  rw [cutHalfLength, D.atCut_internal, D.atCut_internal]

theorem abs_sub_cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2)) :
    |D.upperLabel a - D.lowerLabel a| = 2 * D.cutHalfLength a := by
  cases a using Fin.cases with
  | zero => simp [upperLabel, lowerLabel]
  | succ i =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [D.cutHalfLength_internal, mul_div_cancel₀ _ two_ne_zero]
      exact ht j
    · simp [Fin.succ_last, upperLabel, lowerLabel]

theorem sub_cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2)) :
    D.upperLabel a - D.lowerLabel a = D.cutSign a * (2 * D.cutHalfLength a) := by
  rw [← D.abs_sub_cutLabels ht, cutSign]
  split
  next h => rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  next h => rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_neg]

theorem cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2)) :
    D.lowerLabel a = D.cutMean a - D.cutSign a * D.cutHalfLength a ∧
    D.upperLabel a = D.cutMean a + D.cutSign a * D.cutHalfLength a := by
  unfold cutMean
  constructor <;> linarith only [D.sub_cutLabels ht a]

def exitMean (i : Fin (n + 1)) : ℝ := D.cutMean i.succ / (D.cell i).radius

def entryMean (i : Fin (n + 1)) : ℝ := D.cutMean i.castSucc / (D.cell i).radius

theorem radius_mul_exitMean (i : Fin (n + 1)) :
    (D.cell i).radius * D.exitMean i = D.cutMean i.succ :=
  mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem radius_mul_entryMean (i : Fin (n + 1)) :
    (D.cell i).radius * D.entryMean i = D.cutMean i.castSucc :=
  mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem cutHalfLength_exit (i : Fin (n + 1)) :
    D.cutHalfLength i.succ = (D.cell i).radius * sin (D.cell i).exitHalfGap := by
  rw [cutHalfLength, D.atCut_succ, D.atCut_succ, (D.cell i).dist_exit_endpoints,
    mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]

theorem cutHalfLength_entry (i : Fin (n + 1)) :
    D.cutHalfLength i.castSucc = (D.cell i).radius * sin (D.cell i).entrySupplement := by
  rw [cutHalfLength, D.atCut_castSucc, D.atCut_castSucc, (D.cell i).dist_entry_endpoints,
    mul_assoc, mul_div_cancel_left₀ _ two_ne_zero]

private theorem normalized_cutLabels (ht : D.SeparatorsTight) (a : Fin (n + 2))
    {ρ α : ℝ} (hρ : 0 < ρ) (hd : D.cutHalfLength a = ρ * sin α) :
    D.lowerLabel a / ρ = D.cutMean a / ρ - D.cutSign a * sin α ∧
    D.upperLabel a / ρ = D.cutMean a / ρ + D.cutSign a * sin α := by
  have hs : D.cutSign a * D.cutHalfLength a / ρ = D.cutSign a * sin α := by
    rw [hd, mul_div_assoc, mul_div_cancel_left₀ _ hρ.ne']
  obtain ⟨hl, hu⟩ := D.cutLabels ht a
  simp only [hl, hu, sub_div, add_div, hs, and_self]

theorem exitLabels (ht : D.SeparatorsTight) (i : Fin (n + 1)) :
    D.lowerLabel i.succ / (D.cell i).radius =
      D.exitMean i - D.cutSign i.succ * sin (D.cell i).exitHalfGap ∧
    D.upperLabel i.succ / (D.cell i).radius =
      D.exitMean i + D.cutSign i.succ * sin (D.cell i).exitHalfGap :=
  D.normalized_cutLabels ht _ (D.cell i).radius_pos (D.cutHalfLength_exit i)

theorem entryLabels (ht : D.SeparatorsTight) (i : Fin (n + 1)) :
    D.lowerLabel i.castSucc / (D.cell i).radius =
      D.entryMean i - D.cutSign i.castSucc * sin (D.cell i).entrySupplement ∧
    D.upperLabel i.castSucc / (D.cell i).radius =
      D.entryMean i + D.cutSign i.castSucc * sin (D.cell i).entrySupplement :=
  D.normalized_cutLabels ht _ (D.cell i).radius_pos (D.cutHalfLength_entry i)

def normalizedUpperLength (i : Fin (n + 1)) : ℝ :=
  D.boundary.upperRunLength D.develop i / (D.cell i).radius

def normalizedLowerLength (i : Fin (n + 1)) : ℝ :=
  D.boundary.lowerRunLength D.develop i / (D.cell i).radius

private theorem chord_div_radius {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ) :
    chord ρ g / ρ = chord 1 g := by
  rw [chord, chord, mul_comm 2 ρ, mul_assoc, mul_div_cancel_left₀ _ hρ.ne', mul_one]

theorem normalizedUpperLength_eq_sum_chord (i : Fin (n + 1)) :
    D.normalizedUpperLength i = ∑ y, chord 1 ((D.cell i).upperGap y) := by
  rw [normalizedUpperLength, D.upperRunLength_eq_sum_chord, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => chord_div_radius (D.cell i).radius_pos _

theorem normalizedLowerLength_eq_sum_chord (i : Fin (n + 1)) :
    D.normalizedLowerLength i = ∑ x, chord 1 ((D.cell i).lowerGap x) := by
  rw [normalizedLowerLength, D.lowerRunLength_eq_sum_chord, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => chord_div_radius (D.cell i).radius_pos _

theorem normalizedUpperLength_nonneg (i : Fin (n + 1)) : 0 ≤ D.normalizedUpperLength i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (D.cell i).radius_pos.le

theorem normalizedLowerLength_nonneg (i : Fin (n + 1)) : 0 ≤ D.normalizedLowerLength i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (D.cell i).radius_pos.le

def labelRotation (i : Fin (n + 1)) : ℝ :=
  Δ (D.cutSign i.succ) (D.cutSign i.castSucc) (D.cell i).exitHalfGap (D.cell i).entrySupplement

def meanDeficit (i : Fin (n + 1)) : ℝ :=
  (((∑ y, (D.cell i).upperGap y) - D.normalizedUpperLength i) +
   ((∑ x, (D.cell i).lowerGap x) - D.normalizedLowerLength i)) / 2

theorem normalizedUpperLength_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.normalizedUpperLength i = D.exitMean i - D.entryMean i - D.labelRotation i := by
  rw [normalizedUpperLength, ← (D.boundary.upperPath_shortest_iff D.develop).mp hp.2 i]
  change (D.upperLabel i.succ - D.upperLabel i.castSucc) / _ = _
  rw [sub_div, (D.exitLabels ht i).2, (D.entryLabels ht i).2, labelRotation, Δ]
  ring

theorem normalizedLowerLength_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.normalizedLowerLength i = D.exitMean i - D.entryMean i + D.labelRotation i := by
  rw [normalizedLowerLength, ← (D.boundary.lowerPath_shortest_iff D.develop).mp hp.1 i]
  change (D.lowerLabel i.succ - D.lowerLabel i.castSucc) / _ = _
  rw [sub_div, (D.exitLabels ht i).1, (D.entryLabels ht i).1, labelRotation, Δ]
  ring

theorem labelRotation_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.labelRotation i = (D.normalizedLowerLength i - D.normalizedUpperLength i) / 2 := by
  rw [D.normalizedLowerLength_eq ht hp, D.normalizedUpperLength_eq ht hp]
  ring

theorem exitMean_sub_entryMean (hp : D.OuterPathsShortest) (i : Fin (n + 1)) :
    D.exitMean i - D.entryMean i =
      (D.normalizedUpperLength i + D.normalizedLowerLength i) / 2 := by
  rw [normalizedUpperLength, normalizedLowerLength,
    ← (D.boundary.upperPath_shortest_iff D.develop).mp hp.2 i,
    ← (D.boundary.lowerPath_shortest_iff D.develop).mp hp.1 i]
  unfold exitMean entryMean cutMean upperLabel lowerLabel
  ring

theorem meanLength_eq_span_sub_deficit (i : Fin (n + 1)) :
    (D.normalizedUpperLength i + D.normalizedLowerLength i) / 2 =
      (D.cell i).entrySupplement - (D.cell i).exitHalfGap - D.meanDeficit i := by
  unfold meanDeficit
  linarith only [(D.cell i).sum_runGaps]

theorem exitMean_sub_entryMean_eq_span_sub_deficit (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    D.exitMean i - D.entryMean i =
      (D.cell i).entrySupplement - (D.cell i).exitHalfGap - D.meanDeficit i :=
  (D.exitMean_sub_entryMean hp i).trans (D.meanLength_eq_span_sub_deficit i)

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Real TerminalRefinement

variable {n M : ℕ}

namespace BoundaryRun

variable {k : ℕ} {α : Fin k → ℝ}

theorem Spaced.half_gap_le (hs : Spaced M α) (hM : 3 ≤ M)
    (hg : ∑ x, α x ≤ 2 * π) (x : Fin k) : α x / 2 ≤ π / M := by
  obtain ⟨hMk, he⟩ := hs x.pos
  have hhalf : (∑ y, α y) / 2 ≤ π := by linarith only [hg]
  rw [he x, div_right_comm]
  exact (div_le_div_of_nonneg_right hhalf (Nat.cast_nonneg k)).trans
    (div_le_div_of_nonneg_left pi_pos.le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hMk))

theorem Spaced.kappa_mul_sum_le_sum_chord (hs : Spaced M α) (hM : 3 ≤ M)
    (hα : ∀ x, 0 < α x) (hg : ∑ x, α x ≤ 2 * π) :
    kappa M * (∑ x, α x) ≤ ∑ x, chord 1 (α x) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => kappa_mul_le_chord hM (hα x).le (hs.half_gap_le hM hg x)

theorem sum_chord_le_sum_gap (hα : ∀ x, 0 < α x) :
    ∑ x, chord 1 (α x) ≤ ∑ x, α x :=
  Finset.sum_le_sum fun x _ => (chord_le_arc zero_le_one (hα x).le).trans_eq (one_mul _)

end BoundaryRun

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem normalizedUpperLength_le_sum_gap (i : Fin (n + 1)) :
    D.normalizedUpperLength i ≤ ∑ y, (D.cell i).upperGap y := by
  rw [D.normalizedUpperLength_eq_sum_chord]
  exact BoundaryRun.sum_chord_le_sum_gap (D.cell i).upperGap_pos

theorem normalizedLowerLength_le_sum_gap (i : Fin (n + 1)) :
    D.normalizedLowerLength i ≤ ∑ x, (D.cell i).lowerGap x := by
  rw [D.normalizedLowerLength_eq_sum_chord]
  exact BoundaryRun.sum_chord_le_sum_gap (D.cell i).lowerGap_pos

theorem meanDeficit_nonneg (i : Fin (n + 1)) : 0 ≤ D.meanDeficit i :=
  div_nonneg (add_nonneg (sub_nonneg.mpr (D.normalizedUpperLength_le_sum_gap i))
    (sub_nonneg.mpr (D.normalizedLowerLength_le_sum_gap i))) zero_le_two

private theorem abs_half_sub_le_half_add {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) :
    |(l - u) / 2| ≤ (u + l) / 2 :=
  abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem abs_labelRotation_le_span_sub_deficit (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (i : Fin (n + 1)) :
    |D.labelRotation i| ≤ (D.cell i).entrySupplement - (D.cell i).exitHalfGap -
      D.meanDeficit i := by
  rw [D.labelRotation_eq ht hp, ← D.meanLength_eq_span_sub_deficit]
  exact abs_half_sub_le_half_add (D.normalizedUpperLength_nonneg i)
    (D.normalizedLowerLength_nonneg i)

theorem abs_labelRotation_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    |D.labelRotation i| ≤ (D.cell i).entrySupplement - (D.cell i).exitHalfGap :=
  (D.abs_labelRotation_le_span_sub_deficit ht hp i).trans (sub_le_self _ (D.meanDeficit_nonneg i))

theorem admissiblePair (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    AdmissiblePair (D.cutSign i.succ) (D.cutSign i.castSucc)
      (D.cell i).exitHalfGap (D.cell i).entrySupplement :=
  ⟨(D.cell i).exitHalfGap_nonneg, (D.cell i).exitHalfGap_lt_entrySupplement,
    (D.cell i).entrySupplement_le_pi, D.abs_cutSign _, D.abs_cutSign _,
    D.abs_labelRotation_le ht hp i⟩

theorem runRotation_sub_labelRotation_eq (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (i : Fin (n + 1)) :
    (D.cell i).runRotation - D.labelRotation i =
      (((∑ x, (D.cell i).lowerGap x) - D.normalizedLowerLength i) -
       ((∑ y, (D.cell i).upperGap y) - D.normalizedUpperLength i)) / 2 := by
  rw [AuxiliaryCell.runRotation, D.labelRotation_eq ht hp, ← sub_div, sub_sub_sub_comm]

theorem abs_runRotation_sub_labelRotation_le (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (i : Fin (n + 1)) :
    |(D.cell i).runRotation - D.labelRotation i| ≤ D.meanDeficit i := by
  rw [D.runRotation_sub_labelRotation_eq ht hp]
  exact abs_half_sub_le_half_add (sub_nonneg.mpr (D.normalizedUpperLength_le_sum_gap i))
    (sub_nonneg.mpr (D.normalizedLowerLength_le_sum_gap i))

end AuxiliaryDevelopment

namespace AuxiliaryTest

variable {T : AuxiliaryTest n}

theorem RunSpacing.normalizedUpperLength_bounds (hs : T.RunSpacing M) (hM : 3 ≤ M)
    (i : Fin (n + 1)) :
    kappa M * (∑ y, (T.cell i).upperGap y) ≤ T.normalizedUpperLength i ∧
      T.normalizedUpperLength i ≤ ∑ y, (T.cell i).upperGap y := by
  refine ⟨?_, T.normalizedUpperLength_le_sum_gap i⟩
  rw [T.normalizedUpperLength_eq_sum_chord]
  exact (hs i).2.kappa_mul_sum_le_sum_chord hM (T.cell i).upperGap_pos
    (T.cell i).sum_upperGap_mem_Ico.2.le

theorem RunSpacing.normalizedLowerLength_bounds (hs : T.RunSpacing M) (hM : 3 ≤ M)
    (i : Fin (n + 1)) :
    kappa M * (∑ x, (T.cell i).lowerGap x) ≤ T.normalizedLowerLength i ∧
      T.normalizedLowerLength i ≤ ∑ x, (T.cell i).lowerGap x := by
  refine ⟨?_, T.normalizedLowerLength_le_sum_gap i⟩
  rw [T.normalizedLowerLength_eq_sum_chord]
  exact (hs i).1.kappa_mul_sum_le_sum_chord hM (T.cell i).lowerGap_pos
    (T.cell i).sum_lowerGap_mem_Ico.2.le

theorem RunSpacing.meanDeficit_le (hs : T.RunSpacing M) (hM : 3 ≤ M) (i : Fin (n + 1)) :
    T.meanDeficit i ≤ ((kappa M)⁻¹ - 1) *
      (T.normalizedUpperLength i + T.normalizedLowerLength i) / 2 := by
  have h := add_le_add (hs.normalizedUpperLength_bounds hM i).1
    (hs.normalizedLowerLength_bounds hM i).1
  rw [← mul_add, ← le_inv_mul_iff₀ (kappa_pos hM)] at h
  rw [AuxiliaryDevelopment.meanDeficit, sub_add_sub_comm, sub_mul, one_mul]
  exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) zero_le_two

end AuxiliaryTest

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Real Set

variable {V : ℝ} {w : ℝ → ℝ → ℝ}

theorem norm_Z_le_one (b : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : ‖Z b s‖ ≤ 1 := by
  rw [← chordMark_zero, ← sq_le_one_iff₀ (norm_nonneg _), norm_chordMark_sq,
    ← le_sub_iff_add_le', ← sin_sq]
  exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one s).mpr (abs_le.mpr hs))

theorem dist_chordMark_rotation (θ δ b s : ℝ) :
    dist (chordMark θ b s) (chordMark δ b s) =
      ‖Complex.exp (Complex.I * ↑(θ - δ)) - 1‖ * ‖Z b s‖ := by
  rw [dist_chordMark, markDistance, neg_sub, norm_sub_rev, mul_comm Complex.I,
    ← norm_mul, sub_mul, one_mul]

theorem dist_chordMark_rotation_le (θ δ b : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    dist (chordMark θ b s) (chordMark δ b s) ≤ |θ - δ| := by
  rw [dist_chordMark_rotation]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_Z_le_one b hs)).trans
    (norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _))

theorem abs_markDistance_sub_le (θ δ e b r : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |markDistance θ e b r s - markDistance δ e b r s| ≤ |θ - δ| := by
  unfold markDistance
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
  exact dist_chordMark_rotation_le θ δ b hs

theorem mul_markDistance_sub_le {θ δ η s : ℝ} (hV : 0 ≤ V) (e b r : ℝ)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hθ : |θ - δ| ≤ η) :
    V * markDistance δ e b r s - η ≤ V * markDistance θ e b r s + (V - 1) * η := by
  have hd := (abs_sub_le_iff.mp ((abs_markDistance_sub_le θ δ e b r hs).trans hθ)).2
  calc
    _ ≤ V * (markDistance θ e b r s + η) - η :=
      sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hd) hV) le_rfl
    _ = _ := by rw [mul_add, sub_mul, one_mul, add_sub_assoc]

namespace AuxiliaryDevelopment

open AuxiliaryCell

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def signedCutPosition (a : Fin (n + 2)) : ℝ := D.cutSign a * cutPosition (D.d a)

theorem signedCutPosition_mem (a : Fin (n + 2)) : D.signedCutPosition a ∈ Icc (-1 : ℝ) 1 :=
  sign_mul_mem (D.abs_cutSign a) (cutPosition_mem _)

def normalizedExitReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  D.exitMean i + sin (D.cell i).exitHalfGap * w (D.cell i).exitHalfGap (D.signedCutPosition i.succ)

def normalizedEntryReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  D.entryMean i + sin (D.cell i).entrySupplement *
    w (D.cell i).entrySupplement (D.signedCutPosition i.castSucc)

@[simp] theorem normalizedExitReading_last (w : ℝ → ℝ → ℝ) :
    D.normalizedExitReading w (Fin.last n) = D.exitMean (Fin.last n) := by
  rw [normalizedExitReading, (D.cell (Fin.last n)).exitHalfGap_eq_zero_iff.mpr D.d_last,
    sin_zero, zero_mul, add_zero]

@[simp] theorem normalizedEntryReading_zero (w : ℝ → ℝ → ℝ) :
    D.normalizedEntryReading w 0 = D.entryMean 0 := by
  rw [normalizedEntryReading, (D.cell 0).entrySupplement_eq_pi_iff.mpr D.d_zero,
    sin_pi, zero_mul, add_zero]

theorem normalizedReading_increment_eq (hp : D.OuterPathsShortest) (w : ℝ → ℝ → ℝ)
    (i : Fin (n + 1)) :
    D.normalizedExitReading w i - D.normalizedEntryReading w i =
      J w (D.cutSign i.succ) (D.cell i).exitHalfGap (cutPosition (D.d i.succ)) -
      J w (D.cutSign i.castSucc) (D.cell i).entrySupplement (cutPosition (D.d i.castSucc)) -
      D.meanDeficit i := by
  rw [normalizedExitReading, normalizedEntryReading, add_sub_add_comm,
    D.exitMean_sub_entryMean_eq_span_sub_deficit hp, J, J, signedCutPosition, signedCutPosition]
  abel

theorem normalizedReading_increment_le_labelRotation (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (hK : LocalComparison V w) (i : Fin (n + 1)) :
    D.normalizedExitReading w i - D.normalizedEntryReading w i ≤
      V * markDistance (D.labelRotation i) (D.cell i).exitHalfGap (D.cell i).entrySupplement
        (cutPosition (D.d i.succ)) (cutPosition (D.d i.castSucc)) - D.meanDeficit i := by
  rw [D.normalizedReading_increment_eq hp]
  exact sub_le_sub (hK (D.admissiblePair ht hp i) _ (cutPosition_mem _) _ (cutPosition_mem _))
    le_rfl

theorem normalizedReading_increment_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (hw : Passes V w) (i : Fin (n + 1)) :
    D.normalizedExitReading w i - D.normalizedEntryReading w i ≤
      V * markDistance (D.cell i).runRotation (D.cell i).exitHalfGap (D.cell i).entrySupplement
        (cutPosition (D.d i.succ)) (cutPosition (D.d i.castSucc)) + (V - 1) * D.meanDeficit i :=
  (D.normalizedReading_increment_le_labelRotation ht hp hw.2.2 i).trans
    (mul_markDistance_sub_le (zero_le_one.trans hw.1.1) _ _ _ (cutPosition_mem _)
      (D.abs_runRotation_sub_labelRotation_le ht hp i))

def saturatedExitReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  (D.cell i).radius * D.normalizedExitReading w i

def saturatedEntryReading (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  (D.cell i).radius * D.normalizedEntryReading w i

theorem saturatedExitReading_eq (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) :
    D.saturatedExitReading w i = D.cutMean i.succ +
      D.cutHalfLength i.succ * w (D.cell i).exitHalfGap (D.signedCutPosition i.succ) := by
  rw [saturatedExitReading, normalizedExitReading, mul_add, D.radius_mul_exitMean,
    D.cutHalfLength_exit, mul_assoc]

theorem saturatedEntryReading_eq (w : ℝ → ℝ → ℝ) (i : Fin (n + 1)) :
    D.saturatedEntryReading w i = D.cutMean i.castSucc +
      D.cutHalfLength i.castSucc * w (D.cell i).entrySupplement (D.signedCutPosition i.castSucc) := by
  rw [saturatedEntryReading, normalizedEntryReading, mul_add, D.radius_mul_entryMean,
    D.cutHalfLength_entry, mul_assoc]

@[simp] theorem saturatedExitReading_last (w : ℝ → ℝ → ℝ) :
    D.saturatedExitReading w (Fin.last n) = D.boundary.terminalDistance D.develop := by
  rw [saturatedExitReading, D.normalizedExitReading_last, D.radius_mul_exitMean, Fin.succ_last,
    D.cutMean_last]

@[simp] theorem saturatedEntryReading_zero (w : ℝ → ℝ → ℝ) :
    D.saturatedEntryReading w 0 = 0 := by
  rw [saturatedEntryReading, D.normalizedEntryReading_zero, D.radius_mul_entryMean,
    Fin.castSucc_zero, D.cutMean_zero]

theorem saturatedReading_increment_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (hw : Passes V w) (i : Fin (n + 1)) :
    D.saturatedExitReading w i - D.saturatedEntryReading w i ≤
      V * dist (D.mark i.castSucc : ℂ) (D.mark i.succ : ℂ) +
        (V - 1) * ((D.cell i).radius * D.meanDeficit i) := by
  rw [saturatedExitReading, saturatedEntryReading, ← mul_sub, D.piece_length_eq_markDistance,
    mul_left_comm V, mul_left_comm (V - 1), ← mul_add]
  exact mul_le_mul_of_nonneg_left (D.normalizedReading_increment_le ht hp hw i)
    (D.cell i).radius_pos.le

end AuxiliaryDevelopment

end DelaunayDirect.SaturatedPrice

end
noncomputable section


namespace DelaunayDirect.SaturatedPrice

open Real Set

variable {n M : ℕ} {V : ℝ} {w : ℝ → ℝ → ℝ}

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem exitHalfGap_castSucc (j : Fin n) :
    (D.cell j.castSucc).exitHalfGap = D.exitAngle j := by
  simp only [AuxiliaryCell.exitHalfGap, AuxiliaryCell.exitGap, D.d_internal, Option.elim_some,
    exitAngle, TerminalRefinement.oppositeAngle]

theorem entrySupplement_succ (j : Fin n) :
    (D.cell j.succ).entrySupplement = π - D.entryAngle j := by
  simp only [AuxiliaryCell.entrySupplement, AuxiliaryCell.entryGap, ← Fin.succ_castSucc,
    D.d_internal, Option.elim_some, entryAngle, TerminalRefinement.oppositeAngle]

theorem saturatedReading_drop_eq (w : ℝ → ℝ → ℝ) (j : Fin n) :
    D.saturatedExitReading w j.castSucc - D.saturatedEntryReading w j.succ =
      D.cutHalfLength j.castSucc.succ *
        (w (D.exitAngle j) (D.signedCutPosition j.castSucc.succ) -
          w (π - D.entryAngle j) (D.signedCutPosition j.castSucc.succ)) := by
  rw [D.saturatedExitReading_eq, D.saturatedEntryReading_eq, D.exitHalfGap_castSucc,
    D.entrySupplement_succ, ← Fin.succ_castSucc, add_sub_add_left_eq_sub, mul_sub]

theorem saturatedEntryReading_le_exitReading (hw : Passes V w) (j : Fin n)
    (hj : D.exitAngle j + D.entryAngle j ≤ π) :
    D.saturatedEntryReading w j.succ ≤ D.saturatedExitReading w j.castSucc := by
  have hb : π - D.entryAngle j ∈ Ioo 0 π :=
    ⟨sub_pos.mpr (D.entryAngle_mem j).2, sub_lt_self _ (D.entryAngle_mem j).1⟩
  rw [← sub_nonneg, D.saturatedReading_drop_eq]
  exact mul_nonneg (div_nonneg dist_nonneg zero_le_two)
    (sub_nonneg.mpr (hw.2.1 _ (D.signedCutPosition_mem _)
      (D.exitAngle_mem j) hb (le_sub_iff_add_le.mpr hj)))

theorem terminalDistance_add_drops_le (ht : D.SeparatorsTight) (hp : D.OuterPathsShortest)
    (hw : Passes V w) :
    D.boundary.terminalDistance D.develop +
      ∑ j : Fin n, (D.saturatedExitReading w j.castSucc - D.saturatedEntryReading w j.succ) ≤
        V + (V - 1) * ∑ i, (D.cell i).radius * D.meanDeficit i := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => D.saturatedReading_increment_le ht hp hw i)
  rwa [sum_reading_increments, D.saturatedExitReading_last, D.saturatedEntryReading_zero,
    sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum, D.sum_lengths, mul_one,
    ← Finset.mul_sum] at hs

theorem terminalDistance_le_of_passes (hlegal : D.WeaklyLegal) (ht : D.SeparatorsTight)
    (hp : D.OuterPathsShortest) (hw : Passes V w) :
    D.boundary.terminalDistance D.develop ≤
      V + (V - 1) * ∑ i, (D.cell i).radius * D.meanDeficit i := by
  refine le_trans (le_add_of_nonneg_right ?_) (D.terminalDistance_add_drops_le ht hp hw)
  exact Finset.sum_nonneg fun j _ =>
    sub_nonneg.mpr (D.saturatedEntryReading_le_exitReading hw j (hlegal j))

theorem sum_radius_mul_normalizedUpperLength :
    ∑ i, (D.cell i).radius * D.normalizedUpperLength i =
      D.boundary.walkLength D.develop D.boundary.upperPath.val := by
  rw [D.boundary.walkLength_upperPath]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem sum_radius_mul_normalizedLowerLength :
    ∑ i, (D.cell i).radius * D.normalizedLowerLength i =
      D.boundary.walkLength D.develop D.boundary.lowerPath.val := by
  rw [D.boundary.walkLength_lowerPath]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (D.cell i).radius_pos.ne'

theorem sum_radius_mul_meanLength (hp : D.OuterPathsShortest) :
    ∑ i, (D.cell i).radius * (D.normalizedUpperLength i + D.normalizedLowerLength i) / 2 =
      D.boundary.terminalDistance D.develop := by
  simp_rw [mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, D.sum_radius_mul_normalizedUpperLength,
    D.sum_radius_mul_normalizedLowerLength, hp.2, hp.1, add_self_div_two]

end AuxiliaryDevelopment

namespace AuxiliaryTest

variable {T : AuxiliaryTest n}

theorem RunSpacing.sum_radius_mul_meanDeficit_le (hs : T.RunSpacing M) (hM : 3 ≤ M)
    (hp : T.OuterPathsShortest) :
    ∑ i, (T.cell i).radius * T.meanDeficit i ≤ ((kappa M)⁻¹ - 1) * T.distance := by
  rw [distance, ← T.sum_radius_mul_meanLength hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (hs.meanDeficit_le hM i) (T.cell i).radius_pos.le).trans_eq ?_
  rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm]

theorem SelectionProperties.distance_le_of_passes (h : T.SelectionProperties M)
    (hM : 3 ≤ M) (hw : Passes V w) :
    T.distance ≤ V + (V - 1) * ((kappa M)⁻¹ - 1) * T.distance := by
  have hd := T.terminalDistance_le_of_passes (fun j => (T.strictlyLegal j).le)
    h.separatorsTight h.outerPathsShortest hw
  rw [mul_assoc (V - 1)]
  exact hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (h.runSpacing.sum_radius_mul_meanDeficit_le hM h.outerPathsShortest)
    (sub_nonneg.mpr hw.1.1)) V)

end AuxiliaryTest


end DelaunayDirect.SaturatedPrice

end
noncomputable section
namespace DelaunayDirect.SaturatedPrice
open Real Set

theorem bound_all {w : ℝ → ℝ → ℝ} (hw : Passes 1.5948 w) (B : ℕ) :
    (1.5949 : ℝ) ∈ upperBounds (auxiliaryDistances 200 B) := by
  induction B with
  | zero =>
    rw [auxiliaryDistances_zero]
    rintro x hx
    rw [mem_singleton_iff.mp hx]
    norm_num
  | succ B ih =>
    rintro x (rfl | ⟨n,T,hT,rfl⟩)
    · norm_num
    by_contra! h
    obtain ⟨r,hr,hd⟩ := exists_between h
    have hp : π/2 < (1.5949 : ℝ) := by linarith [Real.pi_lt_d2]
    have hs : auxiliarySupremum 200 B ≤ 1.5949 := csSup_le (auxiliaryDistances_nonempty 200 B) ih
    have ht : IsAuxiliaryThreshold 200 (B+1) r :=
      ⟨max_lt (hs.trans_lt hr) (hp.trans hr),n,T,hT,hd⟩
    obtain ⟨m,U,δ,hδ,hU,hu⟩ := ht.obtain_strict ⟨_,ih⟩ (by decide)
    have h2 := ht.two_le_cells hU.1
    letI : NeZero m := ⟨by omega⟩
    have he := (hU.selectionProperties hδ hu).distance_le_of_passes (by decide) hw
    have hb := (inv_kappa_sub_one_mem (M:=200) (by decide)).2
    have hsq : (π / (200 : ℝ)) ^ 2 ≤ (4 / (200 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by gcongr; exact pi_lt_four.le) _
    norm_num at hb
    have hk : (kappa 200)⁻¹ - 1 ≤ 1/10000 := by linarith only [hb,hsq]
    have hu' := hr.trans hu
    have hpos : 0 ≤ U.distance := le_trans (by norm_num) hu'.le
    linarith only [he,hu',mul_le_mul_of_nonneg_right hk hpos]

theorem bound_dev {w : ℝ → ℝ → ℝ} (hw : Passes 1.5948 w) {n : ℕ}
    (D : AuxiliaryDevelopment n) (hd : D.WeaklyLegal) :
    D.boundary.terminalDistance D.develop ≤ 1.5949 := by
  have h := bound_all hw (D.boundary.charge 200)
  rw [← upperBounds_weaklyLegalDistances] at h
  exact h (.inr ⟨n,D,hd,le_rfl,rfl⟩)

end DelaunayDirect.SaturatedPrice
end
noncomputable section
namespace DelaunayDirect.SaturatedPrice
open Real Set EuclideanGeometry AffineMap TerminalRefinement
open scoped Classical

def embedPlane : Point →ᵃⁱ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toLinearIsometry.toAffineIsometry

variable {S : Finset Point} {D : LegalDelaunay S} {X Q A B : S} {t : ℝ}

open SegmentNormalization in
private theorem transitDet_ne_of_notMem_line {S T A B : ℂ} {s : ℝ} (hab : A ≠ B)
    (hm : lineMap S T s ∈ openSegment ℝ A B) (hs : S ∉ line[ℝ, A, B]) :
    transitDet (T - S) (B - A) ≠ 0 := by
  intro hd
  have he : sideDet A B S = sideDet A B T := by
    rw [← sub_eq_zero, ← hd]
    simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
    ring
  have hz := sideDet_eq_zero_of_mem_line
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hm)).mem_affineSpan
  rw [sideDet_lineMap, ← he, ← add_mul, sub_add_cancel, one_mul] at hz
  have hy := im_sub_im A B A S
  rw [toUnit_source, Complex.zero_im, sub_zero, ← sideDet, hz, zero_div] at hy
  apply hs
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨(toUnit A B S).re, toUnit_injective hab ?_⟩
  rw [toUnit_lineMap hab]
  exact Complex.ext rfl hy.symm

theorem embedded_crossing (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (c : Crossing D X Q A B t) :
    TransverseCrossing (embedPlane X) (embedPlane Q) (embedPlane A) (embedPlane B) t := by
  have hm : lineMap (embedPlane X) (embedPlane Q) t ∈
      openSegment ℝ (embedPlane A) (embedPlane B) := by
    have hy := mem_segment_iff_wbtw.mpr c.onEdge.1
    rw [openSegment_eq_image_lineMap]
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨u,hu,he⟩ := hy
    have hl : 0 < u := lt_of_le_of_ne hu.1 (by
      intro hz
      rw [← hz,lineMap_apply_zero] at he
      exact c.onEdge.2.1 he.symm)
    have hr : u < 1 := lt_of_le_of_ne hu.2 (by
      intro hz
      rw [hz,lineMap_apply_one] at he
      exact c.onEdge.2.2 he.symm)
    refine ⟨u,⟨hl,hr⟩,?_⟩
    exact (embedPlane.toAffineMap.apply_lineMap (A : Point) (B : Point) u).symm.trans
      ((congrArg embedPlane he).trans (embedPlane.toAffineMap.apply_lineMap (X : Point) (Q : Point) t))
  refine ⟨c.fraction,hm,transitDet_ne_of_notMem_line
    (embedPlane.injective.ne (Subtype.coe_ne_coe.mpr c.edge.ne)) hm ?_⟩
  intro hx
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  apply (c.transverse h hne).1.left_notMem
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨u,embedPlane.injective ((embedPlane.toAffineMap.apply_lineMap _ _ u).trans hu)⟩

def slotVertex (u : FaceExit D) : Fin 3 → S := ![u.A,u.B,u.X]

def slotFace (u : FaceExit D) : Affine.Triangle ℝ ℂ where
  points := ![embedPlane u.A,embedPlane u.B,embedPlane u.X]
  independent := by
    apply affineIndependent_iff_not_collinear_set.mpr
    have hn := D.not_collinear_of_triangle u.edgeAB u.edgeXB.symm u.edgeXA.symm
    simpa only [collinear_iff_eq_or_eq_or_sin_eq_zero, embedPlane.map_eq_iff,
      embedPlane.angle_map] using hn

theorem slotVertex_face (u : FaceExit D) (k : Fin 3) :
    embedPlane (slotVertex u k) = (slotFace u).points k := by fin_cases k <;> rfl

theorem slotEdge (u : FaceExit D) (k l : Fin 3) (h : k ≠ l) :
    D.graph.Adj (slotVertex u k) (slotVertex u l) := by
  fin_cases k <;> fin_cases l <;> first
    | exact (h rfl).elim
    | exact u.edgeAB
    | exact u.edgeAB.symm
    | exact u.edgeXA
    | exact u.edgeXA.symm
    | exact u.edgeXB
    | exact u.edgeXB.symm

theorem slotOrder {u v : FaceExit D} (h : Transit u v) :
    ∃ e : Equiv.Perm (Fin 3), (∀ k, k ≠ 2 → slotVertex v (e k) = slotVertex u k) ∧
      TrianglePath.hingeAngle (slotFace v) e = v.entryAngle := by
  rcases Sym2.eq_iff.mp h.shared with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨Equiv.swap 1 2,?_,?_⟩
    · intro k hk
      fin_cases k
      · exact a.symm
      · exact b.symm
      · exact (hk rfl).elim
    · exact embedPlane.angle_map _ _ _
  · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2),?_,?_⟩
    · intro k hk
      fin_cases k
      · exact a.symm
      · exact b.symm
      · exact (hk rfl).elim
    · exact (embedPlane.angle_map (v.X : Point) v.B v.A).trans (angle_comm _ _ _)

theorem triangle_bound {P T : ℂ} {n : ℕ} (L : TrianglePath P T n) (hl : L.Legal)
    {w : ℝ → ℝ → ℝ} (hw : Passes 1.5948 w)
    (v : Fin (n+1) → Fin 3 → S) (hv : L.Compatible v)
    (hp : ∀ i k, embedPlane (v i k) = (L.face i).points k)
    (he : ∀ i k l, k ≠ l → D.graph.Adj (v i k) (v i l))
    {f : S → ℝ} (hf : Admissible D f) :
    f (v 0 L.start) - f (v (Fin.last n) L.finish) ≤ 1.5949 * dist P T := by
  let g := fun x => f (hv.glue x) / dist P T
  have h : L.development.boundary.SideAdmissible L.development.develop g := by
    apply (TrianglePath.sideAdmissible_iff_of_vertex (P:=L) (h:=fun i k => f (v i k))
      (g:=g) (fun i k => by simp only [g,hv.glue_vertex])).mpr
    intro i k l hk
    rw [← hp,← hp,embedPlane.dist_map,abs_sub_comm]
    exact hf (he i k l hk)
  have hm := (h.le_d_H L.development.boundary.source L.development.boundary.target).trans
    (bound_dev hw _ hl.weaklyLegal)
  simp only [g,hv.glue_source,hv.glue_target,← sub_div] at hm
  exact (div_le_iff₀ (dist_pos.mpr L.ne)).mp ((le_abs_self _).trans hm)

theorem chain_bound {w : ℝ → ℝ → ℝ} (hw : Passes 1.5948 w)
    (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) {f : S → ℝ} (hf : Admissible D f) :
    f X - f Q ≤ 1.5949 * dist X Q := by
  obtain ⟨n,⟨s⟩⟩ := exists_orderedCuts h hne
  obtain ⟨a,d,hd⟩ := s.exists_subdivision_with_crossings h hne
  choose e hsh hang using fun i => slotOrder (d.transit i)
  have hs : (d.cut 0).X = X := by rw [d.first]; rfl
  have ht := (hd _).terminal rfl
  let L : TrianglePath (embedPlane X) (embedPlane Q) n :=
    { ne := embedPlane.injective.ne (Subtype.coe_ne_coe.mpr h.1)
      face := fun i => slotFace (d.cut i)
      start := 2
      finish := 1
      source := congrArg (fun v : S => embedPlane v) hs
      target := congrArg (fun v : S => embedPlane v) ht
      exitOrder := fun _ => Equiv.refl _
      entryOrder := e
      shared := by
        intro i k hk
        change (slotFace _).points (e i k) = (slotFace _).points k
        rw [← slotVertex_face,← slotVertex_face,hsh i k hk]
      u := fun j => s.fraction j.castSucc
      ordered := fun _ _ h => s.fraction.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h)
      crossing := fun j => embedded_crossing h hne
        ((hd _).crossing j.castSucc_ne_last).1 }
  have hl : L.Legal := by
    intro j
    have hq : TrianglePath.hingeAngle (slotFace (d.cut j.castSucc)) (Equiv.refl _) =
        (d.cut j.castSucc).exitAngle :=
      embedPlane.angle_map ((d.cut j.castSucc).A : Point) (d.cut j.castSucc).X (d.cut j.castSucc).B
    exact (congrArg₂ (· + ·) hq (hang j)).trans_le (d.transit j).legal
  have hh := triangle_bound L hl hw (fun i => slotVertex (d.cut i)) hsh
    (fun i => slotVertex_face _) (fun i => slotEdge _) hf
  change f (d.cut 0).X - f (d.cut (Fin.last n)).B ≤
    1.5949 * dist (embedPlane X) (embedPlane Q) at hh
  rwa [hs,ht,embedPlane.dist_map] at hh

theorem graph_bound {w : ℝ → ℝ → ℝ} (hw : Passes 1.5948 w)
    {f : S → ℝ} (hf : Admissible D f) (p q : S) :
    f p - f q ≤ 1.5949 * dist p q := by
  by_cases hpq : p = q
  · simp [hpq]
  refine Consecutive.induction (F:=fun p q => f p - f q ≤ 1.5949 * dist p q) ?_ ?_ hpq
  · intro x y h
    by_cases hxy : D.graph.Adj x y
    · exact ((le_abs_self _).trans (hf hxy)).trans
        (le_mul_of_one_le_left dist_nonneg (by norm_num))
    exact chain_bound hw h hxy hf
  · intro x z y h h₁ h₂
    have hd : dist x z + dist z y = dist x y := h.wbtw.dist_add_dist
    linarith only [h₁,h₂,hd]

end DelaunayDirect.SaturatedPrice
end

open DelaunayDirect DelaunayDirect.TerminalRefinement DelaunayDirect.SaturatedPrice
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_sharp_plane_spanner_stretch_factor_R1_H2_R1.H3 := by
  intro w hw
  have hpass : Passes 1.5948 w := by
    refine ⟨by constructor <;> norm_num,hw.1,?_⟩
    intro σ τ e b hh
    exact hw.2 σ τ e b hh.nonneg hh.lt hh.le_pi hh.left_sign hh.right_sign hh.gap
  intro S hS G hG f h x y
  obtain ⟨a,b,c,d⟩ := hG
  let D : LegalDelaunay S := ⟨hS,G,a,b,c,d⟩
  have hf : Admissible D f := by
    intro u v e
    exact abs_sub_le_iff.mpr ⟨h u v e, (h v u e.symm).trans_eq (dist_comm _ _)⟩
  exact graph_bound hpass hf x y

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Ramulus Authors

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
