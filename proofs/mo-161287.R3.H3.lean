import OMAReductions.R_mo_161287_R3

open OMA.S_mo_161287 SimpleGraph

/-
实平面地图的定义和初等拓扑引理取自 corun1024/4ct 的 RealPlane 与 RealPlaneMathlib。
https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885

MIT License

Copyright (c) 2026 Chris Emery

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

--------------------------------------------------------------------------

CREDITS

This software follows the structure of, and contains data translated
mechanically from, the Coq proof of the Four Colour Theorem by Georges
Gonthier and Benjamin Werner (rocq-community/fourcolor), which is distributed
under the CeCILL-B Free Software Licence Agreement (http://www.cecill.info).
No Coq source text is copied here.  The translated data is
`FourColor/Configurations.lean` (from `configurations.v`), the presentation
scripts `FourColor/Present*.lean` (from `present*.v`), and the quiz data
computed from the configurations; each of those modules names its origin in
its header.

CeCILL-B article 5.3.2 permits distribution under a licence other than
CeCILL-B provided the credits required by its article 5.3.4 are given.  This
notice is that credit, and it must be preserved in redistributions of this
software, modified or not, along with the copyright notice above.

Reference: G. Gonthier, "Formal Proof - The Four-Color Theorem", Notices of
the AMS 55 (11), 2008.

-/
namespace FourColor

abbrev Point := ℝ × ℝ

abbrev Region := Set Point

abbrev PlaneMap := Point → Region

structure Rect where
  x₀ : ℝ
  x₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ

def Rect.toRegion (r : Rect) : Region :=
  {z | r.x₀ < z.1 ∧ z.1 < r.x₁ ∧ r.y₀ < z.2 ∧ z.2 < r.y₁}

instance : CoeFun Rect (fun _ => Point → Prop) := ⟨fun r z => z ∈ r.toRegion⟩

def IsOpenRegion (r : Region) : Prop :=
  ∀ z ∈ r, ∃ u : Rect, z ∈ u.toRegion ∧ u.toRegion ⊆ r

def regionClosure (r : Region) : Region :=
  {z | ∀ u : Region, IsOpenRegion u → z ∈ u → (r ∩ u).Nonempty}

def IsConnectedRegion (r : Region) : Prop :=
  ∀ u v : Region, IsOpenRegion u → IsOpenRegion v → r ⊆ u ∪ v →
    (u ∩ r).Nonempty → (v ∩ r).Nonempty → (u ∩ v).Nonempty

theorem isOpen_rect (u : Rect) : IsOpen u.toRegion := by
  have : u.toRegion = (Set.Ioo u.x₀ u.x₁) ×ˢ (Set.Ioo u.y₀ u.y₁) := by
    ext z
    simp only [Rect.toRegion, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo]
    tauto
  rw [this]
  exact (isOpen_Ioo).prod isOpen_Ioo

theorem isOpenRegion_iff (r : Region) : IsOpenRegion r ↔ IsOpen r := by
  constructor
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨u, hzu, hur⟩ := h z hz
    exact ⟨u.toRegion, hur, isOpen_rect u, hzu⟩
  · intro h z hz
    rw [isOpen_prod_iff] at h
    obtain ⟨s, t, hs, ht, hzs, hzt, hst⟩ := h z.1 z.2 hz
    obtain ⟨a, b, hab, habs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hzs)
    obtain ⟨c, d, hcd, hcdt⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht.mem_nhds hzt)
    refine ⟨⟨a, b, c, d⟩, ⟨hab.1, hab.2, hcd.1, hcd.2⟩, ?_⟩
    rintro w ⟨hw1, hw2, hw3, hw4⟩
    exact hst ⟨habs ⟨hw1, hw2⟩, hcdt ⟨hw3, hw4⟩⟩

theorem regionClosure_eq (r : Region) : regionClosure r = closure r := by
  ext z
  simp only [regionClosure, Set.mem_ofPred_eq, mem_closure_iff]
  constructor
  · intro h u hu hzu
    have hm := h u ((isOpenRegion_iff u).mpr hu) hzu
    rwa [Set.inter_comm] at hm
  · intro h u hu hzu
    have hm := h u ((isOpenRegion_iff u).mp hu) hzu
    rwa [Set.inter_comm] at hm

structure PlainMap (m : PlaneMap) : Prop where
  symm : ∀ z₁ z₂, z₂ ∈ m z₁ → z₁ ∈ m z₂
  trans : ∀ z₁ z₂, z₂ ∈ m z₁ → m z₂ ⊆ m z₁

def cover (m : PlaneMap) : Region := {z | z ∈ m z}

def Submap (m₁ m₂ : PlaneMap) : Prop := ∀ z, m₁ z ⊆ m₂ z

def AtMostRegions (n : ℕ) (m : PlaneMap) : Prop :=
  ∃ f : ℕ → Point, ∀ z ∈ cover m, ∃ i < n, z ∈ m (f i)

structure SimpleMap (m : PlaneMap) : Prop where
  plain : PlainMap m
  isOpen : ∀ z, IsOpenRegion (m z)
  isConnected : ∀ z, IsConnectedRegion (m z)

structure FiniteSimpleMap (m : PlaneMap) : Prop where
  simple : SimpleMap m
  finite : ∃ n, AtMostRegions n m

def border (m : PlaneMap) (z₁ z₂ : Point) : Region :=
  regionClosure (m z₁) ∩ regionClosure (m z₂)

def cornerMap (m : PlaneMap) (z : Point) : PlaneMap :=
  fun z₁ => {z₂ | z₂ ∈ m z₁ ∧ z ∈ regionClosure (m z₁)}

def notCorner (m : PlaneMap) : Region := {z | AtMostRegions 2 (cornerMap m z)}

def Adjacent (m : PlaneMap) (z₁ z₂ : Point) : Prop :=
  z₂ ∉ m z₁ ∧ (notCorner m ∩ border m z₁ z₂).Nonempty

structure Coloring (m k : PlaneMap) : Prop where
  plain : PlainMap k
  cover_subset : cover k ⊆ cover m
  consistent : Submap m k
  adjacent : ∀ z₁ z₂, Adjacent m z₁ z₂ → z₂ ∉ k z₁

def ColorableWith (n : ℕ) (m : PlaneMap) : Prop :=
  ∃ k, Coloring m k ∧ AtMostRegions n k

def FourColorTheorem : Prop := ∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m

def FourColorTheoremFinite : Prop :=
  ∀ m : PlaneMap, FiniteSimpleMap m → ColorableWith 4 m

end FourColor

namespace FourColor

theorem isConnectedRegion_of_isPreconnected {r : Region} (h : IsPreconnected r) :
    IsConnectedRegion r := by
  intro u v hu hv hsub hur hvr
  obtain ⟨z, -, hzu, hzv⟩ := h u v ((isOpenRegion_iff u).mp hu) ((isOpenRegion_iff v).mp hv)
    hsub (by obtain ⟨z, hz⟩ := hur; exact ⟨z, hz.2, hz.1⟩)
    (by obtain ⟨z, hz⟩ := hvr; exact ⟨z, hz.2, hz.1⟩)
  exact ⟨z, hzu, hzv⟩

end FourColor

namespace OMA.Independence
open FourColor Set Metric
variable {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Plane}
variable {a b c d : Fin n}

private def xy (z : Plane) : Point := (z 0, z 1)

private theorem xy_inj : Function.Injective xy := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private noncomputable def traceEdge (p : Fin n → Plane) (a b : Fin n) (t : ℝ) : Point :=
  xy (AffineMap.lineMap (p a) (p b) t)

private theorem trace_cont (p : Fin n → Plane) (a b : Fin n) :
    Continuous (traceEdge p a b) :=
  (show Continuous xy by unfold xy; fun_prop).comp AffineMap.lineMap_continuous

private theorem trace_zero (p : Fin n → Plane) (a b : Fin n) :
    traceEdge p a b 0 = xy (p a) := by simp [traceEdge]

private theorem trace_half (p : Fin n → Plane) (a b : Fin n) :
    traceEdge p a b (1/2) = traceEdge p b a (1/2) := by
  unfold traceEdge
  rw [← AffineMap.lineMap_apply_one_sub (p a) (p b)]
  norm_num

-- 每个顶点的闭星形由顶点和相邻边靠近它的一半组成。
private def rays (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (a : Fin n) : Region :=
  {xy (p a)} ∪ ⋃ b : {b // G.Adj a b}, traceEdge p a b '' Icc 0 (1/2)

private theorem rays_closed (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (a : Fin n) :
    IsClosed (rays G p a) :=
  isClosed_singleton.union (isClosed_iUnion_of_finite fun b =>
    (isCompact_Icc.image (trace_cont p a b)).isClosed)

private theorem root_mem (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (a : Fin n) :
    xy (p a) ∈ rays G p a := Or.inl rfl

private theorem ray_mem (p : Fin n → Plane) (h : G.Adj a b)
    {t : ℝ} (ht : t ∈ Icc 0 (1/2)) : traceEdge p a b t ∈ rays G p a :=
  Or.inr (mem_iUnion.mpr ⟨⟨b,h⟩, t, ht, rfl⟩)

private theorem internal_ne_vertex (hp : PlaneDrawing G p) (h : G.Adj a b)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (v : Fin n) : traceEdge p a b t ≠ xy (p v) := by
  intro he
  have eq : AffineMap.lineMap (p a) (p b) t = p v := xy_inj he
  have inj : Function.Injective (AffineMap.lineMap (p a) (p b) : ℝ → Plane) :=
    AffineMap.lineMap_injective ℝ (hp.1.ne h.ne)
  have hva : v ≠ a := by
    rintro rfl
    exact ht.1.ne' (inj (by rw [eq, AffineMap.lineMap_apply_zero]))
  have hvb : v ≠ b := by
    rintro rfl
    exact ht.2.ne (inj (by rw [eq, AffineMap.lineMap_apply_one]))
  apply hp.2.1 a b v h hva hvb
  rw [← eq]
  exact lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self ht)

private theorem rays_cases {x : Point} (hx : x ∈ rays G p a) :
    x = xy (p a) ∨ ∃ b, G.Adj a b ∧ ∃ t ∈ Ioc (0 : ℝ) (1/2), traceEdge p a b t = x := by
  rcases hx with h | h
  · exact Or.inl h
  obtain ⟨⟨b,hb⟩, t, ⟨ht, ht'⟩, rfl⟩ := mem_iUnion.mp h
  rcases ht.eq_or_lt with rfl | ht
  · exact Or.inl (trace_zero _ _ _)
  · exact Or.inr ⟨b,hb,t,⟨ht,ht'⟩,rfl⟩

private theorem inside {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) : t ∈ Ioo (0 : ℝ) 1 :=
  ⟨ht.1, ht.2.trans_lt (by norm_num)⟩

private theorem root_unique (hp : PlaneDrawing G p) (hx : xy (p a) ∈ rays G p c) :
    a = c := by
  rcases rays_cases hx with he | ⟨d,hcd,t,ht,he⟩
  · exact hp.1 (xy_inj he)
  · exact (internal_ne_vertex hp hcd (inside ht) a he).elim

private theorem rays_overlap (hp : PlaneDrawing G p) (h : G.Adj a b)
    {t : ℝ} (ht : t ∈ Ioc 0 (1/2)) (hne : c ≠ a)
    (hx : traceEdge p a b t ∈ rays G p c) : c = b ∧ t = 1/2 := by
  rcases rays_cases hx with he | ⟨d,hcd,u,hu,he⟩
  · exact (internal_ne_vertex hp h (inside ht) c he).elim
  have eq : AffineMap.lineMap (p c) (p d) u = AffineMap.lineMap (p a) (p b) t := xy_inj he
  have heq : s(c,d) = s(a,b) := by
    by_contra hne'
    apply Set.disjoint_left.mp (hp.2.2 c d a b hcd h hne')
      (lineMap_mem_openSegment ℝ (p c) (p d) (inside hu))
    rw [eq]
    exact lineMap_mem_openSegment ℝ _ _ (inside ht)
  rcases Sym2.eq_iff.mp heq with hh | ⟨rfl,rfl⟩
  · exact (hne hh.1).elim
  rw [← AffineMap.lineMap_apply_one_sub] at eq
  have he' := AffineMap.lineMap_injective ℝ (hp.1.ne h.ne) eq
  exact ⟨rfl, by linarith [ht.2, hu.2]⟩

-- 取严格 Voronoi 区域中包含原顶点的连通分支，保证地图的区域开且连通。
private def nearStar (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (a : Fin n) : Region :=
  ⋂ c : {c : Fin n // c ≠ a}, {x | infDist x (rays G p a) < infDist x (rays G p c)}

private def cell (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (a : Fin n) : Region :=
  connectedComponentIn (nearStar G p a) (xy (p a))

private theorem cell_open (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (a : Fin n) :
    IsOpen (cell G p a) := by
  apply IsOpen.connectedComponentIn
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)

private theorem strict_dist {x : Point} (hx : x ∈ cell G p a) (h : c ≠ a) :
    infDist x (rays G p a) < infDist x (rays G p c) :=
  mem_iInter.mp (connectedComponentIn_subset (nearStar G p a) (xy (p a)) hx) ⟨c,h⟩

private theorem cell_unique {x : Point} (ha : x ∈ cell G p a) (hb : x ∈ cell G p b) :
    a = b := by
  by_contra h
  exact (strict_dist ha (Ne.symm h)).not_ge (strict_dist hb h).le

private theorem unique_near {x : Point} (ha : x ∈ rays G p a)
    (hu : ∀ c, c ≠ a → x ∉ rays G p c) : x ∈ nearStar G p a := by
  refine mem_iInter.mpr fun c => ?_
  change infDist x (rays G p a) < infDist x (rays G p c.val)
  rw [infDist_zero_of_mem ha]
  apply (infDist_pos_iff_notMem_closure ⟨_, root_mem G p c.val⟩).mp
  rw [(rays_closed G p c.val).closure_eq]
  exact hu c.val c.property

private theorem root_cell (hp : PlaneDrawing G p) (a : Fin n) : xy (p a) ∈ cell G p a :=
  mem_connectedComponentIn (unique_near (root_mem G p a)
    fun _ hc hx => hc (root_unique hp hx).symm)

private theorem half_closure (hp : PlaneDrawing G p) (h : G.Adj a b) :
    traceEdge p a b (1/2) ∈ closure (cell G p a) := by
  let S := Ico (0 : ℝ) (1/2)
  have hsub : traceEdge p a b '' S ⊆ nearStar G p a := by
    rintro _ ⟨t, ⟨ht,ht'⟩, rfl⟩
    refine unique_near (ray_mem p h ⟨ht,ht'.le⟩) ?_
    intro c hc hx
    rcases ht.eq_or_lt with rfl | ht
    · rw [trace_zero] at hx
      exact hc (root_unique hp hx).symm
    · exact ht'.ne (rays_overlap hp h ⟨ht,ht'.le⟩ hc hx).2
  have hcon : IsPreconnected (traceEdge p a b '' S) :=
    isPreconnected_Ico.image _ (trace_cont p a b).continuousOn
  have hz : xy (p a) ∈ traceEdge p a b '' S := ⟨0, ⟨le_rfl,by norm_num⟩,trace_zero _ _ _⟩
  apply closure_mono (hcon.subset_connectedComponentIn hz hsub)
  apply image_closure_subset_closure_image (trace_cont p a b)
  refine ⟨1/2, ?_, rfl⟩
  rw [show S = Ico (0 : ℝ) (1/2) from rfl, closure_Ico (by norm_num : (0 : ℝ) ≠ 1/2)]
  exact ⟨by norm_num,le_rfl⟩

private theorem corner_exclusion (hp : PlaneDrawing G p) (h : G.Adj a b)
    (hx : traceEdge p a b (1/2) ∈ closure (cell G p c)) : c = a ∨ c = b := by
  by_cases hc : c = a
  · exact Or.inl hc
  have hle : closure (cell G p c) ⊆
      {x | infDist x (rays G p c) ≤ infDist x (rays G p a)} :=
    closure_minimal (fun _ hz => (strict_dist hz (Ne.symm hc)).le)
      (isClosed_le (continuous_infDist_pt _) (continuous_infDist_pt _))
  have hx' : infDist (traceEdge p a b (1/2)) (rays G p c) ≤
      infDist (traceEdge p a b (1/2)) (rays G p a) := hle hx
  rw [infDist_zero_of_mem (ray_mem p h (t := 1/2) ⟨by norm_num,le_rfl⟩)] at hx'
  have hmem := (mem_closure_iff_infDist_zero ⟨_, root_mem G p c⟩).mpr
    (le_antisymm hx' infDist_nonneg)
  rw [(rays_closed G p c).closure_eq] at hmem
  exact Or.inr (rays_overlap hp h ⟨by norm_num,le_rfl⟩ hc hmem).1

private def regions (G : SimpleGraph (Fin n)) (p : Fin n → Plane) : PlaneMap :=
  fun x => {y | ∃ a, x ∈ cell G p a ∧ y ∈ cell G p a}

private theorem region_eq {x : Point} (hx : x ∈ cell G p a) :
    regions G p x = cell G p a := by
  ext y
  constructor
  · rintro ⟨b,hb,hy⟩
    rwa [cell_unique hx hb]
  · exact fun hy => ⟨a,hx,hy⟩

private theorem finite_regions (hp : PlaneDrawing G p) : FiniteSimpleMap (regions G p) := by
  have hc (x : Point) : IsOpen (regions G p x) ∧ IsPreconnected (regions G p x) := by
    by_cases h : ∃ a, x ∈ cell G p a
    · obtain ⟨a,ha⟩ := h
      rw [region_eq ha]
      exact ⟨cell_open _ _ _, isPreconnected_connectedComponentIn⟩
    · have he : regions G p x = ∅ := Set.eq_empty_of_forall_notMem
        fun _ ⟨a,ha,_⟩ => h ⟨a,ha⟩
      rw [he]
      exact ⟨isOpen_empty, isPreconnected_empty⟩
  refine ⟨⟨⟨?_,?_⟩,fun z => (isOpenRegion_iff _).mpr (hc z).1,
    fun z => isConnectedRegion_of_isPreconnected (hc z).2⟩, ?_⟩
  · rintro _ _ ⟨a,hx,hy⟩
    exact ⟨a,hy,hx⟩
  · rintro _ _ ⟨a,hx,hy⟩
    rw [region_eq hx, region_eq hy]
  · refine ⟨n, fun i => if h : i < n then xy (p ⟨i,h⟩) else (0,0), ?_⟩
    rintro z ⟨a,ha,_⟩
    refine ⟨a.val,a.isLt,?_⟩
    simp only [dif_pos a.isLt,Fin.eta]
    exact ⟨a,root_cell hp a,ha⟩

private theorem drawing_adjacent (hp : PlaneDrawing G p) (h : G.Adj a b) :
    Adjacent (regions G p) (xy (p a)) (xy (p b)) := by
  have ha := root_cell hp a
  have hb := root_cell hp b
  have hu : traceEdge p a b (1/2) ∈ regionClosure (regions G p (xy (p a))) := by
    rw [region_eq ha,regionClosure_eq]
    exact half_closure hp h
  have hv : traceEdge p a b (1/2) ∈ regionClosure (regions G p (xy (p b))) := by
    rw [region_eq hb,regionClosure_eq,trace_half]
    exact half_closure hp h.symm
  refine ⟨?_, traceEdge p a b (1/2), ?_, hu, hv⟩
  · rw [region_eq ha]
    exact fun hh => h.ne (cell_unique hh hb)
  · refine ⟨fun i => if i = 0 then xy (p a) else xy (p b), ?_⟩
    rintro z ⟨⟨c,hc,_⟩,hz⟩
    rw [region_eq hc,regionClosure_eq] at hz
    rcases corner_exclusion hp h hz with hca | hcb
    · subst c
      exact ⟨0,by decide,⟨a,ha,hc⟩,hu⟩
    · subst c
      exact ⟨1,by decide,⟨b,hb,hc⟩,hv⟩

end OMA.Independence

open OMA.Independence FourColor

theorem OMA.solution : OMA.R_mo_161287_R3.H3 := by
  intro n G p hp
  obtain ⟨hs,hf⟩ := finite_regions hp
  refine ⟨fun a => xy (p a), regions G p, fun a => ⟨a,root_cell hp a,root_cell hp a⟩, hs.plain.symm, hs.plain.trans, ?_, hf, ?_⟩
  · intro z
    by_cases h : ∃ a, z ∈ cell G p a
    · obtain ⟨a,ha⟩ := h
      rw [region_eq ha]
      exact ⟨cell_open _ _ _, isPreconnected_connectedComponentIn⟩
    · have he : regions G p z = ∅ := Set.eq_empty_of_forall_notMem
        fun _ ⟨a,ha,_⟩ => h ⟨a,ha⟩
      rw [he]
      exact ⟨isOpen_empty, isPreconnected_empty⟩
  · intro a b hab
    obtain ⟨h, z, ⟨u,hu⟩, ha, hb⟩ := drawing_adjacent hp hab
    rw [regionClosure_eq] at ha hb
    refine ⟨h,z,⟨u,?_⟩,ha,hb⟩
    rintro y ⟨hy, hz⟩
    obtain ⟨i,hi,hiy,hiz⟩ := hu y ⟨hy,by rwa [regionClosure_eq]⟩
    exact ⟨i,hi,hiy,by rwa [← regionClosure_eq]⟩
