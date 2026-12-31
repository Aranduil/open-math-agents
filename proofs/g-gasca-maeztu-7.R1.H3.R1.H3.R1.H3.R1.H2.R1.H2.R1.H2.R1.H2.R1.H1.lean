import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Locating the users of a seven-node carrier

Counting incidences leaves three profiles. To exclude the last one,
compare sextics on disjoint six-node carriers. Two shared carriers
determine the restrictions up to scale. Five common zeros on a third
then fill its last mark. A quartic and a sextic cannot share 24 nodes
here, by the degree-seven interpolation rank.

When a repeated node lies on the seven-node carrier, use a cubic
through the six exterior nodes and three private nodes to relate the
three other fundamental products. The resulting spare factor and the
residual conic force a third active six. The same rank test applies.

Interpolation, growth, line usage and arrangement estimates are
adapted from #394584 by @drdedge (Apache-2.0). Original degree-seven
statement by @thatoneguy006.
-/
section

section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u: Equation) (p: Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X: Finset Point) (u: Equation) := X.filter (through u)
theorem cover_eq {X: Finset Point} {x: Point} {L: Fin 7 → Equation}
    (cover: ∀ p ∈ X, (∃ i, through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, lineSet, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d: ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p: Point): Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u: Equation): Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u: Equation) (p: Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u: Equation): (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d: ℕ): Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d: ℕ) (m: Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d: ℕ): ↥(exps d) ≃ (Σ i: Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e: j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d: ℕ): Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let: Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def samples (A: Finset Point) (d: ℕ): DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n: ℕ} {A: Finset Point} (h: IsGC n A) (x: ↥A) :
    ∃ q: DSpace n, ∀ y: ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i: Fin n, form (L i)
  have degree: F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ: Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx: valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z: valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n: ℕ} {A: Finset Point} (h: IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x: ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n: ℕ} {A: Finset Point} (h: IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n: ℕ} {A: Finset Point} (h: IsGC n A) (f: Curve)
    (hd: f.totalDegree ≤ n) (hv: ∀ p ∈ A, valAt p f = 0): f = 0 := by
  let g: DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z: g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d: ℕ) (A: Finset Point) (h: A.card < (d+2)*(d+1)/2) :
    ∃ f: Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj: Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem off_curve {n d: ℕ} {A: Finset Point} (h: IsGC n A)
    (hd: d ≤ n) {f: Curve} (hf: f ≠ 0) (deg: f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card := by
  by_contra! small
  obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z: valAt p f = 0
  · rw [z, zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩), mul_zero]
theorem curve_capacity {n d: ℕ} {A: Finset Point} (h: IsGC n A)
    (hd: d ≤ n) {f: Curve} (hf: f ≠ 0) (deg: f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem form_ne_zero {u: Equation} (hu: u.1 ≠ 0 ∨ u.2.1 ≠ 0): form u ≠ 0 := by
  intro z
  have hv (p: Point): through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
theorem union_capacity {n: ℕ} {A: Finset Point} (h: IsGC n A)
    {ι: Type} (s: Finset ι) (L: ι → Equation)
    (good: ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e: s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2 := by
  let f := ∏ i ∈ s, form (L i)
  have nn: f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree: f.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A: Finset Point} (h: IsGC 7 A)
    {x: Point} (hx: x ∈ A) {L: Fin 7 → Equation}
    (good: ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov: ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x)
    (i: Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card := by
  let B := (univ.erase i).biUnion fun j => lineSet A (L j)
  have en: (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b: B.card ≤ 33 := by unfold B; omega
  have ss: B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q: (A.erase x) \ B ⊆ lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j,z⟩ := (cov y ha).mpr ne
    have ji: j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u: Equation): Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S: Finset Point): Prop := ∃ u: Equation, proper u ∧ S = lineSet A u
def Capped (A: Finset Point) (k: ℕ): Prop :=
  ∀ u: Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S: Finset Point} (h: IsLine A S): S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S: Finset Point} (h: IsLine A S) {k: ℕ} (cap: Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v: Equation} {x y: Point} (ne: x ≠ y)
    (hx: through u x) (hy: through u y) (gx: through v x) (gy: through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v: Equation} {x y z: Point} (g: proper u) (ne: x ≠ y)
    (hx: through u x) (hy: through u y) (gx: through v x) (gy: through v y)
    (hz: through u z): through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T: Finset Point} (h: IsLine A S) (g: IsLine A T)
    (ne: S ≠ T): (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A: Finset Point) (x: Point) (S: Finset (Finset Point)): Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
theorem cover_as_sets {A: Finset Point} (h: IsGC 7 A) {x: Point} (hx: x ∈ A)
    {L: Fin 7 → Equation} (good: ∀ i, proper (L i))
    (cov: ∀ p ∈ A, (∃ i, through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))) := by
  have inj: Function.Injective (fun i => lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub: lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)) := by
      exact fun a ha => mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩, eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A: Finset Point} (h: IsGC 7 A) {x: Point} (hx: x ∈ A) :
    ∃ S, IsCover A x S := by
  obtain ⟨L,good,cov⟩ := h.2 x hx
  exact ⟨_,cover_as_sets (L := L) h hx good cov⟩
def users (A: Finset Point) (S: Point → Finset (Finset Point)) (l: Finset Point) :=
  A.filter fun y => l ∈ S y
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def restrictLine (m b: ℝ): Curve →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
def I (R: Finset Point) (d: ℕ): Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
def V (m b: ℝ) (R: Finset Point) (d: ℕ): Submodule ℝ (Polynomial ℝ) :=
  (I R d).map ((restrictLine m b).toLinearMap.comp (DSpace d).subtype)
theorem mem_I {R: Finset Point} {d: ℕ} {f: DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
theorem mem_V {m b: ℝ} {R: Finset Point} {d: ℕ} {p: Polynomial ℝ} :
    p ∈ V m b R d ↔ ∃ f: Curve, f.totalDegree ≤ d ∧
      (∀ x ∈ R, valAt x f = 0) ∧ restrictLine m b f = p := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp f.property,mem_I.mp hf,e⟩
  · rintro ⟨f,hf,z,e⟩
    exact ⟨⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf⟩,mem_I.mpr z,e⟩
instance V_finite (m b: ℝ) (R: Finset Point) (d: ℕ) :
    Module.Finite ℝ (V m b R d) := by
  unfold V
  infer_instance
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def residualProduct (S: Point → Finset (Finset Point)) (l: Finset Point)
    (u: Finset Point → Equation) (y: Point): Curve :=
  ∏ t ∈ (S y).erase l, form (u t)
theorem residual_separator {A: Finset Point} {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {l: Finset Point}
    {u: Finset Point → Equation} (line: ∀ t, IsLine A t → t = lineSet A (u t))
    {y: Point} (hy: y ∈ users A S l) :
    (residualProduct S l u y).totalDegree ≤ 6 ∧ valAt y (residualProduct S l u y) ≠ 0 ∧
      ∀ x ∈ A, x ∉ l → x ≠ y → valAt x (residualProduct S l u y) = 0 := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  have hh := cov y ha
  unfold residualProduct
  refine ⟨?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := (S y).erase l) (fun t _ => form_degree (u t))
    simpa [card_erase_of_mem hl,hh.1] using b
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro t ht he
    have k := (mem_erase.mp ht).2
    have a: y ∈ t := by
      rw [line t (hh.2.1 t k)]
      exact mem_filter.mpr ⟨ha,(form_through _ _).mp he⟩
    have b: y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨t,k,a⟩
    rw [hh.2.2] at b
    exact notMem_erase _ _ b
  · intro x hx hn ne
    have a: x ∈ (S y).biUnion id := by rw [hh.2.2]; exact mem_erase.mpr ⟨ne,hx⟩
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp a
    change x ∈ t at hxt
    have neq: t ≠ l := fun e => hn (e ▸ hxt)
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨neq,ht⟩) ((form_through _ _).mpr ?_)
    rw [line t (hh.2.1 t ht)] at hxt
    exact (mem_filter.mp hxt).2
theorem user_product {A: Finset Point} {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {l: Finset Point} (m b: ℝ)
    {u: Finset Point → Equation} (line: ∀ t, IsLine A t → t = lineSet A (u t))
    {y: Point} (hy: y ∈ users A S l) :
    (∏ t ∈ (S y).erase l, restrictLine m b (form (u t))) ∈ V m b (A \ (l ∪ users A S l)) 6 := by
  obtain ⟨hf,_,z⟩ := residual_separator cov line hy
  refine mem_V.mpr ⟨_,hf,?_,?_⟩
  · intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    exact z x xa (fun a => xn (mem_union_left _ a))
      (fun e => xn (mem_union_right _ (e.symm ▸ hy)))
  · exact map_prod _ _ _
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
theorem common_factor_count {A: Finset Point}
    {x y: Point} (hx: x ∈ A) (ne: x ≠ y) {S T: Finset (Finset Point)}
    (hs: IsCover A x S) (ht: IsCover A y T): (S ∩ T).card ≤ 6 := by
  have sub: S ∩ T ⊆ S := inter_subset_left
  have sub': S ∩ T ⊆ T := inter_subset_right
  by_contra! gt
  have es := eq_of_subset_of_card_le sub (by rw [hs.1]; omega)
  have et := eq_of_subset_of_card_le sub' (by rw [ht.1]; omega)
  have eq: A.erase x = A.erase y := by
    rw [← hs.2.2, ← ht.2.2, es.symm.trans et]
  have m: x ∈ A.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← eq] at m
  exact notMem_erase _ _ m
open Polynomial
theorem linear_coprime_of_sep {P Q: ℝ[X]} (deg: P.natDegree = 1)
    (sep: ∀ r: ℝ, P.eval r = 0 → Q.eval r ≠ 0): IsCoprime P Q := by
  have nz: P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have d: P.degree = 1 := by rw [degree_eq_natDegree nz, deg]; rfl
  apply ((Polynomial.irreducible_of_degree_eq_one d).isCoprime_or_dvd Q).resolve_right
  obtain ⟨r,hr⟩ := Polynomial.exists_root_of_degree_eq_one d
  rintro ⟨F,rfl⟩
  have e: P.eval r = 0 := hr
  apply sep r e
  rw [eval_mul,e,zero_mul]
theorem common_dvd_prod_inter {α: Type*} [DecidableEq α]
    {B C: Finset α} {f: α → ℝ[X]}
    (co: ∀ u ∈ B, ∀ v ∈ C, u ≠ v → IsCoprime (f u) (f v))
    {g: ℝ[X]} (hB: g ∣ ∏ u ∈ B, f u) (hC: g ∣ ∏ u ∈ C, f u) :
    g ∣ ∏ u ∈ B ∩ C, f u := by
  have cop: IsCoprime (∏ u ∈ B, f u) (∏ v ∈ C \ (B ∩ C), f v) := by
    apply IsCoprime.prod_left
    intro u hu
    apply IsCoprime.prod_right
    intro v hv
    obtain ⟨hvc, hn⟩ := mem_sdiff.mp hv
    exact co u hu v hvc fun e => hn (mem_inter.mpr ⟨e ▸ hu,hvc⟩)
  apply (cop.of_isCoprime_of_dvd_left hB).dvd_of_dvd_mul_left
  rw [prod_sdiff (show B ∩ C ⊆ C from inter_subset_right)]
  exact hC
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical
theorem transverse_forms {A: Finset Point} (T: Finset (Finset Point))
    (u: Finset Point → Equation) (good: ∀ t ∈ T, proper (u t))
    (trace: ∀ t ∈ T, t = lineSet A (u t)) :
    ∃ m b: ℝ, (∀ p ∈ A, p.2 ≠ m*p.1+b) ∧
      (∀ t ∈ T, (restrictLine m b (form (u t))).natDegree = 1) ∧
      (∀ t ∈ T, ∀ w ∈ T, t ≠ w → ∀ r: ℝ,
        (restrictLine m b (form (u t))).eval r = 0 →
        (restrictLine m b (form (u w))).eval r ≠ 0) := by
  let slopes := T.image fun t => -(u t).1 / (u t).2.1
  obtain ⟨m,hm⟩ := slopes.exists_notMem
  have nz (t) (ht: t ∈ T): (u t).1 + (u t).2.1*m ≠ 0 := by
    intro e
    by_cases c: (u t).2.1 = 0
    · exact (good t ht).elim (fun h => h (by simpa [c] using e)) (fun h => h c)
    apply hm
    exact mem_image.mpr ⟨t,ht,(div_eq_iff c).mpr (by linarith)⟩
  let bad (i: ↥(T ×ˢ T)): Set ℝ :=
    {b | i.val.1 ≠ i.val.2 ∧ ∃ r: ℝ, through (u i.val.1) (r,m*r+b) ∧
      through (u i.val.2) (r,m*r+b)}
  have fin (i: ↥(T ×ˢ T)): (bad i).Finite := by
    apply Set.Subsingleton.finite
    rintro b ⟨ne,r,hr,hr'⟩ c ⟨_,s,hs,hs'⟩
    have ht := (mem_product.mp i.property).1
    have hw := (mem_product.mp i.property).2
    by_contra bc
    have diff: (r,m*r+b) ≠ (s,m*s+c) := by
      simp only [Ne, Prod.mk.injEq]
      rintro ⟨rfl,e⟩
      exact bc (add_left_cancel e)
    apply ne
    refine (trace _ ht).trans (Eq.trans ?_ (trace _ hw).symm)
    unfold lineSet
    apply filter_congr
    intro z _
    exact ⟨through_of_shared (good _ ht) diff hr hs hr' hs',
      through_of_shared (good _ hw) diff hr' hs' hr hs⟩
  let pts := A.image fun p => p.2 - m*p.1
  obtain ⟨b,hb⟩ := (pts.finite_toSet.union (Set.finite_iUnion fin)).exists_notMem
  have val (t): restrictLine m b (form (u t)) =
      C ((u t).1+(u t).2.1*m) * X + C ((u t).2.1*b+(u t).2.2) := by
    simp [restrictLine,form,Polynomial.algebraMap_eq]
    ring
  have root (t) (r: ℝ) (h: (restrictLine m b (form (u t))).eval r = 0) :
      through (u t) (r,m*r+b) := by
    simp only [val,eval_add,eval_mul,eval_C,eval_X] at h
    unfold through
    dsimp
    linear_combination h
  refine ⟨m,b,?_,?_,?_⟩
  · intro p hp e
    exact hb (.inl (mem_image.mpr ⟨p,hp,by linarith⟩))
  · intro t ht
    rw [val,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (nz t ht), natDegree_X]
    · rw [natDegree_C_mul (nz t ht), natDegree_X,natDegree_C]; decide
  · intro t ht w hw ne r hr hr'
    exact hb (.inr (Set.mem_iUnion.mpr ⟨⟨(t,w),mem_product.mpr ⟨ht,hw⟩⟩,
      ne,r,root t r hr,root w r hr'⟩))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K: Type*} [Field K]
noncomputable def timesX: K[X] →ₗ[K] K[X] := LinearMap.mulLeft K X
abbrev Space (K: Type*) [Field K] := Submodule K K[X]
noncomputable def Up (V: Space K) := V ⊔ V.map timesX
noncomputable def Down (V: Space K) := V ⊓ V.comap timesX
theorem injX: Function.Injective (timesX (K := K)) := by
  intro f g h
  exact mul_left_cancel₀ X_ne_zero h
theorem map_dim (V: Space K) :
    finrank K (V.map timesX) = finrank K V :=
  (Submodule.equivMapOfInjective (timesX (K := K)) (injX (K := K)) V).finrank_eq.symm
theorem conservation (V: Space K) [FiniteDimensional K V] :
    finrank K (Up V) + finrank K (Down V) = 2 * finrank K V := by
  have h: (Down V).map timesX = V ⊓ V.map timesX := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨hx,p,hp,rfl⟩
    · rintro ⟨hq,p,hp,rfl⟩
      exact ⟨p,⟨hp,hq⟩,rfl⟩
  rw [← map_dim (Down V),h]
  unfold Up
  rw [Submodule.finrank_sup_add_finrank_inf_eq, map_dim, two_mul]
theorem ne_bot (V: Space K) (h: 0 < finrank K V): V ≠ ⊥ := by
  intro eq
  subst V
  simp at h
theorem strict (V: Space K) (h: 0 < finrank K V)
    {d: ℕ} (bound: ∀ p ∈ V, p.natDegree ≤ d): V < Up V := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro incl
  obtain ⟨p,hp,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
  have aux (i: ℕ): ∃ q ∈ V, q ≠ 0 ∧ i ≤ q.natDegree := by
    induction i with
    | zero => exact ⟨p,hp,hn,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨q,hq,nz,deg⟩ := ih
      refine ⟨X*q,incl ((show V.map timesX ≤ Up V from le_sup_right) (show timesX q ∈ V.map timesX from ⟨q,hq,rfl⟩)),
        mul_ne_zero X_ne_zero nz,?_⟩
      rw [natDegree_X_mul nz]
      exact Nat.succ_le_succ deg
  obtain ⟨q,hq,_,deg⟩ := aux (d+1)
  exact Nat.not_succ_le_self d (deg.trans (bound q hq))
instance finiteUp (V: Space K) [FiniteDimensional K V]: FiniteDimensional K (Up V) := by
  unfold Up
  infer_instance
theorem growth (V: Space K) [FiniteDimensional K V] (h: 0 < finrank K V)
    {d: ℕ} (bound: ∀ p ∈ V, p.natDegree ≤ d) :
    finrank K V + 1 ≤ finrank K (Up V) :=
  Submodule.finrank_lt_finrank_of_lt (strict V h bound)
theorem equality (V: Space K) [FiniteDimensional K V] (h: 0 < finrank K V)
    {d: ℕ} (bound: ∀ p ∈ V, p.natDegree ≤ d)
    (small: finrank K (Up V) ≤ finrank K V + 1) :
    ∃ g: K[X], g ≠ 0 ∧ ∀ p ∈ V, g ∣ p ∧ p.natDegree + 1 ≤ g.natDegree + finrank K V := by
  by_cases one: finrank K V = 1
  · obtain ⟨g,hg,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot V h)
    have e: (K ∙ g) = V := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) ((finrank_span_singleton nz).trans one.symm)
    refine ⟨g,nz,?_⟩
    intro p hp
    rw [← e] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [one]
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_left _ _,Nat.add_le_add_right (natDegree_smul_le a g) _⟩
  have hd: Down V ≤ V := inf_le_left
  let _: FiniteDimensional K (Down V) := Submodule.finiteDimensional_of_le hd
  have size: finrank K (Down V) + 1 = finrank K V := by
    have := conservation V
    have := growth V h bound
    omega
  have pos: 0 < finrank K (Down V) := by omega
  have bd: ∀ p ∈ Down V, p.natDegree ≤ d := fun p hp => bound p (hd hp)
  have le: Up (Down V) ≤ V := by
    refine sup_le hd ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have eq := Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) (size ▸ growth (Down V) pos bd))
  obtain ⟨g,gn,H⟩ := equality (Down V) pos bd (by rw [eq,size])
  refine ⟨g,gn,?_⟩
  intro p hp
  rw [←eq] at hp
  obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  change g ∣ a + X*c ∧ (a + X*c).natDegree + 1 ≤ _
  refine ⟨dvd_add (H a ha).1 (dvd_mul_of_dvd_right (H c hc).1 _),?_⟩
  have d1 := (H a ha).2
  have d2 := (H c hc).2
  have := natDegree_add_le a (X*c)
  have hm := natDegree_mul_le (p := (X: K[X])) (q := c)
  rw [natDegree_X] at hm
  omega
termination_by finrank K V
decreasing_by omega
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
def SliceData: Prop :=
  ∀ (m b: ℝ) (R: Finset Point), (∀ p ∈ R, p.2 ≠ m*p.1+b) →
    (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
    (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧
    (∀ i, finrank ℝ (V m b R (i+1)) + finrank ℝ (I R i) = finrank ℝ (I R (i+1))) ∧
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem mem_V_succ {m b: ℝ} {R: Finset Point} {d: ℕ} {p: Polynomial ℝ}
    (hp: p ∈ V m b R d): p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,e⟩ := mem_V.mp hp
  exact mem_V.mpr ⟨f,h.trans (Nat.le_succ _),z,e⟩
theorem mul_X_mem_V {m b: ℝ} {R: Finset Point} {d: ℕ} {p: Polynomial ℝ}
    (hp: p ∈ V m b R d): Polynomial.X * p ∈ V m b R (d+1) := by
  obtain ⟨f,h,z,rfl⟩ := mem_V.mp hp
  refine mem_V.mpr ⟨X 0 * f,?_,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · intro x hx
    rw [map_mul,z x hx,mul_zero]
  · rw [map_mul]
    simp [restrictLine]
theorem natDegree_mem_V {m b: ℝ} {R: Finset Point} {d: ℕ} {p: Polynomial ℝ}
    (hp: p ∈ V m b R d): p.natDegree ≤ d := by
  obtain ⟨f,h,_,rfl⟩ := mem_V.mp hp
  let x: Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i: Fin 2): (x i).natDegree ≤ 1 := by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  change (aeval x f).natDegree ≤ d
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree hi).trans h)
  apply sum_le_sum
  intro j _
  simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
private def axis (m b: ℝ): Curve := X 1 - (C m * X 0 + C b)
private theorem axis_val (m b: ℝ) (p: Point) :
    valAt p (axis m b) = p.2 - (m*p.1 + b) := by
  simp [valAt,axis]
private theorem axis_ne (m b: ℝ): axis m b ≠ 0 := by
  intro e
  have a := axis_val m b (0,b+1)
  simp [e] at a
private theorem axis_degree (m b: ℝ): (axis m b).totalDegree = 1 := by
  have h: (axis m b).totalDegree ≤ 1 := by
    unfold axis
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e := (totalDegree_eq_zero_iff_eq_C (p := axis m b)).mp (by omega)
  have a := axis_val m b (0,b)
  have c := axis_val m b (0,b+1)
  rw [e] at a c
  simp [valAt] at a c
  linarith
private theorem restrict_axis (m b: ℝ): restrictLine m b (axis m b) = 0 := by
  simp [restrictLine,axis]
private theorem axis_dvd (m b: ℝ) {f: Curve} (h: restrictLine m b f = 0) :
    axis m b ∣ f := by
  let g: Curve →ₐ[ℝ] Curve :=
    (Polynomial.aeval (R := ℝ) (X 0: Curve)).comp (restrictLine m b)
  have d (p: Curve): axis m b ∣ p - g p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have eq: g (C a) = C a := g.commutes a
      rw [eq,sub_self]
      exact dvd_zero _
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi: axis m b ∣ (X i: Curve) - g (X i) := by
        fin_cases i
        · simp [g,restrictLine]
        · have eg: g (X 1) = C m * X 0 + C b := by
            simp [g,restrictLine,algebraMap_eq]
          change axis m b ∣ X 1 - g (X 1)
          rw [eg]
          exact dvd_refl _
      rw [map_mul,show p * X i - g p * g (X i) = (p-g p)*X i + g p*(X i-g (X i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  have e: g f = 0 := by simp only [g, AlgHom.comp_apply,h,map_zero]
  simpa only [e,sub_zero] using d f
private def axisMul (m b: ℝ) (R: Finset Point) (d: ℕ) :
    ↥(I R d) →ₗ[ℝ] ↥(I R (d+1)) where
  toFun p := ⟨⟨axis m b * p.val.val, by
    rw [mem_restrictTotalDegree]
    have pd := (mem_restrictTotalDegree _ _ _).mp p.val.property
    exact (totalDegree_mul _ _).trans (by rw [axis_degree]; omega)⟩, by
      apply mem_I.mpr
      intro x hx
      change valAt x (axis m b * p.val.val) = 0
      rw [map_mul,mem_I.mp p.property x hx,mul_zero]⟩
  map_add' p q := Subtype.ext (Subtype.ext (mul_add _ _ _))
  map_smul' a p := Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))
private def proj (m b: ℝ) (R: Finset Point) (d: ℕ) :
    ↥(I R d) →ₗ[ℝ] Polynomial ℝ :=
  ((restrictLine m b).toLinearMap.comp (DSpace d).subtype).comp (I R d).subtype
private theorem proj_range (m b: ℝ) (R: Finset Point) (d: ℕ) :
    LinearMap.range (proj m b R d) = V m b R d := by
  unfold proj V
  rw [LinearMap.range_comp,Submodule.range_subtype]
private theorem proj_ker (m b: ℝ) (R: Finset Point) (d: ℕ)
    (avoid: ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    LinearMap.ker (proj m b R (d+1)) = LinearMap.range (axisMul m b R d) := by
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change restrictLine m b p.val.val = 0 ↔ _
  constructor
  · intro h
    obtain ⟨g,e⟩ := axis_dvd m b h
    have dg: g.totalDegree ≤ d := by
      by_cases z: g = 0
      · simp [z]
      have t := (mem_restrictTotalDegree _ _ _).mp p.val.property
      rw [e,totalDegree_mul_of_isDomain (axis_ne m b) z,axis_degree] at t
      omega
    let q: DSpace d := ⟨g,(mem_restrictTotalDegree _ _ _).mpr dg⟩
    have qz: q ∈ I R d := by
      apply mem_I.mpr
      intro x hx
      have a := mem_I.mp p.property x hx
      rw [e,map_mul,axis_val] at a
      exact (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (avoid x hx))
    exact ⟨⟨q,qz⟩,Subtype.ext (Subtype.ext e.symm)⟩
  · rintro ⟨q,rfl⟩
    change restrictLine m b (axis m b * q.val.val) = 0
    rw [map_mul,restrict_axis,zero_mul]
private theorem rank_restriction {E F G: Type} [AddCommGroup E] [AddCommGroup F]
    [AddCommGroup G] [Module ℝ E] [Module ℝ F] [Module ℝ G] [FiniteDimensional ℝ E]
    (f: E →ₗ[ℝ] F) (g: G →ₗ[ℝ] E) (W: Submodule ℝ F)
    (inj: Function.Injective g) (hr: LinearMap.range f = W)
    (hk: LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E := by
  have t := f.finrank_range_add_finrank_ker
  rw [hr,hk,← (LinearEquiv.ofInjective g inj).finrank_eq] at t
  exact t
private theorem rank_restriction_real {E G: Type} [AddCommGroup E]
    [AddCommGroup G] [Module ℝ E] [Module ℝ G] [FiniteDimensional ℝ E]
    (f: E →ₗ[ℝ] Polynomial ℝ) (g: G →ₗ[ℝ] E) (W: Submodule ℝ (Polynomial ℝ))
    (inj: Function.Injective g) (hr: LinearMap.range f = W)
    (hk: LinearMap.ker f = LinearMap.range g) :
    finrank ℝ W + finrank ℝ G = finrank ℝ E :=
  rank_restriction (F := Polynomial ℝ) f g W inj hr hk
theorem slice_dim (m b: ℝ) (R: Finset Point) (d: ℕ)
    (avoid: ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    finrank ℝ (V m b R (d+1)) + finrank ℝ (I R d) = finrank ℝ (I R (d+1)) := by
  have inj: Function.Injective (axisMul m b R d) := by
    intro p q e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (axis_ne m b)
      (congrArg (fun x: ↥(I R (d+1)) => x.val.val) e)))
  have q := rank_restriction_real (E := ↥(I R (d+1))) (G := ↥(I R d)) (proj m b R (d+1)) (axisMul m b R d)
    (V m b R (d+1)) inj (proj_range m b R (d+1)) (proj_ker m b R d avoid)
  exact q
theorem slice_zero (m b: ℝ) (R: Finset Point) :
    finrank ℝ (V m b R 0) = finrank ℝ (I R 0) := by
  have inj: Function.Injective (proj m b R 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have d := (mem_restrictTotalDegree _ _ _).mp p.val.property
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero d)
    change restrictLine m b p.val.val = 0 at hp
    rw [e] at hp
    simp [restrictLine] at hp
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val = 0
    exact e.trans (by rw [hp,map_zero])
  rw [← proj_range,← (LinearEquiv.ofInjective (proj m b R 0) inj).finrank_eq]
theorem slice_sum (m b: ℝ) (R: Finset Point) (d: ℕ)
    (avoid: ∀ p ∈ R, p.2 ≠ m*p.1+b) :
    (∑ i ∈ range (d+1), finrank ℝ (V m b R i)) = finrank ℝ (I R d) := by
  induction d with
  | zero => simpa using slice_zero m b R
  | succ d ih =>
    rw [sum_range_succ,ih,add_comm,slice_dim m b R d avoid]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
theorem all_slices: SliceData := by
  intro m b R avoid
  refine ⟨fun _ _ hp => natDegree_mem_V hp, ?_, fun d => slice_dim m b R d avoid,
    slice_zero m b R⟩
  intro i
  unfold BinaryGrowth.Up
  refine sup_le (fun _ hp => mem_V_succ hp) ?_
  rintro _ ⟨p,hp,rfl⟩
  exact mul_X_mem_V hp
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem irreducible_crossing {u: Equation} {p q: Point}
    (hp: through u p) (hq: ¬ through u q): Irreducible (form u) := by
  have e: (form u).totalDegree = 1 := by
    have a := (form_through _ _).mpr hp
    have b := mt (form_through _ _).mp hq
    have d := form_degree u
    by_contra hn
    have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply b
    rw [c] at a ⊢
    simpa only [valAt, aeval_C] using a
  apply irreducible_of_totalDegree_eq_one e
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have f: form u = 0 := by ext i; simpa [z] using ha i
  simp [f] at e
private theorem cp_factor {F: Curve} (hp: Prime F) {ι: Type} (s: Finset ι)
    (g: ι → Curve) (hd: F ∣ ∏ i ∈ s, g i): ∃ i ∈ s, F ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j, mem_insert_of_mem hj, h⟩
private theorem cp_through {u v: Equation} (d: form u ∣ form v) {p: Point}
    (h: through u p): through v p := by
  have a := (form_through _ _).mpr h
  have b := map_dvd (valAt p) d
  rw [a, zero_dvd_iff] at b
  exact (form_through _ _).mp b
theorem trace_factor {X: Finset Point} {u: Equation} {x: Point}
    (hu: (lineSet X u).Nonempty) (hx: ¬ through u x)
    {n: ℕ} {L: Fin n → Equation} (hL: ∀ j, ¬ through (L j) x)
    (d: form u ∣ ∏ j, form (L j)) :
    ∃ j, lineSet X (L j) = lineSet X u := by
  obtain ⟨y,hy⟩ := hu
  have hy' := (mem_filter.mp hy).2
  have hu' := irreducible_crossing hy' hx
  obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
  have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
  refine ⟨i, ?_⟩
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩
noncomputable def offCarriers {s: ℕ} (X: Finset Point) (Q: Fin s → Equation) :=
  X \ univ.biUnion (fun i => lineSet X (Q i))
theorem mem_offCarriers {s: ℕ} {X: Finset Point} {Q: Fin s → Equation} {x: Point} :
    x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
  simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
    not_exists]
  apply and_congr_right
  intro h
  simp [h]
theorem remove_trace_factors {s n: ℕ} {X: Finset Point} {Q: Fin s → Equation}
    (hdis: Function.Injective fun i => lineSet X (Q i))
    {x: Point} {L: Fin n → Equation} (good: ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
    (cover: ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
    (hh: ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
    ∃ R: Fin (n-s) → Equation, (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
      ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
  choose f hf using hh
  have inj: Function.Injective f := by
    intro i j eq
    exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
  let U := (univ.image f)ᶜ
  have cardU: U.card = n-s := by
    simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq cardU).symm
  refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
  intro y hy
  have h := (mem_offCarriers.mp hy)
  constructor
  · rintro ⟨i,hi⟩
    exact (cover y h.1).mp ⟨_,hi⟩
  intro ne
  obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
  have mem: j ∈ U := by
    apply mem_compl.mpr
    intro hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hh': y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
    rw [hf i] at hh'
    exact h.2 i (mem_filter.mp hh').2
  obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
  exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem cp_degree {n: ℕ} (L: Fin n → Equation) :
    (∏ i, form (L i)).totalDegree ≤ n := by
  refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
  simpa using (sum_le_sum (s := (univ: Finset (Fin n)))
    (fun i _ => form_degree (L i)))
private theorem cp_zero {n: ℕ} {L: Fin n → Equation} {y: Point}
    (h: ∃ i, through (L i) y): valAt y (∏ i, form (L i)) = 0 := by
  obtain ⟨i,hi⟩ := h
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
theorem gc_separator_multiple {X: Finset Point} {n: ℕ} (h: IsGC n X)
    {x: Point} {P F: Curve} (hp: P.totalDegree ≤ n) (hf: F.totalDegree ≤ n)
    (hn: F ≠ 0) (zp: ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf: ∀ y ∈ X, y ≠ x → valAt y F = 0): F ∣ P := by
  have nz: valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e: y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e: y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]
theorem gc_complement {X: Finset Point} {n s: ℕ} (h: IsGC n X) (hs: s ≤ n)
    (Q: Fin s → Equation) (hne: ∀ i, (lineSet X (Q i)).Nonempty)
    (hdis: Function.Injective fun i => lineSet X (Q i))
    (hcard: (offCarriers X Q).card = (n-s+2)*(n-s+1)/2) :
    IsGC (n-s) (offCarriers X Q) := by
  refine ⟨hcard, ?_⟩
  intro x hx
  obtain ⟨hxX,havoid⟩ := mem_offCarriers.mp hx
  obtain ⟨L,good,cov⟩ := h.2 x hxX
  have cover: ∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x := cov
  have non: ∀ i, ¬ through (L i) x :=
    fun i hi => (cover x hxX).mp ⟨i,hi⟩ rfl
  have small: ((offCarriers X Q).erase x).card < (n-s+2)*(n-s+1)/2 := by
    rw [← hcard]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (n-s) _ small
  let B := ∏ i, form (Q i)
  have bn: B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact havoid i ((form_through _ _).mp (by rw [e,map_zero]))
  have bd: (B*T).totalDegree ≤ n := by
    refine (totalDegree_mul ..).trans ?_
    exact (Nat.add_le_add (cp_degree Q) td).trans (by omega)
  have bz: ∀ y ∈ X, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hl: ∃ i, through (Q i) y
    · exact mul_eq_zero_of_left (cp_zero hl) _
    · apply mul_eq_zero_of_right
      exact tz _ (mem_erase.mpr ⟨ne, mem_offCarriers.mpr ⟨hy,not_exists.mp hl⟩⟩)
  have pz: ∀ y ∈ X, y ≠ x → valAt y (∏ i, form (L i)) = 0 :=
    fun y hy ne => cp_zero ((cover y hy).mpr ne)
  have dv := gc_separator_multiple h (cp_degree L) bd (mul_ne_zero bn tn) pz bz
  apply remove_trace_factors hdis good cover
  intro i
  apply trace_factor (hne i) (havoid i) non
  have di: form (Q i) ∣ B :=
    dvd_prod_of_mem (fun j => form (Q j)) (mem_univ i)
  exact (dvd_mul_of_dvd_left di T).trans dv
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Separates (d: ℕ) (Y: Finset Point) (x: Point) (G: Curve): Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
def CanSep (d: ℕ) (Y: Finset Point) (x: Point): Prop :=
  ∃ G, Separates d Y x G
theorem interpolate_users {Y: Finset Point} {d: ℕ} (g: ↥Y → ℝ)
    (h: ∀ x: ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G: DSpace d, samples Y d G = g := by
  have step (x: ↥Y): ∃ G: DSpace d, ∀ y: ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e: g x = 0
    · exact ⟨0, fun y => by simp [e]⟩
    obtain ⟨P, hp, hx, hz⟩ := h x e
    refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x, G x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp
theorem exists_nonuser {Y: Finset Point} {d: ℕ}
    (hcard: (d+2)*(d+1)/2 < Y.card): ∃ x ∈ Y, ¬ CanSep d Y x := by
  by_contra! hh
  have hs: Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have: Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide: 0 < 2)
    nlinarith)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
  exact hcard.not_ge le
theorem second_nonuser {Y: Finset Point} {d: ℕ} {x: Point}
    (hx: x ∈ Y) (hn: ¬ CanSep d Y x) {G: Curve} (hd: G.totalDegree ≤ d)
    (hxG: valAt x G ≠ 0) :
    ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
  by_contra! hc
  let g: ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y: ↥Y) (hy: g y ≠ 0): CanSep d Y y.val := by
    by_cases he: y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩ := interpolate_users g hc'
  have e (y: Point) (hy: y ∈ Y): valAt y F.val = if y = x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem line_separates_two {p q: Point} (ne: q ≠ p) :
    ∃ L: Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq: q.1 = p.1
  · have e: p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem user_away_gen {A: Finset Point} {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {l: Finset Point} {y: Point}
    (hy: y ∈ users A S l): y ∉ l := by
  obtain ⟨ha,hl⟩ := mem_filter.mp hy
  intro h
  have a: y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,hl,h⟩
  rw [(cov y ha).2.2] at a
  exact notMem_erase _ _ a
private theorem equations_for_gen (A: Finset Point) :
    ∃ u: Finset Point → Equation, ∀ t, IsLine A t → t = lineSet A (u t) := by
  have e: ∀ t, IsLine A t → ∃ v, t = lineSet A v := by
    intro t h
    obtain ⟨v,_,hv⟩ := h
    exact ⟨v,hv⟩
  choose! u hu using e
  exact ⟨u,hu⟩
private theorem user_rank_six_gen {A: Finset Point} (h: IsGC 7 A)
    {S: Point → Finset (Finset Point)} (cov: ∀ y ∈ A, IsCover A y (S y))
    {l: Finset Point} (hl: IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card := by
  intro U R
  let ev := (samples U 6).comp (I R 6).subtype
  have inj: Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    obtain ⟨v,gv,el⟩ := hl
    have d: f.val.val.totalDegree ≤ 6 := (mem_restrictTotalDegree _ _ _).mp f.val.property
    have zero: form v * f.val.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree v) d)
      intro x hx
      rw [map_mul]
      by_cases xl: x ∈ l
      · rw [el] at xl
        rw [(form_through _ _).mpr (mem_filter.mp xl).2,zero_mul]
      by_cases xu: x ∈ U
      · have z': valAt x f.val.val = 0 := congrFun z ⟨x,xu⟩
        rw [z',mul_zero]
      have xr: x ∈ R := mem_sdiff.mpr ⟨hx,fun a => (mem_union.mp a).elim xl xu⟩
      rw [mem_I.mp f.property x xr, mul_zero]
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp zero).resolve_left (form_ne_zero gv)))
  have sur: Function.Surjective ev := by
    obtain ⟨u,line⟩ := equations_for_gen A
    have sep: ∀ y: ↥U, ∃ q: ↥(I R 6), ∀ x: ↥U, ev q x = if x = y then 1 else 0 := by
      intro y
      obtain ⟨d,nz,z⟩ := residual_separator cov line y.property
      let g: DSpace 6 := ⟨residualProduct S l u y.val, (mem_restrictTotalDegree _ _ _).mpr d⟩
      have mem: g ∈ I R 6 := by
        apply mem_I.mpr
        intro x hx
        obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
        exact z x xa (fun a => xn (mem_union_left _ a))
          (fun e => xn (mem_union_right _ (e.symm ▸ y.property)))
      let t: ↥(I R 6) := ⟨g, mem⟩
      refine ⟨(valAt y.val g.val)⁻¹ • t, ?_⟩
      intro x
      rw [map_smul, Pi.smul_apply,smul_eq_mul]
      change (valAt y.val g.val)⁻¹ * valAt x.val g.val = _
      split_ifs with ex
      · subst x
        exact inv_mul_cancel₀ nz
      · have e: valAt x.val g.val = 0 := z _ (mem_filter.mp x.property).1
          (user_away_gen cov x.property) (fun a => ex (Subtype.ext a))
        rw [e,mul_zero]
    choose q hq using sep
    intro g
    refine ⟨∑ y: ↥U, g y • q y, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq,smul_eq_mul]
    simp
  have e := (LinearEquiv.ofBijective ev ⟨inj,sur⟩).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_coe] using e
theorem user_ranks_general {A: Finset Point} (h: IsGC 7 A)
    {S: Point → Finset (Finset Point)} (cov: ∀ y ∈ A, IsCover A y (S y))
    {l: Finset Point} (hl: IsLine A l) :
    let U := users A S l
    let R := A \ (l ∪ U)
    finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card := by
  intro U R
  refine ⟨user_rank_six_gen h cov hl, ?_⟩
  have sur: Function.Surjective (samples R 7) := by
    intro f
    let g: ↥A → ℝ := fun p => if hp: p.val ∈ R then f ⟨p.val,hp⟩ else 0
    obtain ⟨q,hq⟩ := interpolation_onto h g
    refine ⟨q,?_⟩
    ext x
    have ax := (mem_sdiff.mp x.property).1
    have z := congrFun hq (⟨x.val,ax⟩: ↥A)
    change valAt x.val q.val = _
    simpa [g,x.property,samples] using z
  have dim := (samples R 7).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at dim
  have sub: l ∪ U ⊆ A := union_subset hl.sub (filter_subset _ _)
  have dis: Disjoint l U := disjoint_left.mpr (fun _ hl hu => user_away_gen cov hu hl)
  have a := card_le_card sub
  rw [card_union_of_disjoint dis,h.1] at a
  have c: R.card = (7+2)*(7+1)/2 - (l.card+U.card) := by
    unfold R
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.1]
  unfold I
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial
open scoped Classical
theorem common_dvd_subfamily {α β: Type*} [DecidableEq β] (S: α → Finset β) (f: β → ℝ[X])
    {U: Finset α} (co: ∀ a ∈ U.biUnion S, ∀ b ∈ U.biUnion S, a ≠ b →
      IsCoprime (f a) (f b))
    {g: ℝ[X]} (dv: ∀ x ∈ U, g ∣ ∏ u ∈ S x, f u)
    (V: Finset α) (sub: V ⊆ U) (hne: V.Nonempty) :
    ∃ W: Finset β, (∀ x ∈ V, W ⊆ S x) ∧ g ∣ ∏ u ∈ W, f u := by
  induction V using Finset.induction_on with
  | empty => simp at hne
  | @insert x V _ ih =>
    have xu: x ∈ U := sub (mem_insert_self x V)
    have vu: V ⊆ U := (subset_insert x V).trans sub
    by_cases hv: V.Nonempty
    · obtain ⟨W,ws,wd⟩ := ih vu hv
      refine ⟨W ∩ S x, ?_, common_dvd_prod_inter ?_ wd (dv x xu)⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | h
        · exact inter_subset_right
        · exact inter_subset_left.trans (ws y h)
      · intro a ha b hb ne
        obtain ⟨y,hy⟩ := hv
        exact co a (mem_biUnion.mpr ⟨y,vu hy,ws y hy ha⟩)
          b (mem_biUnion.mpr ⟨x,xu,hb⟩) ne
    · refine ⟨S x,?_,dv x xu⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact Subset.rfl
      · exact (hv ⟨y,h⟩).elim
theorem all_users_common {U: Finset Point} (hu: U.Nonempty)
    (S: Point → Finset (Finset Point)) {l: Finset Point} (hl: ∀ x ∈ U, l ∈ S x)
    (f: Finset Point → ℝ[X])
    (deg: ∀ u ∈ U.biUnion S, (f u).natDegree = 1)
    (sep: ∀ u ∈ U.biUnion S, ∀ v ∈ U.biUnion S, u ≠ v →
      ∀ r: ℝ, (f u).eval r = 0 → (f v).eval r ≠ 0)
    {g: ℝ[X]} (dv: ∀ x ∈ U, g ∣ ∏ u ∈ (S x).erase l, f u) :
    ∃ W: Finset (Finset Point), l ∈ W ∧ g.natDegree + 1 ≤ W.card ∧
      ∀ x ∈ U, W ⊆ S x := by
  let T (x: Point) := (S x).erase l
  have sub: U.biUnion T ⊆ U.biUnion S := by
    intro t ht
    obtain ⟨x,hx,tx⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨x,hx,(mem_erase.mp tx).2⟩
  have co: ∀ a ∈ U.biUnion T, ∀ b ∈ U.biUnion T, a ≠ b → IsCoprime (f a) (f b) :=
    fun a ha b hb ne => linear_coprime_of_sep (deg a (sub ha))
      (sep a (sub ha) b (sub hb) ne)
  obtain ⟨W,ws,wd⟩ := common_dvd_subfamily T f co dv U Subset.rfl hu
  obtain ⟨x,hx⟩ := hu
  have nl: l ∉ W := fun hw => notMem_erase _ _ (ws x hx hw)
  have d: ∀ u ∈ W, (f u).natDegree = 1 :=
    fun u h => deg u (sub (mem_biUnion.mpr ⟨x,hx,ws x hx h⟩))
  have nz: (∏ u ∈ W, f u) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u h
    exact ne_zero_of_natDegree_gt (show 0 < (f u).natDegree by rw [d u h]; decide)
  refine ⟨insert l W,mem_insert_self l W,?_,?_⟩
  · rw [card_insert_of_notMem nl]
    apply Nat.add_le_add_right
    refine (natDegree_le_of_dvd wd nz).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [sum_congr rfl d, sum_const, smul_eq_mul, mul_one]
  · intro y hy
    exact insert_subset (hl y hy) ((ws y hy).trans (erase_subset ..))
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K: Type*} [Field K]
def Excess (m u: ℕ): Prop :=
  (m ≤ 6 ∧ 8 ≤ u) ∨ (m ≤ 5 ∧ 5 ≤ u) ∨ (m ≤ 4 ∧ 3 ≤ u) ∨ (m ≤ 3 ∧ 2 ≤ u)
theorem strong_sextic (V: ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd: ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up: ∀ i, Up (V i) ≤ V (i+1))
    (many: Excess (finrank K (V 7)) (∑ i ∈ Finset.range 7, finrank K (V i)))
    (six: ∃ p ∈ V 6, p.natDegree = 6) :
    ∃ g: K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i: ℕ) (h: 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  unfold Excess at many
  have h0: 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1: 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2: 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3: 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4: 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5: 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6: 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos: 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper: finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi: finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small: finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five: 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s: finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small: finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq: Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q: K[X]) (hq: q ∈ V 6): g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X: K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem strong_users {A: Finset Point} (h: IsGC 7 A)
    (S: Point → Finset (Finset Point)) (cov: ∀ y ∈ A, IsCover A y (S y))
    {l: Finset Point} (hl: IsLine A l)
    (excess: BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W: Finset (Finset Point), 9 ≤ W.card + l.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
  have non: U.Nonempty := card_pos.mp (by unfold U; unfold BinaryGrowth.Excess at excess; omega)
  obtain ⟨x,hx⟩ := non
  have base (y) (hy: y ∈ U): y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy: y ∈ U): l ∈ S y := (mem_filter.mp hy).2
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht: IsLine A t) := (hu t ht).2
  have all (t) (ht: t ∈ U.biUnion S): IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy: y ∈ U): (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 :=
    user_product cov m b line hy
  have av: ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks: finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top: finrank ℝ (V m b R 7) = l.card := by
    have s: finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have many: BinaryGrowth.Excess (finrank ℝ (V m b R 7))
      (∑ i ∈ range 7, finrank ℝ (V m b R i)) := by
    rw [top,show (∑ i ∈ range 7, finrank ℝ (V m b R i)) = finrank ℝ (I R 6) from
      slice_sum m b R 6 av,ranks.1]
    exact excess
  have df (t) (ht: t ∈ (S x).erase l): (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six: (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht: t ∈ (S x).erase l): f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  obtain ⟨g,big,dvd⟩ := BinaryGrowth.strong_sextic (V m b R) bd up many ⟨_,px x hx,six⟩
  rw [top] at big
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g) (fun y hy => dvd _ (px y hy))
  exact ⟨W,by omega,lW,co⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem maximal_users_general {A: Finset Point} (h: IsGC 7 A)
    {S: Point → Finset (Finset Point)} (cov: ∀ y ∈ A, IsCover A y (S y))
    {D: Finset (Finset Point)} (size: D.card ≤ 7)
    (lines: ∀ l ∈ D, IsLine A l ∧ l.Nonempty)
    (rich: (A \ D.biUnion id).card = (7-D.card+2)*(7-D.card+1)/2)
    (x: Point) (hx: x ∈ A \ D.biUnion id): D ⊆ S x := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have hs := cov x xa
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht: t ∈ D) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq hs.1).symm
  let L: Fin 7 → Equation := fun i => u (e i).val
  have ls (i: Fin 7): (e i).val = lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht: t ∈ D): ¬ through (u t) x := by
    intro m
    have hit: x ∈ t := by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i: Fin 7): ¬ through (L i) x := by
    intro m
    have hit: x ∈ (e i).val := by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small: ((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2 := by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (7-D.card) _ small
  let B := ∏ t ∈ D, form (u t)
  have bn: B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd: (B*T).totalDegree ≤ 7 := by
    have b: B.totalDegree ≤ D.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := D) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz: ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit: y ∈ D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd: (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ: Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz: ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit: y ∈ (S x).biUnion id := by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m: y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di: form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt: (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
end
end OMA.S_g_gasca_maeztu_7
end
section
open Module Polynomial
namespace BinaryGrowth
variable {K: Type*} [Field K]
theorem boundary_sextic (V: ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd: ∀ i, ∀ p ∈ V i, p.natDegree ≤ i)
    (up: ∀ i, Up (V i) ≤ V (i+1))
    (top: finrank K (V 7) = 6)
    (many: (∑ i ∈ Finset.range 7, finrank K (V i)) = 7)
    (six: ∃ p ∈ V 6, p.natDegree = 6) :
    ((∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 6, finrank K (V i)) = 3) ∨
    ∃ g: K[X], 8 ≤ g.natDegree + finrank K (V 7) ∧ ∀ p ∈ V 6, g ∣ p := by
  have step (i: ℕ) (h: 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many
  obtain ⟨p,hp,hp6⟩ := six
  by_cases caseA: finrank K (V 6) = 4 ∧ finrank K (V 5) = 2 ∧ finrank K (V 4) = 1
  · left
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  right
  have h0: 0 < finrank K (V 0) → finrank K (V 0) + 1 ≤ finrank K (V 1) := step 0
  have h1: 0 < finrank K (V 1) → finrank K (V 1) + 1 ≤ finrank K (V 2) := step 1
  have h2: 0 < finrank K (V 2) → finrank K (V 2) + 1 ≤ finrank K (V 3) := step 2
  have h3: 0 < finrank K (V 3) → finrank K (V 3) + 1 ≤ finrank K (V 4) := step 3
  have h4: 0 < finrank K (V 4) → finrank K (V 4) + 1 ≤ finrank K (V 5) := step 4
  have h5: 0 < finrank K (V 5) → finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5
  have h6: 0 < finrank K (V 6) → finrank K (V 6) + 1 ≤ finrank K (V 7) := step 6
  have pos: 0 < finrank K (V 6) := by
    by_contra! hn
    omega
  have last := h6 pos
  have upper: finrank K (V 6) ≤ 5 := by have := h6 pos; omega
  by_cases hi: finrank K (V 7) ≤ finrank K (V 6) + 1
  · have small: finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  have five: 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1 := by
    omega
  have s: finrank K (V 5) + 1 ≤ finrank K (V 6) := step 5 (by omega)
  have small: finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
  have eq: Up (V 5) = V 6 :=
    Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) (by omega) (bd 5)
      omega)
  obtain ⟨g,_,hg⟩ := equality (V 5) (by omega) (bd 5) (by omega)
  have aux (q: K[X]) (hq: q ∈ V 6): g ∣ q ∧
      q.natDegree ≤ g.natDegree + finrank K (V 5) := by
    rw [←eq] at hq
    obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
    change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
    refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
    have d1 := (hg a ha).2
    have d2 := (hg c hc).2
    have := natDegree_add_le a (X*c)
    have hm := natDegree_mul_le (p := (X: K[X])) (q := c)
    rw [natDegree_X] at hm
    omega
  exact ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
end BinaryGrowth
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem partner_degree {u: Equation} (hu: proper u): (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p: Point): valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem partner_product {D: Finset (Finset Point)} {u: Finset Point → Equation}
    (good: ∀ L ∈ D, proper (u L)) :
    (∏ L ∈ D, form (u L)).totalDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g := good a (mem_insert_self ..)
    have gs: ∀ L ∈ s, proper (u L) := fun L hl => good L (mem_insert_of_mem hl)
    have nz: (∏ L ∈ s, form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
noncomputable section
def traces (A: Finset Point) := A.powerset.filter (IsLine A)
def linesOf (A: Finset Point) (m: ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l: Finset Point}: l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
def cost (l: Finset Point): ℕ :=
  (if l.card = 3 then 2 else 0) + (if l.card = 4 then 7 else 0) +
  (if l.card = 5 then 13 else 0) + (if l.card = 6 then 20 else 0)
theorem cost_eq (A: Finset Point) :
    ∑ l ∈ traces A, cost l = 2*(linesOf A 3).card + 7*(linesOf A 4).card +
      13*(linesOf A 5).card + 20*(linesOf A 6).card := by
  simp only [cost, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, linesOf]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
variable {A: Finset Point} {S: Point → Finset (Finset Point)} {x: Point}
  {F: Finset (Finset Point)} {l: Finset Point}
theorem six_union_capacity (h: IsGC 7 A) (size: F.card = 6)
    (lines: ∀ k ∈ F, IsLine A k): (F.biUnion id).card ≤ 33 := by
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e: F.biUnion id = F.biUnion (fun t => lineSet A (u t)) := by
    ext p
    simp only [mem_biUnion,id_eq]
    constructor
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2 ▸ hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨t,ht,(hu t (lines t ht)).2.symm ▸ hp⟩
  have a := union_capacity h F u (fun t ht => (hu t (lines t ht)).1) (by omega)
  rw [← e,size] at a
  norm_num at a
  omega
theorem IsCover.erase_bound (h: IsGC 7 A) (hx: x ∈ A) (hs: IsCover A x F)
    (hl: l ∈ F) :
    ((F.erase l).biUnion id).card ≤ 33 ∧ 35 ≤ l.card + ((F.erase l).biUnion id).card := by
  have e: F.biUnion id = l ∪ (F.erase l).biUnion id := by
    conv_lhs => rw [← insert_erase hl]
    rw [biUnion_insert]
    rfl
  have b := card_union_le l ((F.erase l).biUnion id)
  rw [← e,hs.2.2,card_erase_of_mem hx,h.1] at b
  exact ⟨six_union_capacity h (by rw [card_erase_of_mem hl,hs.1])
    (fun k hk => hs.2.1 k (mem_erase.mp hk).2),b⟩
theorem IsCover.line_lower (h: IsGC 7 A) (hx: x ∈ A) (hs: IsCover A x F)
    (hl: l ∈ F): 2 ≤ l.card := by
  obtain ⟨u,v⟩ := IsCover.erase_bound h hx hs hl
  omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem family_range {n: ℕ} {A Y: Finset Point} (h: IsGC n A) {V: Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f: V →ₗ[ℝ] Curve)
    (deg: ∀ v, (f v).totalDegree ≤ n) (van: ∀ v, ∀ p ∈ A, p ∉ Y → valAt p (f v) = 0) :
    (Y.card < finrank ℝ V → ∃ v ≠ 0, f v = 0) ∧
    (Function.Injective f → finrank ℝ V = Y.card → ∀ P: Curve, P.totalDegree ≤ n →
      (∀ p ∈ A, p ∉ Y → valAt p P = 0) → ∃ v, f v = P) := by
  let g: V →ₗ[ℝ] (↥Y → ℝ) := LinearMap.pi fun y => (valAt y.val).toLinearMap.comp f
  have ker (v: V) (w: Curve) (dw: w.totalDegree ≤ n) (zw: ∀ p ∈ A, p ∉ Y → valAt p w = 0)
      (e: ∀ y: ↥Y, valAt y.val (f v) = valAt y.val w): f v = w := by
    rw [← sub_eq_zero]
    apply vanishing_zero h
    · exact (totalDegree_sub _ _).trans (max_le (deg v) dw)
    intro p hp
    rw [map_sub,sub_eq_zero]
    by_cases py: p ∈ Y
    · exact e ⟨p,py⟩
    rw [van v p hp py,zw p hp py]
  have dimY: finrank ℝ (↥Y → ℝ) = Y.card := by rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
  constructor
  · intro lt
    have ni: ¬ Function.Injective g := fun i => by
      have := LinearMap.finrank_le_finrank_of_injective i
      omega
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff] at ni
    push Not at ni
    obtain ⟨v,hv,nz⟩ := ni
    refine ⟨v,nz,ker v 0 (by simp) (by simp) fun y => ?_⟩
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  intro inj e P dP zP
  have gi: Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro v hv
    refine (map_eq_zero_iff f inj).mp (ker v 0 (by simp) (by simp) fun y => ?_)
    simpa [g] using congrFun (LinearMap.mem_ker.mp hv) y
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans dimY.symm)).mp gi
    (fun y => valAt y.val P)
  exact ⟨v,ker v P dP zP fun y => congrFun hv y⟩
def mulBy (G: Curve) (d: ℕ): DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G: Curve} (nz: G ≠ 0) (d: ℕ): Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d: ℕ} (w: DSpace d): w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem tight_dvd {n d e: ℕ} {A Y: Finset Point} (h: IsGC n A) {G: Curve} (nz: G ≠ 0)
    (dg: G.totalDegree ≤ e) (le: e + d ≤ n) (zero: ∀ p ∈ A, p ∉ Y → valAt p G = 0)
    (size: Y.card = (d+2)*(d+1)/2) {P: Curve} (dP: P.totalDegree ≤ n)
    (zP: ∀ p ∈ A, p ∉ Y → valAt p P = 0): G ∣ P := by
  obtain ⟨v,hv⟩ := (family_range h (mulBy G d)
    (fun v => (totalDegree_mul _ _).trans ((Nat.add_le_add dg (deg_mem v)).trans le))
    (fun v p hp py => by
      change valAt p (G * v.val) = 0
      rw [map_mul,zero p hp py,zero_mul])).2 (mulBy_inj nz d)
      ((dim_space d).trans size.symm) P dP zP
  exact ⟨v.val,hv.symm⟩
theorem form_deg {u: Equation} (hu: proper u): (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
theorem deg_prime {f: Curve} (deg: f.totalDegree = 1): Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf: f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u: Equation} (hu: proper u): Prime (form u) := deg_prime (form_deg hu)
theorem linear_form {p: Curve} (hp: p.totalDegree ≤ 1): ∃ u, p = form u := by
  let g: Equation →ₗ[ℝ] DSpace 1 :=
    { toFun := fun u => ⟨form u,(mem_restrictTotalDegree _ _ _).mpr (form_degree u)⟩
      map_add' := fun u v => Subtype.ext (by simp [form]; ring)
      map_smul' := fun a v => Subtype.ext (by simp [form,smul_eq_C_mul]; ring) }
  have inj: Function.Injective g := by
    intro u v e
    have q (z: Point): valAt z (form u) = valAt z (form v) :=
      congrArg (fun w: DSpace 1 => valAt z w.val) e
    have a := q (0,0)
    have b := q (1,0)
    have d := q (0,1)
    simp [form,valAt] at a b d
    ext <;> linarith
  have dim: finrank ℝ Equation = finrank ℝ (DSpace 1) := by rw [dim_space]; simp
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  exact ⟨u,(congrArg Subtype.val hu).symm⟩
theorem split_dvd {F: Finset (Finset Point)} {f: Finset Point → Curve}
    (pr: ∀ t ∈ F, Prime (f t)) {c: Curve} (d: c ∣ ∏ t ∈ F, f t) :
    ∃ G ⊆ F, Associated c (∏ t ∈ G, f t) := by
  induction F using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty] at d
    exact ⟨∅,Subset.rfl,by rw [prod_empty]; exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one d)⟩
  | @insert a s ha ih =>
    rw [prod_insert ha] at d
    obtain ⟨c₁,c₂,h₁,h₂,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨G,sub,as⟩ := ih (fun t ht => pr t (mem_insert_of_mem ht)) h₂
    rcases (pr a (mem_insert_self ..)).irreducible.dvd_iff.mp h₁ with un | eq
    · exact ⟨G,sub.trans (subset_insert ..),((associated_isUnit_mul_left_iff un).mpr (Associated.refl _)).trans as⟩
    refine ⟨insert a G,insert_subset_insert _ sub,?_⟩
    rw [prod_insert (fun m => ha (sub m))]
    exact eq.symm.mul_mul as
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A: Finset Point) (u: Finset Point → Equation): Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A: Finset Point): ∃ u, Eqs A u := by
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u: Finset Point → Equation) (T: Finset (Finset Point)): Curve := ∏ t ∈ T, form (u t)
variable {A: Finset Point} {S: Point → Finset (Finset Point)} {u: Finset Point → Equation}
  {T: Finset (Finset Point)} {L M: Finset Point}
theorem Eqs.mem (hu: Eqs A u) {t: Finset Point} (ht: IsLine A t) {p: Point} (hp: p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu: Eqs A u) (lines: ∀ t ∈ T, IsLine A t) {p: Point} (hp: p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu: Eqs A u) (hl: IsLine A L) (hm: IsLine A M)
    (d: form (u L) ∣ form (u M)): L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu: Eqs A u) (lines: ∀ t ∈ T, IsLine A t) (hl: IsLine A L)
    (d: form (u L) ∣ lp u T): L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
theorem assoc_facts {F P: Curve} (nz: P ≠ 0) (as: Associated F P) :
    F.totalDegree = P.totalDegree ∧ (∀ p, valAt p F = 0 ↔ valAt p P = 0) := by
  obtain ⟨w,hw⟩ := as.dvd
  obtain ⟨v,hv⟩ := as.symm.dvd
  have nF: F ≠ 0 := fun e => nz (by rw [hw,e,zero_mul])
  have nw: w ≠ 0 := fun e => nz (by rw [hw,e,mul_zero])
  have nv: v ≠ 0 := fun e => nF (by rw [hv,e,mul_zero])
  have a := (congrArg totalDegree hw).trans (totalDegree_mul_of_isDomain nF nw)
  have b := (congrArg totalDegree hv).trans (totalDegree_mul_of_isDomain nz nv)
  exact ⟨by omega,fun p => ⟨fun z => by rw [hw,map_mul,z,zero_mul],
    fun z => by rw [hv,map_mul,z,zero_mul]⟩⟩
theorem Eqs.split (hu: Eqs A u) (lines: ∀ t ∈ T, IsLine A t) {F: Curve} (d: F ∣ lp u T) :
    ∃ G ⊆ T, G.card = F.totalDegree ∧ (∀ p ∈ A, valAt p F = 0 ↔ p ∈ G.biUnion id) ∧
      ∀ t ∈ G, form (u t) ∣ F := by
  obtain ⟨G,sub,as⟩ := split_dvd (F := T) (f := fun t => form (u t)) (c := F)
    (fun t ht => form_prime (hu t (lines t ht)).1) d
  have good: ∀ t ∈ G, proper (u t) := fun t ht => (hu t (lines t (sub ht))).1
  have nz: lp u G ≠ 0 := prod_ne_zero_iff.mpr fun t ht => form_ne_zero (good t ht)
  obtain ⟨a,b⟩ := assoc_facts (P := lp u G) nz as
  have n: (lp u G).totalDegree = G.card := partner_product good
  refine ⟨G,sub,n.symm.trans a.symm,?_,?_⟩
  · intro p hp
    exact (b p).trans (hu.zero (fun t ht => lines t (sub ht)) hp)
  intro t ht
  have one: form (u t) ∣ lp u G := dvd_prod_of_mem _ ht
  exact one.trans as.symm.dvd
theorem cover_product (cov: ∀ y ∈ A, IsCover A y (S y)) (hu: Eqs A u) {y: Point} (hy: y ∈ A) :
    (lp u (S y)).totalDegree ≤ 7 ∧ ∀ p ∈ A, valAt p (lp u (S y)) = 0 ↔ p ≠ y := by
  obtain ⟨n,lines,eq⟩ := cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
structure Quartic (A: Finset Point) (S: Point → Finset (Finset Point)) (L: Finset Point)
    (F: Curve): Prop where
  nz: F ≠ 0
  deg: F.totalDegree = 4
  zero: ∀ p ∈ A, p ∉ L → p ∉ users A S L → valAt p F = 0
variable (h: IsGC 7 A) (c: Capped A 6) (cov: ∀ y ∈ A, IsCover A y (S y)) (hu: Eqs A u)
include h c cov
omit h c cov in
theorem Quartic.off {F: Curve} (q: Quartic A S L F) (hu: Eqs A u) (hl: IsLine A L) :
    ∀ p ∈ A, p ∉ users A S L → valAt p (form (u L) * F) = 0 := by
  intro p hp no
  rw [map_mul,mul_eq_zero,hu.mem hl hp]
  exact or_iff_not_imp_left.mpr fun a => q.zero p hp a no
include hu
omit h c in
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Aligned (x y z: Point): Prop :=
  (y.1-x.1)*(z.2-x.2) = (y.2-x.2)*(z.1-x.1)
theorem Aligned.symm {x y z: Point} (h: Aligned x y z): Aligned x z y := by
  unfold Aligned at *; linarith
theorem Aligned.trans {x y z w: Point} (ne: y ≠ x) (h: Aligned x y z) (g: Aligned x y w) :
    Aligned x z w := by
  unfold Aligned at *
  by_cases a: y.1 - x.1 = 0
  · have b: y.2 - x.2 ≠ 0 := fun b => ne (Prod.ext (sub_eq_zero.mp a) (sub_eq_zero.mp b))
    apply mul_left_cancel₀ b
    linear_combination (z.2-x.2)*g - (w.2-x.2)*h
  · apply mul_left_cancel₀ a
    linear_combination (z.1-x.1)*g - (w.1-x.1)*h
def join (y z: Point): Equation := (y.2-z.2, z.1-y.1, y.1*z.2-z.1*y.2)
theorem join_proper {y z: Point} (ne: y ≠ z): proper (join y z) := by
  unfold proper join
  by_contra! h
  exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
theorem join_left (y z: Point): through (join y z) y := by unfold through join; ring
theorem join_right (y z: Point): through (join y z) z := by unfold through join; ring
theorem join_through {x y z: Point}: through (join y z) x ↔ Aligned x y z := by
  unfold through join Aligned
  constructor <;> intro h <;> linarith
theorem pairing_separator (x: Point): ∀ (d: ℕ) (E: Finset Point), x ∉ E → E.card ≤ 2*d →
    (∀ y ∈ E, (E.filter (Aligned x y)).card ≤ d) →
    ∃ G: Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
  intro d
  induction d with
  | zero =>
    intro E _ c _
    have: E = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,by simp,by simp,by simp⟩
  | succ d ih =>
    intro E xE c g
    rcases E.eq_empty_or_nonempty with rfl | non
    · exact ⟨1,by simp,by simp,by simp⟩
    have ref (y: Point): Aligned x y y := by unfold Aligned; ring
    have ext (P: Curve) (E': Finset Point) (dp: P.totalDegree ≤ 1) (xp: valAt x P ≠ 0)
        (sub: E' ⊆ E) (rest: ∀ y ∈ E, y ∉ E' → valAt y P = 0) (c': E'.card ≤ 2*d)
        (g': ∀ y ∈ E', (E'.filter (Aligned x y)).card ≤ d) :
        ∃ G: Curve, G.totalDegree ≤ d+1 ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 := by
      obtain ⟨G,dg,xg,zg⟩ := ih E' (fun h => xE (sub h)) c' g'
      refine ⟨P*G,(totalDegree_mul ..).trans (by omega),by rw [map_mul]; exact mul_ne_zero xp xg,?_⟩
      intro y hy
      rw [map_mul]
      by_cases m: y ∈ E'
      · rw [zg y m,mul_zero]
      · rw [rest y hy m,zero_mul]
    obtain ⟨y,hy,my⟩ := exists_max_image E (fun y => (E.filter (Aligned x y)).card) non
    have yx: y ≠ x := fun e => xE (e ▸ hy)
    by_cases all: ∀ z ∈ E, Aligned x y z
    · have eq: E.filter (Aligned x y) = E := filter_true_of_mem all
      have b := g y hy
      rw [eq] at b
      obtain ⟨P,dp,zp,xp⟩ := line_separates_two yx
      have k: (E.erase y).card ≤ d := by rw [card_erase_of_mem hy]; omega
      refine ext P (E.erase y) dp xp (erase_subset ..) ?_ (by omega)
        (fun w _ => (card_le_card (filter_subset ..)).trans k)
      intro w hw nw
      have: w = y := by by_contra q; exact nw (mem_erase.mpr ⟨q,hw⟩)
      exact this ▸ zp
    push Not at all
    obtain ⟨z₀,hz₀,nz₀⟩ := all
    obtain ⟨z,hz,mz⟩ := exists_max_image (E.filter fun z => ¬ Aligned x y z)
      (fun y => (E.filter (Aligned x y)).card) ⟨z₀,mem_filter.mpr ⟨hz₀,nz₀⟩⟩
    obtain ⟨zE,nz⟩ := mem_filter.mp hz
    have yz: y ≠ z := fun e => nz (e ▸ ref y)
    refine ext (form (join y z)) ((E.erase y).erase z) (form_degree _)
      (fun e => nz (join_through.mp ((form_through _ _).mp e)))
      ((erase_subset ..).trans (erase_subset ..)) ?_ ?_ ?_
    · intro w hw nw
      apply (form_through _ _).mpr
      by_cases q: w = y
      · exact q ▸ join_left y z
      · have: w = z := by by_contra r; exact nw (mem_erase.mpr ⟨r,mem_erase.mpr ⟨q,hw⟩⟩)
        exact this ▸ join_right y z
    · rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,zE⟩),card_erase_of_mem hy]; omega
    intro w hw
    have wE: w ∈ E := mem_of_mem_erase (mem_of_mem_erase hw)
    have mono: ((E.erase y).erase z).filter (Aligned x w) ⊆ E.filter (Aligned x w) :=
      filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))
    have drop (v: Point) (hv: v ∈ E) (a: Aligned x w v)
        (out: v ∉ (E.erase y).erase z) :
        (((E.erase y).erase z).filter (Aligned x w)).card ≤ d := by
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,fun e => by
        have m: v ∈ E.filter (Aligned x w) := mem_filter.mpr ⟨hv,a⟩
        rw [← e] at m
        exact out (mem_filter.mp m).1⟩)
      have := g w wE
      omega
    by_cases a: Aligned x w y
    · exact drop y hy a (by simp)
    by_cases b: Aligned x w z
    · exact drop z zE b (by simp)
    have dis {p q: Point} (n: ¬ Aligned x p q) :
        Disjoint (E.filter (Aligned x p)) (E.filter (Aligned x q)) := by
      refine disjoint_left.mpr fun v hv hv' => n ?_
      have a1 := (mem_filter.mp hv).2
      have a2 := (mem_filter.mp hv').2
      exact Aligned.trans (fun e => xE (e ▸ (mem_filter.mp hv).1)) a1.symm a2.symm
    have three := card_le_card (union_subset (union_subset
      (filter_subset (Aligned x w) E) (filter_subset (Aligned x y) E)) (filter_subset (Aligned x z) E))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis b,dis nz⟩),
      card_union_of_disjoint (dis a)] at three
    have h1 := my w wE
    have h2 := mz w (mem_filter.mpr ⟨wE,fun e => a e.symm⟩)
    have h3 := my z zE
    have h4 := card_le_card mono
    have h5: 0 < (E.filter (Aligned x w)).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨wE,ref w⟩⟩
    omega
theorem small_separator {x: Point} {d: ℕ} {E: Finset Point} (xE: x ∉ E) (c: E.card ≤ d) :
    ∃ G: Curve, G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ E, valAt y G = 0 :=
  pairing_separator x d E xE (by omega) (fun _ _ => (card_le_card (filter_subset ..)).trans c)
theorem collinear_of_dependent {D: Finset Point} {d: ℕ} (non: D.Nonempty)
    (dep: ∀ y ∈ D, ¬ CanSep d D y)
    (few: ∀ E ⊆ D, (∀ y ∈ E, CanSep d E y) → E.card ≤ 2*d) :
    ∃ u: Equation, proper u ∧ (∀ y ∈ D, through u y) ∧ d+2 ≤ D.card := by
  have bad: (D.powerset.filter fun E => ∃ y ∈ E, ¬ CanSep d E y).Nonempty := by
    obtain ⟨y,hy⟩ := non
    exact ⟨D,mem_filter.mpr ⟨mem_powerset_self D,y,hy,dep y hy⟩⟩
  obtain ⟨E,hE,least⟩ := exists_min_image _ card bad
  obtain ⟨ED,x,hx,nx⟩ := mem_filter.mp hE
  rw [mem_powerset] at ED
  have sep: ∀ y ∈ E.erase x, CanSep d (E.erase x) y := by
    by_contra! h
    have := least _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x E).trans ED),h⟩)
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have c := few _ ((erase_subset x E).trans ED) sep
  obtain ⟨y,hy,big⟩: ∃ y ∈ E.erase x, d+1 ≤ ((E.erase x).filter (Aligned x y)).card := by
    by_contra! h
    obtain ⟨G,a,b,z⟩ := pairing_separator x d (E.erase x) (notMem_erase _ _) c
      (fun y hy => by have := h y hy; omega)
    exact nx ⟨G,a,b,fun y hy ne => z y (mem_erase.mpr ⟨ne,hy⟩)⟩
  have xy: x ≠ y := (ne_of_mem_erase hy).symm
  let u := join x y
  have pu: proper u := join_proper xy
  let P := D.filter (through u)
  have xP: x ∈ P := mem_filter.mpr ⟨ED hx,join_left x y⟩
  have onu {v: Point} (a: Aligned x y v): through u v :=
    join_through.mpr (by unfold Aligned at *; linarith)
  have bigP: d+1 ≤ (P.erase x).card := big.trans (card_le_card fun v hv => by
    obtain ⟨m,a⟩ := mem_filter.mp hv
    obtain ⟨n,e⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨n,mem_filter.mpr ⟨ED e,onu a⟩⟩)
  rw [card_erase_of_mem xP] at bigP
  refine ⟨u,pu,?_,(show d+2 ≤ P.card by omega).trans (card_le_card (filter_subset ..))⟩
  by_contra! h
  obtain ⟨w,hw,nw⟩ := h
  let Q := D.filter fun v => ¬ through u v
  have mQ {v: Point}: v ∈ Q ↔ v ∈ D ∧ ¬ through u v := mem_filter
  have off (B: Finset Point) (w: Point) (nw: ¬ through u w) (wB: w ∉ B) (c: B.card+1 ≤ d) :
      ∃ G: Curve, G.totalDegree ≤ d ∧ valAt w G ≠ 0 ∧
        (∀ y ∈ B, valAt y G = 0) ∧ ∀ y, through u y → valAt y G = 0 := by
    obtain ⟨G,dg,wg,zg⟩ := small_separator wB (le_refl B.card)
    refine ⟨form u * G,(totalDegree_mul ..).trans (by have := form_degree u; omega),?_,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero (fun e => nw ((form_through ..).mp e)) wg
    · intro y hy; rw [map_mul,zg y hy,mul_zero]
    · intro y hy; rw [map_mul,(form_through ..).mpr hy,zero_mul]
  by_cases many: d ≤ Q.card
  · obtain ⟨T,TQ,Tc⟩ := exists_subset_card_eq many
    obtain ⟨R,RP,Rc⟩ := exists_subset_card_eq (show d+1 ≤ P.card by omega)
    have dis: Disjoint T R := disjoint_left.mpr fun v a b =>
      (mQ.mp (TQ a)).2 (mem_filter.mp (RP b)).2
    have := few (T ∪ R) (union_subset (TQ.trans (filter_subset ..)) (RP.trans (filter_subset ..))) (by
      intro v hv
      rcases mem_union.mp hv with vT | vR
      · obtain ⟨G,a,b,z,z'⟩ := off (T.erase v) v (mQ.mp (TQ vT)).2 (notMem_erase _ _)
          (by rw [card_erase_of_mem vT]; have := card_pos.mpr ⟨v,vT⟩; omega)
        refine ⟨G,a,b,fun y hy ne => ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact z y (mem_erase.mpr ⟨ne,yT⟩)
        · exact z' y (mem_filter.mp (RP yR)).2
      · have vu: through u v := (mem_filter.mp (RP vR)).2
        have vT: v ∉ T := fun a => disjoint_left.mp dis a vR
        have dis': Disjoint T (R.erase v) := dis.mono_right (erase_subset ..)
        have rc: (R.erase v).card = d := by rw [card_erase_of_mem vR]; omega
        have col {p q: Point} (pv: p ≠ v) (hp: through u p) (hq: Aligned v p q) :
            through u q :=
          through_of_shared (join_proper pv.symm) pv.symm (join_left v p) (join_right v p)
            vu hp (join_through.mpr (by unfold Aligned at *; linarith))
        obtain ⟨G,a,b,z⟩ := pairing_separator v d (T ∪ R.erase v)
          (fun e => (mem_union.mp e).elim vT (notMem_erase v R))
          (by rw [card_union_of_disjoint dis']; omega) (by
            intro p hp
            rcases mem_union.mp hp with pT | pR
            · refine (card_le_card (fun q hq => ?_)).trans Tc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact qT
              · exact ((mQ.mp (TQ pT)).2 (col (ne_of_mem_erase qR)
                  (mem_filter.mp (RP (mem_of_mem_erase qR))).2 a.symm)).elim
            · refine (card_le_card (fun q hq => ?_)).trans rc.le
              obtain ⟨m,a⟩ := mem_filter.mp hq
              rcases mem_union.mp m with qT | qR
              · exact ((mQ.mp (TQ qT)).2 (col (ne_of_mem_erase pR)
                  (mem_filter.mp (RP (mem_of_mem_erase pR))).2 a)).elim
              · exact qR)
        refine ⟨G,a,b,fun y hy ne => z y ?_⟩
        rcases mem_union.mp hy with yT | yR
        · exact mem_union_left _ yT
        · exact mem_union_right _ (mem_erase.mpr ⟨ne,yR⟩))
    rw [card_union_of_disjoint dis] at this
    omega
  · have wQ: w ∈ Q := mQ.mpr ⟨hw,nw⟩
    obtain ⟨G,a,b,z,z'⟩ := off (Q.erase w) w nw (notMem_erase _ _)
      (by rw [card_erase_of_mem wQ]; have := card_pos.mpr ⟨w,wQ⟩; omega)
    refine dep w hw ⟨G,a,b,fun y hy ne => ?_⟩
    by_cases t: through u y
    · exact z' y t
    · exact z y (mem_erase.mpr ⟨ne,mQ.mpr ⟨hy,t⟩⟩)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev tri (d: ℕ): ℕ := (d+2)*(d+1)/2
def MaxUnion (A: Finset Point) (W: Finset (Finset Point)): Prop :=
  (∀ t ∈ W, IsLine A t) ∧ (W.biUnion id).card + tri (7-W.card) = 36
theorem rest_separates {A: Finset Point} {x: Point} (hx: x ∈ A) {F W: Finset (Finset Point)}
    (cov: IsCover A x F) (sub: W ⊆ F) {u: Finset Point → Equation}
    (line: ∀ t, IsLine A t → t = lineSet A (u t)) :
    Separates (7-W.card) (A \ W.biUnion id) x (∏ t ∈ F \ W, form (u t)) := by
  refine ⟨?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    have b := sum_le_sum (s := F \ W) (fun t _ => form_degree (u t))
    simpa [card_sdiff_of_subset sub,cov.1] using b
  · rw [map_prod]
    refine prod_ne_zero_iff.mpr fun t ht e => ?_
    have k := (mem_sdiff.mp ht).1
    have b: x ∈ F.biUnion id := mem_biUnion.mpr ⟨t,k,by
      change x ∈ t
      rw [line t (cov.2.1 t k)]
      exact mem_filter.mpr ⟨hx,(form_through _ _).mp e⟩⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  · intro y hy ne
    obtain ⟨ya,out⟩ := mem_sdiff.mp hy
    have a: y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,ya⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
    change y ∈ t at yt
    rw [map_prod]
    refine prod_eq_zero (mem_sdiff.mpr ⟨ht,fun w => out (mem_biUnion.mpr ⟨t,w,yt⟩)⟩)
      ((form_through _ _).mpr ?_)
    rw [line t (cov.2.1 t ht)] at yt
    exact (mem_filter.mp yt).2
theorem uses_of_separator {A: Finset Point} (h: IsGC 7 A) {x: Point}
    {F W: Finset (Finset Point)} (cov: IsCover A x F) (size: W.card ≤ 7)
    (lines: ∀ t ∈ W, IsLine A t ∧ t.Nonempty) (hx: x ∈ A \ W.biUnion id)
    (sep: CanSep (7-W.card) (A \ W.biUnion id) x): W ⊆ F := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht: t ∈ W) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq cov.1).symm
  let L: Fin 7 → Equation := fun i => u (e i).val
  have ls (i: Fin 7): (e i).val = lineSet A (L i) := (hu _ (cov.2.1 _ (e i).property)).2
  have av (t) (ht: t ∈ W): ¬ through (u t) x := fun m =>
    avoid (mem_biUnion.mpr ⟨t,ht,by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩⟩)
  have al (i: Fin 7): ¬ through (L i) x := by
    intro m
    have bad: x ∈ F.biUnion id := mem_biUnion.mpr ⟨_,(e i).property,by
      rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩⟩
    rw [cov.2.2] at bad
    exact notMem_erase _ _ bad
  obtain ⟨T,td,tn,tz⟩ := sep
  let B := ∏ t ∈ W, form (u t)
  have bn: valAt x B ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun t ht he => av t ht ((form_through _ _).mp he)
  have bd: (B*T).totalDegree ≤ 7 := by
    have b: B.totalDegree ≤ W.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := W) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz: ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit: y ∈ W.biUnion id
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      rw [map_prod]
      exact mul_eq_zero_of_left (prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)) _
    exact mul_eq_zero_of_right _ (tz _ (mem_sdiff.mpr ⟨hy,hit⟩) ne)
  have pd: (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ: Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz: ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit: y ∈ F.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m: y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (fun e => mul_ne_zero bn tn
    (by rw [← map_mul,e,map_zero])) pz bz
  intro t ht
  have di: form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt: (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
theorem union_lines_capacity {A: Finset Point} (h: IsGC 7 A) {W: Finset (Finset Point)}
    (size: W.card ≤ 7) (lines: ∀ t ∈ W, IsLine A t) :
    (W.biUnion id).card + tri (7-W.card) ≤ 36 := by
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have e: W.biUnion id = W.biUnion (fun t => lineSet A (u t)) :=
    biUnion_congr rfl fun t ht => (hu t (lines t ht)).2
  rw [e]
  exact union_capacity h W u (fun t ht => (hu t (lines t ht)).1) size
theorem canSep_of_rest {Y Z: Finset Point} {d: ℕ} {y: Point} (hy: y ∈ Z)
    (rest: ∀ z ∈ Z, z ∉ Y → CanSep d Z z) (sep: CanSep d Y y): CanSep d Z y := by
  by_contra no
  obtain ⟨G,dg,gy,gz⟩ := sep
  obtain ⟨z,hz,ne,nz,gn⟩ := second_nonuser hy no dg gy
  by_cases m: z ∈ Y
  · exact gn (gz z m ne)
  · exact nz (rest z hz m)
theorem fixed_dichotomy {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {W: Finset (Finset Point)} {d: ℕ} (pos: 1 ≤ d)
    (size: W.card + d = 7) (non: (A.filter fun x => W ⊆ S x).Nonempty)
    (big: tri d < (A.filter fun x => W ⊆ S x).card + 2*d + 1) :
    (MaxUnion A W ∧ (A.filter fun x => W ⊆ S x).card = tri d) ∨
    ∃ N, N ∉ W ∧ MaxUnion A (insert N W) ∧ (A.filter fun x => W ⊆ S x).card + (d+1) = tri d := by
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx: x ∈ U): x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx: x ∈ U): W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht: t ∈ W): IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht: t ∈ W): IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA: Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx: x ∈ U): x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed: 7 - W.card = d := by omega
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx: x ∈ U): CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY: D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have UY: U ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨ua hy,away hy⟩
  have dep: ∀ y ∈ D, ¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz: z ∈ A \ Z) (nd: z ∉ D): CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have indep (E) (ED: E ⊆ D) (sep: ∀ y ∈ E, CanSep d E y): E.card + U.card ≤ tri d := by
    have dis: Disjoint E U := disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (ED a)).2 (mem_union_right _ b)
    rw [← card_union_of_disjoint dis]
    by_contra! c
    obtain ⟨y,hy,ny⟩ := exists_nonuser c
    have mono {z} (s: CanSep d (A \ Z) z): CanSep d (E ∪ U) z := by
      obtain ⟨G,a,b,c⟩ := s
      exact ⟨G,a,b,fun y hy => c y (union_subset (ED.trans DY) UY hy)⟩
    rcases mem_union.mp hy with yE | yU
    · exact ny (canSep_of_rest hy (fun z hz nz =>
        mono (us z ((mem_union.mp hz).resolve_left nz))) (sep y yE))
    · exact ny (mono (us y yU))
  have count: Z.card + U.card + D.card = 36 := by
    have dis: Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  have up: U.card ≤ tri d := by simpa using indep ∅ (empty_subset _) (by simp)
  have capW := union_lines_capacity h (by omega: W.card ≤ 7) lines
  rw [ed] at capW
  change Z.card + tri d ≤ 36 at capW
  rcases D.eq_empty_or_nonempty with e | nonD
  · left
    rw [e,card_empty] at count
    exact ⟨⟨lines,by rw [ed]; change Z.card + _ = 36; omega⟩,by change U.card = _; omega⟩
  right
  obtain ⟨v,pv,on,long⟩ := collinear_of_dependent nonD dep (fun E ED sep => by
    have := indep E ED sep
    change tri d < U.card + 2*d+1 at big
    omega)
  let N := lineSet A v
  have DN: D ⊆ N := fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,on y hy⟩
  have nW: N ∉ W := by
    intro m
    obtain ⟨y,hy⟩ := nonD
    exact (mem_sdiff.mp (DY hy)).2 (mem_biUnion.mpr ⟨N,m,DN hy⟩)
  have linesN: ∀ t ∈ insert N W, IsLine A t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨v,pv,rfl⟩
    · exact lines t m
  have szN: (insert N W).card = W.card + 1 := card_insert_of_notMem nW
  have capN := union_lines_capacity h (by omega: (insert N W).card ≤ 7) linesN
  have cover: Z.card + D.card ≤ ((insert N W).biUnion id).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun y a b => (mem_sdiff.mp (DY b)).2 a)]
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with a | b
    · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨t,mem_insert_of_mem ht,yt⟩
    · exact mem_biUnion.mpr ⟨N,mem_insert_self ..,DN b⟩
  obtain ⟨E,ED,Ec⟩ := exists_subset_card_eq (show d+1 ≤ D.card by omega)
  have ind := indep E ED (fun y hy => by
    obtain ⟨G,a,b,c⟩ := small_separator (d := d) (notMem_erase y E)
      (by rw [card_erase_of_mem hy]; omega)
    exact ⟨G,a,b,fun z hz ne => c z (mem_erase.mpr ⟨ne,hz⟩)⟩)
  have e: tri (7-(insert N W).card) + (d+1) = tri d := by
    rw [szN,show 7-(W.card+1) = d-1 by omega]
    obtain ⟨k,rfl⟩: ∃ k, d = k+1 := ⟨d-1,by omega⟩
    have a: (k+1+2)*(k+1+1) = (k+2)*(k+1) + 2*(k+2) := by ring
    simp only [tri,Nat.add_sub_cancel]
    rw [a,Nat.add_mul_div_left _ _ (by decide)]
  refine ⟨N,nW,⟨linesN,?_⟩,?_⟩
  · change Z.card + U.card + D.card = 36 at count
    omega
  · change U.card + (d+1) = tri d
    omega
end
end OMA.S_g_gasca_maeztu_7
namespace BinaryGrowth
open Polynomial Module
variable {K: Type*} [Field K]
theorem seven_profile (V: ℕ → Space K) [∀ i, FiniteDimensional K (V i)]
    (bd: ∀ i, ∀ p ∈ V i, p.natDegree ≤ i) (up: ∀ i, Up (V i) ≤ V (i+1))
    (top: finrank K (V 7) = 7) (many: 10 ≤ ∑ i ∈ Finset.range 7, finrank K (V i))
    (six: ∃ p ∈ V 6, p.natDegree = 6) :
    (∃ g: K[X], 1 ≤ g.natDegree ∧ ∀ p ∈ V 6, g ∣ p) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 11 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 1 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 3 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 6) ∨
    ((∑ i ∈ Finset.range 7, finrank K (V i)) = 10 ∧ (∑ i ∈ Finset.range 4, finrank K (V i)) = 0 ∧
      (∑ i ∈ Finset.range 5, finrank K (V i)) = 2 ∧ (∑ i ∈ Finset.range 6, finrank K (V i)) = 5) := by
  have step (i: ℕ) (h: 0 < finrank K (V i)) :
      finrank K (V i) + 1 ≤ finrank K (V (i+1)) :=
    (growth (V i) h (bd i)).trans (Submodule.finrank_mono (up i))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at many ⊢
  obtain ⟨p,hp,hp6⟩ := six
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  have h5 := step 5
  have h6 := step 6
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  have pos: 0 < finrank K (V 6) := by by_contra! hn; omega
  have last := h6 pos
  by_cases hi: finrank K (V 6) = 6
  · have small: finrank K (Up (V 6)) ≤ finrank K (V 7) := Submodule.finrank_mono (up 6)
    obtain ⟨g,_,hg⟩ := equality (V 6) pos (bd 6) (by omega)
    exact Or.inl ⟨g,by have := (hg p hp).2; omega,fun q hq => (hg q hq).1⟩
  by_cases five: 0 < finrank K (V 5) ∧ finrank K (V 6) ≤ finrank K (V 5) + 1
  · have small: finrank K (Up (V 5)) ≤ finrank K (V 6) := Submodule.finrank_mono (up 5)
    have eq: Up (V 5) = V 6 := Submodule.eq_of_le_of_finrank_eq (up 5) (by
      have := growth (V 5) five.1 (bd 5); omega)
    obtain ⟨g,_,hg⟩ := equality (V 5) five.1 (bd 5) (by omega)
    have aux (q: K[X]) (hq: q ∈ V 6): g ∣ q ∧ q.natDegree ≤ g.natDegree + finrank K (V 5) := by
      rw [←eq] at hq
      obtain ⟨a,ha,b,⟨c,hc,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hq
      change g ∣ a + X*c ∧ (a + X*c).natDegree ≤ _
      refine ⟨dvd_add (hg a ha).1 (dvd_mul_of_dvd_right (hg c hc).1 _),?_⟩
      have d1 := (hg a ha).2
      have d2 := (hg c hc).2
      have := natDegree_add_le a (X*c)
      have hm := natDegree_mul_le (p := (X: K[X])) (q := c)
      rw [natDegree_X] at hm
      omega
    exact Or.inl ⟨g,by have := (aux p hp).2; omega,fun q hq => (aux q hq).1⟩
  right
  omega
end BinaryGrowth
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset Polynomial Module
open scoped Classical
theorem users_growth {A: Finset Point} (h: IsGC 7 A)
    (S: Point → Finset (Finset Point)) (cov: ∀ y ∈ A, IsCover A y (S y))
    {l: Finset Point} (hl: IsLine A l) (non: (users A S l).Nonempty) :
    let R := A \ (l ∪ users A S l)
    ∃ m b: ℝ, (∀ i, ∀ p ∈ V m b R i, p.natDegree ≤ i) ∧
      (∀ i, BinaryGrowth.Up (V m b R i) ≤ V m b R (i+1)) ∧ finrank ℝ (V m b R 7) = l.card ∧
      (∀ d, ∑ i ∈ range (d+1), finrank ℝ (V m b R i) = finrank ℝ (I R d)) ∧
      finrank ℝ (I R 6) = (users A S l).card ∧ (∃ p ∈ V m b R 6, p.natDegree = 6) ∧
      ∀ g: ℝ[X], (∀ p ∈ V m b R 6, g ∣ p) → ∃ W: Finset (Finset Point),
        g.natDegree + 1 ≤ W.card ∧ l ∈ W ∧ ∀ x ∈ users A S l, W ⊆ S x := by
  let U := users A S l
  obtain ⟨x,hx⟩ := non
  have base (y) (hy: y ∈ U): y ∈ A := (mem_filter.mp hy).1
  have xl (y) (hy: y ∈ U): l ∈ S y := (mem_filter.mp hy).2
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have line (t) (ht: IsLine A t) := (hu t ht).2
  have all (t) (ht: t ∈ U.biUnion S): IsLine A t := by
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp ht
    exact (cov _ (base y hy)).2.1 t ht
  obtain ⟨m,b,avoid,deg,sep⟩ := transverse_forms (A := A) (U.biUnion S) u
    (fun t ht => (hu t (all t ht)).1) (fun t ht => line t (all t ht))
  let R := A \ (l ∪ U)
  let f := fun t => restrictLine m b (form (u t))
  have px (y) (hy: y ∈ U): (∏ t ∈ (S y).erase l, f t) ∈ V m b R 6 := user_product cov m b line hy
  have av: ∀ p ∈ R, p.2 ≠ m*p.1+b := fun p hp => avoid p (mem_sdiff.mp hp).1
  obtain ⟨bd,up,step,_⟩ := all_slices m b R av
  have ranks: finrank ℝ (I R 6) = U.card ∧ finrank ℝ (I R 7) = l.card + U.card :=
    user_ranks_general h cov hl
  have top: finrank ℝ (V m b R 7) = l.card := by
    have s: finrank ℝ (V m b R 7) + finrank ℝ (I R 6) = finrank ℝ (I R 7) := step 6
    rw [ranks.1,ranks.2] at s
    exact Nat.add_right_cancel s
  have df (t) (ht: t ∈ (S x).erase l): (f t).natDegree = 1 :=
    deg t (mem_biUnion.mpr ⟨x,hx,(mem_erase.mp ht).2⟩)
  have six: (∏ t ∈ (S x).erase l, f t).natDegree = 6 := by
    have nz (t) (ht: t ∈ (S x).erase l): f t ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < (f t).natDegree by rw [df t ht]; decide)
    rw [Polynomial.natDegree_prod _ _ nz, sum_congr rfl df, sum_const, smul_eq_mul,
      mul_one, card_erase_of_mem (xl x hx), (cov x (base x hx)).1]
  refine ⟨m,b,bd,up,top,fun d => slice_sum m b R d av,ranks.1,⟨_,px x hx,six⟩,fun g dvd => ?_⟩
  obtain ⟨W,lW,lo,co⟩ := all_users_common (U := U) ⟨x,hx⟩ S xl f deg sep (g := g)
    (fun y hy => dvd _ (px y hy))
  exact ⟨W,lo,lW,co⟩
theorem MaxUnion.off_users {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {W: Finset (Finset Point)} (m: MaxUnion A W)
    (size: W.card ≤ 7): (A \ W.biUnion id).card = tri (7-W.card) ∧
      ∀ x ∈ A \ W.biUnion id, W ⊆ S x := by
  have sub: W.biUnion id ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (m.1 t ht).sub yt
  have c: (A \ W.biUnion id).card = tri (7-W.card) := by
    have := m.2
    rw [card_sdiff_of_subset sub,h.1]
    omega
  refine ⟨c,maximal_users_general h cov (by omega) (fun t ht => ⟨m.1 t ht,?_⟩) c⟩
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have e: W.biUnion id = (W.erase ∅).biUnion id := by
    ext y; simp only [mem_biUnion,id_eq,mem_erase]
    exact ⟨fun ⟨t,a,b⟩ => ⟨t,⟨ne_empty_of_mem b,a⟩,b⟩,fun ⟨t,a,b⟩ => ⟨t,a.2,b⟩⟩
  have cap := union_lines_capacity h (W := W.erase ∅) ((card_erase_le).trans (by omega))
    (fun t ht => m.1 t (mem_of_mem_erase ht))
  have p := card_pos.mpr ⟨_,ht⟩
  have q := m.2
  rw [← e,card_erase_of_mem ht] at cap
  have: tri (7-W.card) < tri (7-(W.card-1)) := by
    generalize W.card = k at *
    interval_cases k <;> decide
  omega
theorem fixed_union {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {W: Finset (Finset Point)} (size: W.card ≤ 6)
    (non: (A.filter fun x => W ⊆ S x).Nonempty)
    (big: tri (7-W.card) < (A.filter fun x => W ⊆ S x).card + 2*(7-W.card) + 1) :
    ∃ E, W ⊆ E ∧ E.card ≤ W.card + 1 ∧ MaxUnion A E ∧
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id ∧
      (A.filter fun x => W ⊆ S x).card = tri (7-E.card) := by
  have finish {E: Finset (Finset Point)} (WE: W ⊆ E) (m: MaxUnion A E) (k: E.card ≤ 7)
      (u: (A.filter fun x => W ⊆ S x).card = tri (7-E.card)) :
      (A.filter fun x => W ⊆ S x) = A \ E.biUnion id := by
    obtain ⟨c,use⟩ := m.off_users h cov k
    exact (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,WE.trans (use x hx)⟩) (by rw [c]; exact u.le)).symm
  rcases fixed_dichotomy h cov (d := 7-W.card) (by omega) (by omega) non big with
    ⟨m,u⟩ | ⟨N,nW,m,u⟩
  · exact ⟨W,Subset.rfl,by omega,m,finish Subset.rfl m (by omega) u,u⟩
  · have cN := card_insert_of_notMem nW
    have e: (A.filter fun x => W ⊆ S x).card = tri (7-(insert N W).card) := by
      rw [cN]
      generalize W.card = k at *
      interval_cases k <;> simp only [tri] at u ⊢ <;> omega
    exact ⟨insert N W,subset_insert ..,by omega,m,finish (subset_insert ..) m (by omega) e,e⟩
theorem excess_union {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {l: Finset Point} (low: 3 ≤ l.card) (high: l.card ≤ 7)
    {W: Finset (Finset Point)} (lW: l ∈ W) (size: 9 ≤ W.card + l.card)
    (common: ∀ x ∈ users A S l, W ⊆ S x) (two: 2 ≤ (users A S l).card)
    (big: tri (l.card-2) < (users A S l).card + 2*(l.card-2) + 1) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W',lW',W'W,sz⟩ := exists_subsuperset_card_eq (s := {l}) (t := W) (n := 9-l.card)
    (singleton_subset_iff.mpr lW) (by simp; omega) (by omega)
  have lm: l ∈ W' := singleton_subset_iff.mp lW'
  have eq: users A S l = A.filter fun x => W' ⊆ S x := by
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,W'W.trans (common x hx)⟩,
      fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 lm⟩⟩
  rw [eq] at two big ⊢
  obtain ⟨E,WE,c,m,off,u⟩ := fixed_union h cov (W := W') (by omega) (card_pos.mp (by omega))
    (by rw [sz,show 7-(9-l.card) = l.card-2 by omega]; exact big)
  refine ⟨E,WE lm,m,?_,off,u⟩
  have := card_le_card WE
  by_cases s: E.card + l.card = 9
  · exact Or.inl s
  refine Or.inr ⟨by omega,?_⟩
  by_contra! three
  have: 7-E.card = 0 := by omega
  rw [u,this] at two
  exact absurd two (by decide)
theorem short_caps {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {l: Finset Point} (hl: IsLine A l)
    (low: 3 ≤ l.card) (ex: BinaryGrowth.Excess l.card (users A S l).card) :
    ∃ W, l ∈ W ∧ MaxUnion A W ∧ (W.card + l.card = 9 ∨ W.card + l.card = 10 ∧ 4 ≤ l.card) ∧
      users A S l = A \ W.biUnion id ∧ (users A S l).card = tri (7-W.card) := by
  obtain ⟨W,sz,lW,co⟩ := strong_users h S cov hl ex
  unfold BinaryGrowth.Excess at ex
  refine excess_union h cov low (by omega) lW sz co (by omega) ?_
  generalize l.card = k at *
  have: k ≤ 6 := by omega
  interval_cases k <;> simp only [tri] <;> omega
theorem two_cap {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {l: Finset Point} (hl: IsLine A l)
    (small: l.card ≤ 2): (users A S l).card ≤ 1 := by
  by_contra! two
  obtain ⟨W,sz,_,co⟩ := strong_users h S cov hl (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  have xa := (mem_filter.mp hx).1
  have ya := (mem_filter.mp hy).1
  have := common_factor_count xa ne (cov x xa) (cov y ya)
  have := card_le_card (subset_inter (co x hx) (co y hy))
  omega
theorem seven_caps {A: Finset Point} (h: IsGC 7 A) (cap: Capped A 7)
    {S: Point → Finset (Finset Point)} (cov: ∀ y ∈ A, IsCover A y (S y))
    {l: Finset Point} (hl: IsLine A l) (sz: l.card = 7) (many: 10 ≤ (users A S l).card) :
    let R := A \ (l ∪ users A S l)
    (∃ W, l ∈ W ∧ W.card = 3 ∧ MaxUnion A W ∧ users A S l = A \ W.biUnion id ∧
      (users A S l).card = 15) ∨
    ((users A S l).card = 11 ∧ finrank ℝ (I R 3) = 1 ∧ finrank ℝ (I R 4) = 3 ∧
      finrank ℝ (I R 5) = 6) ∨
    ((users A S l).card = 10 ∧ (finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 2 ∧
      finrank ℝ (I R 5) = 5 ∨ ∃ N ≠ l, ∀ x ∈ users A S l, N ∈ S x)) := by
  intro R
  have non: (users A S l).Nonempty := card_pos.mp (by omega)
  obtain ⟨m,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl non
  have s6 := sum 6
  rcases BinaryGrowth.seven_profile _ bd up (top.trans sz) (by rw [s6,six]; exact many) poly with
    ⟨g,dg,dv⟩ | p | p
  · obtain ⟨W,c,lW,co⟩ := fac g dv
    by_cases ten: (users A S l).card = 10
    · right; right
      obtain ⟨N,hN,ne⟩ := exists_mem_ne (show 1 < W.card by omega) l
      exact ⟨ten,Or.inr ⟨N,ne,fun x hx => co x hx hN⟩⟩
    left
    obtain ⟨E,lE,mE,cE,eq,u⟩ := excess_union h cov (by omega) (by omega) lW (by omega) co
      (by omega) (by rw [sz]; simp [tri]; omega)
    have c3: E.card = 3 := by
      rcases cE with e | e
      · exfalso
        have k: E.card = 2 := by omega
        have a := mE.2
        have b := (card_biUnion_le (s := E) (t := id)).trans
          (sum_le_sum fun t ht => (mE.1 t ht).le cap)
        rw [sum_const,smul_eq_mul,k] at b
        rw [k] at a
        simp [tri] at a
        omega
      · omega
    exact ⟨E,lE,c3,mE,eq,by rw [u,c3]⟩
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inl p)
  · rw [s6,six,sum 3,sum 4,sum 5] at p
    exact Or.inr (Or.inr ⟨p.1,Or.inl p.2⟩)
end
end OMA.S_g_gasca_maeztu_7
end

section

section
namespace OMA.S_g_gasca_maeztu_7.XM
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u: Equation) (p: Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X: Finset Point) (u: Equation) := X.filter (through u)
def proper (u: Equation): Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S: Finset Point): Prop := ∃ u: Equation, proper u ∧ S = lineSet A u
def Capped (A: Finset Point) (k: ℕ): Prop :=
  ∀ u: Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S: Finset Point} (h: IsLine A S): S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S: Finset Point} (h: IsLine A S) {k: ℕ} (cap: Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v: Equation} {x y: Point} (ne: x ≠ y)
    (hx: through u x) (hy: through u y) (gx: through v x) (gy: through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v: Equation} {x y z: Point} (g: proper u) (ne: x ≠ y)
    (hx: through u x) (hy: through u y) (gx: through v x) (gy: through v y)
    (hz: through u z): through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T: Finset Point} (h: IsLine A S) (g: IsLine A T)
    (ne: S ≠ T): (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
noncomputable def traces (A: Finset Point) := A.powerset.filter (IsLine A)
noncomputable def linesOf (A: Finset Point) (m: ℕ) := (traces A).filter (fun l => l.card = m)
theorem trace_mem {A l: Finset Point}: l ∈ traces A ↔ IsLine A l := by
  simp only [traces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩
end OMA.S_g_gasca_maeztu_7.XM
end

section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d: ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p: Point): Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u: Equation): Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u: Equation) (p: Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u: Equation): (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d: ℕ): Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d: ℕ) (m: Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d: ℕ): ↥(exps d) ≃ (Σ i: Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e: j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d: ℕ): Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let: Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
def samples (A: Finset Point) (d: ℕ): DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n: ℕ} {A: Finset Point} (h: IsGC n A) (x: ↥A) :
    ∃ q: DSpace n, ∀ y: ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i: Fin n, form (L i)
  have degree: F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ: Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx: valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z: valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n: ℕ} {A: Finset Point} (h: IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x: ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem form_ne_zero {u: Equation} (hu: u.1 ≠ 0 ∨ u.2.1 ≠ 0): form u ≠ 0 := by
  intro z
  have hv (p: Point): through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
def I (R: Finset Point) (d: ℕ): Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R: Finset Point} {d: ℕ} {f: DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

theorem form_deg {u: Equation} (hu: proper u): (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p: Point): valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem deg_prime {f: Curve} (deg: f.totalDegree = 1): Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf: f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u: Equation} (hu: proper u): Prime (form u) := deg_prime (form_deg hu)
def Eqs (A: Finset Point) (u: Finset Point → Equation): Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A: Finset Point): ∃ u, Eqs A u := by
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u: Finset Point → Equation) (T: Finset (Finset Point)): Curve := ∏ t ∈ T, form (u t)
variable {A: Finset Point} {S: Point → Finset (Finset Point)} {u: Finset Point → Equation}
  {T: Finset (Finset Point)} {L M: Finset Point}
theorem Eqs.mem (hu: Eqs A u) {t: Finset Point} (ht: IsLine A t) {p: Point} (hp: p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu: Eqs A u) (lines: ∀ t ∈ T, IsLine A t) {p: Point} (hp: p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu: Eqs A u) (hl: IsLine A L) (hm: IsLine A M)
    (d: form (u L) ∣ form (u M)): L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu: Eqs A u) (lines: ∀ t ∈ T, IsLine A t) (hl: IsLine A L)
    (d: form (u L) ∣ lp u T): L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

private def fives_lin {Z: Finset Point} (F G: Curve)
    (f: F.totalDegree ≤ 5) (g: G.totalDegree ≤ 5)
    (fz: ∀ p ∈ Z, valAt p F = 0) (gz: ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 2) →ₗ[ℝ] ↥(I Z 7) where
  toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem fives_bound {A: Finset Point} (h: IsGC 7 A)
    {D E: Finset (Finset Point)} (d: D.card = 5) (e: E.card = 5)
    (dl: ∀ l ∈ D, IsLine A l) (el: ∀ l ∈ E, IsLine A l)
    (se: Disjoint D E): (D.biUnion id ∩ E.biUnion id).card ≤ 24 := by
  let Z := D.biUnion id ∩ E.biUnion id
  have za: Z ⊆ A := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    exact (dl l hl).sub xl
  obtain ⟨u,hu⟩ := eqs_exist A
  let F := lp u D
  let G := lp u E
  have nf: F ≠ 0 := prod_ne_zero_iff.mpr fun l hl => form_ne_zero (hu l (dl l hl)).1
  have df: F.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := D) (fun t _ => form_degree (u t))).trans (by simp [d])
  have dg: G.totalDegree ≤ 5 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (s := E) (fun t _ => form_degree (u t))).trans (by simp [e])
  have fz (p) (hp: p ∈ Z) := (hu.zero dl (za hp)).mpr (mem_inter.mp hp).1
  have gz (p) (hp: p ∈ Z) := (hu.zero el (za hp)).mpr (mem_inter.mp hp).2
  let M := fives_lin F G df dg fz gz
  have inj: Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z: F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z: ↥(I Z 7) => z.val.val) eq
    have dv (l) (hl: l ∈ D): form (u l) ∣ q.2.val := by
      have m: form (u l) ∣ F := dvd_prod_of_mem _ hl
      have n: form (u l) ∣ G*q.2.val := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
      exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
        (fun g => disjoint_left.mp se hl (hu.dvd el (dl l hl) g))
    have a: q.2.val = 0 := by
      by_contra nz
      obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      obtain ⟨w,hw⟩ := dv l hl
      have p := (hu l (dl l hl)).1
      have r := (hu m (dl m hm)).1
      have nw: w ≠ 0 := fun n => nz (by rw [hw,n,mul_zero])
      have mg := dv m hm
      rw [hw] at mg
      obtain ⟨t,ht⟩ := ((form_prime r).dvd_mul.mp mg).resolve_left
        (fun ml => ne (hu.same (dl m hm) (dl l hl) ml).symm)
      have nt: t ≠ 0 := fun n => nw (by rw [ht,n,mul_zero])
      have rem: (D \ {l,m}).Nonempty := by
        apply card_pos.mp
        have := card_sdiff_add_card_inter D {l,m}
        have b0 := card_le_card (inter_subset_right (s₁ := D) (s₂ := {l,m}))
        rw [card_pair ne] at b0
        omega
      obtain ⟨k,hk⟩ := rem
      obtain ⟨kd,notin⟩ := mem_sdiff.mp hk
      simp only [mem_insert,mem_singleton,not_or] at notin
      have qk := dv k kd
      rw [hw,ht] at qk
      have pk := (hu k (dl k kd)).1
      have kt := ((form_prime pk).dvd_mul.mp qk).resolve_left
        (fun kl => notin.1 (hu.same (dl k kd) (dl l hl) kl))
      obtain ⟨z,hz⟩ := ((form_prime pk).dvd_mul.mp kt).resolve_left
        (fun km => notin.2 (hu.same (dl k kd) (dl m hm) km))
      have nz': z ≠ 0 := fun n => nt (by rw [hz,n,mul_zero])
      have bd := (mem_restrictTotalDegree _ _ _).mp q.2.property
      rw [hw,totalDegree_mul_of_isDomain (form_ne_zero p) nw,form_deg p,ht,
        totalDegree_mul_of_isDomain (form_ne_zero r) nt,form_deg r,hz,
        totalDegree_mul_of_isDomain (form_ne_zero pk) nz',form_deg pk] at bd
      omega
    rw [a,mul_zero,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space] at big
  have sur: Function.Surjective (samples Z 7) := by
    intro g
    obtain ⟨q,hq⟩ := interpolation_onto h (fun p => if hp: p.val ∈ Z then g ⟨p.val,hp⟩ else 0)
    refine ⟨q,?_⟩
    ext p
    have m := congrFun hq ⟨p.val,za p.property⟩
    simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,dif_pos p.property] using m
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 7)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  change Z.card ≤ 24
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end

section
section
namespace XMGascaFaces
open Finset
def indicator (i r: ℕ): ℕ := if r = i then 1 else 0
def penalty (r: ℕ): ℕ :=
  4*indicator 3 r + 14*indicator 4 r + 26*indicator 5 r +
    40*indicator 6 r + 56*indicator 7 r
lemma penalty_bound (r: ℕ) (le: r ≤ 7): r*r + 3*r ≤ 14 + penalty r := by
  interval_cases r <;> decide
variable {β: Type*} (X: Finset β) (r: β → ℕ)
def number (i: ℕ) := (X.filter (fun x => r x = i)).card
lemma sum_indicator (i: ℕ) :
    (∑ x ∈ X, indicator i (r x)) = number X r i := by
  simp [indicator,number]
lemma sum_penalty :
    (∑ x ∈ X, penalty (r x)) = 4*number X r 3 + 14*number X r 4 + 26*number X r 5 +
       40*number X r 6 + 56*number X r 7 := by
  simp only [penalty,sum_add_distrib,← mul_sum,sum_indicator]
lemma second_moment {t: ℕ} (size: X.card = 36) (total: ∑ x ∈ X, r x = 6*t) :
    t*t ≤ ∑ x ∈ X, r x*r x := by
  have h: ∀ x ∈ X, 12*t*r x ≤ 36*(r x*r x) + t*t := by
    intro x _
    have hx: (12:ℤ)*t*r x ≤ 36*((r x: ℤ)*r x) + (t: ℤ)*t := by
      nlinarith only [sq_nonneg ((6:ℤ)*(r x)-t)]
    exact_mod_cast hx
  have le := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,total] at le
  nlinarith only [le]
end XMGascaFaces
end
section
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset
open scoped Classical
def valency (L: Finset (Finset Point)) (x: Point): ℕ :=
  (L.filter fun l => x ∈ l).card
end
end OMA.S_g_gasca_maeztu_7.XM
end
section
namespace XMGascaArr
open Finset
open scoped Classical Matrix
abbrev Vec := Fin 3 → ℝ
noncomputable def pencil (L: Finset Vec) (x: Vec): Finset Vec :=
  L.filter fun l => l ⬝ᵥ x = 0
noncomputable def vertices (L: Finset Vec): Finset (Finset Vec) :=
  L.powerset.filter fun S => 2 ≤ S.card ∧ ∃ x: Vec, x ≠ 0 ∧ S = pencil L x
structure Arrangement (L: Finset Vec): Prop where
  nonempty: L.Nonempty
  ne_zero: ∀ l ∈ L, l ≠ 0
  distinct: ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
  four: ∀ l ∈ L, 4 ≤ ((vertices L).filter fun S => l ∈ S).card
def FaceInequality: Prop :=
  ∀ L: Finset Vec, Arrangement L →
    (7: ℤ) ≤ ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card: ℤ))
end XMGascaArr
end
section
namespace XMGascaArr
namespace Face
open Finset
open scoped Classical Matrix
def Good (L: Finset Vec): Prop :=
  (∀ l ∈ L, l ≠ 0) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
lemma Good.mono {L M: Finset Vec} (h: Good M) (s: L ⊆ M): Good L :=
  ⟨fun l hl => h.1 l (s hl), fun l hl m hm => h.2 l (s hl) m (s hm)⟩
def K (l: Vec): Submodule ℝ Vec where
  carrier := {x | l ⬝ᵥ x = 0}
  add_mem' := by intro a b ha hb; simp_all [dotProduct_add]
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [dotProduct_smul]
lemma mem_K {l x: Vec}: x ∈ K l ↔ l ⬝ᵥ x = 0 := Iff.rfl
abbrev cr (l m: Vec): Vec := crossProduct l m
lemma cr_ne {l m: Vec} (h: LinearIndependent ℝ ![l, m]): cr l m ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 h
lemma left_cr (l m: Vec): l ⬝ᵥ cr l m = 0 := by
  simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]; ring
lemma right_cr (l m: Vec): m ⬝ᵥ cr l m = 0 := dot_cross_self l m
lemma sq_pos {w: Vec} (h: w ≠ 0): w ⬝ᵥ w ≠ 0 := fun e => h (dotProduct_self_eq_zero.1 e)
lemma para {l m x: Vec} (h: LinearIndependent ℝ ![l, m]) (hl: l ⬝ᵥ x = 0) (hm: m ⬝ᵥ x = 0) :
    ∃ c: ℝ, x = c • cr l m := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ x) / (cr l m ⬝ᵥ cr l m), ?_⟩
  have key: (cr l m ⬝ᵥ cr l m) • x = (cr l m ⬝ᵥ x) • cr l m := by
    simp only [dotProduct, Fin.sum_univ_three] at hl hm
    ext i
    fin_cases i <;> simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination ((l 2*m 0-l 0*m 2)*l 2-(l 0*m 1-l 1*m 0)*l 1)*hm
        -((l 2*m 0-l 0*m 2)*m 2-(l 0*m 1-l 1*m 0)*m 1)*hl
    · linear_combination ((l 0*m 1-l 1*m 0)*l 0-(l 1*m 2-l 2*m 1)*l 2)*hm
        -((l 0*m 1-l 1*m 0)*m 0-(l 1*m 2-l 2*m 1)*m 2)*hl
    · linear_combination ((l 1*m 2-l 2*m 1)*l 1-(l 2*m 0-l 0*m 2)*l 0)*hm
        -((l 1*m 2-l 2*m 1)*m 1-(l 2*m 0-l 0*m 2)*m 0)*hl
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ w, one_smul]
lemma solve {l m: Vec} (h: LinearIndependent ℝ ![l, m]) (a b: ℝ) :
    ∃ v: Vec, l ⬝ᵥ v = a ∧ m ⬝ᵥ v = b := by
  have w := sq_pos (cr_ne h)
  refine ⟨(cr l m ⬝ᵥ cr l m)⁻¹ • (a • cr m (cr l m) + b • cr (cr l m) l), ?_, ?_⟩ <;>
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ w]
    simp [cr, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
lemma same {l m x y: Vec} (h: LinearIndependent ℝ ![l, m]) (hx: x ≠ 0)
    (lx: l ⬝ᵥ x = 0) (mx: m ⬝ᵥ x = 0) (ly: l ⬝ᵥ y = 0) (my: m ⬝ᵥ y = 0) :
    ∃ c: ℝ, y = c • x := by
  obtain ⟨a, rfl⟩ := para h lx mx
  obtain ⟨b, rfl⟩ := para h ly my
  have ha: a ≠ 0 := by rintro rfl; simp at hx
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩
lemma nudge (L: Finset Vec) (p v: Vec) :
    ∃ e: ℝ, 0 < e ∧ ∀ l ∈ L, ∀ s: ℝ, 0 < s * (l ⬝ᵥ p) → 0 < s * (l ⬝ᵥ (p + e • v)) := by
  have h: ∀ l ∈ L, ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0),
      l ⬝ᵥ p ≠ 0 → 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by
    intro l _
    by_cases z: l ⬝ᵥ p = 0
    · simp [z]
    have c: Continuous fun e: ℝ => (l ⬝ᵥ p) * (l ⬝ᵥ p + e * (l ⬝ᵥ v)) := by fun_prop
    have t := (c.tendsto 0).eventually (lt_mem_nhds (a := (0:ℝ)) (by
      simpa using mul_self_pos.2 z))
    exact (t.filter_mono nhdsWithin_le_nhds).mono fun _ q _ => q
  obtain ⟨e, he, pos⟩ := (((Filter.eventually_all_finset L).2 h).and self_mem_nhdsWithin).exists
  refine ⟨e, pos, fun l hl s hs => ?_⟩
  have z: l ⬝ᵥ p ≠ 0 := by rintro z; simp [z] at hs
  have q := mul_pos hs (he l hl z)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have sq: 0 < (l ⬝ᵥ p) * (l ⬝ᵥ p) := mul_self_pos.2 z
  by_contra n
  nlinarith
noncomputable def sg (C: Finset Vec) (l: Vec): ℝ := if l ∈ C then 1 else -1
lemma sg_congr {C D: Finset Vec} {l: Vec} (h: l ∈ C ↔ l ∈ D): sg C l = sg D l := by
  simp [sg, h]
lemma sg_mem {C: Finset Vec} {l: Vec} (h: l ∈ C): sg C l = 1 := if_pos h
lemma sg_not {C: Finset Vec} {l: Vec} (h: l ∉ C): sg C l = -1 := if_neg h
lemma sg_or (C: Finset Vec) (l: Vec): sg C l = 1 ∨ sg C l = -1 := by
  unfold sg; split <;> simp
noncomputable def topes (L: Finset Vec) (U: Submodule ℝ Vec): Finset (Finset Vec) :=
  L.powerset.filter fun C => ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
lemma mem_topes {L: Finset Vec} {U: Submodule ℝ Vec} {C: Finset Vec} :
    C ∈ topes L U ↔ C ⊆ L ∧ ∃ x ∈ U, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [topes]
theorem topes_insert {L: Finset Vec} {U: Submodule ℝ Vec} {m: Vec} (hm: m ∉ L)
    (hU: ∃ v ∈ U, m ⬝ᵥ v ≠ 0) :
    (topes (insert m L) U).card = (topes L U).card + (topes L (U ⊓ K m)).card := by
  let A: ℝ → Finset (Finset Vec) := fun s => L.powerset.filter fun C =>
    ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x)
  have memA (s C): C ∈ A s ↔ C ⊆ L ∧ ∃ x ∈ U, 0 < s * (m ⬝ᵥ x) ∧
      ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by simp [A]
  have ne {l} (hl: l ∈ L): l ≠ m := fun e => hm (e ▸ hl)
  have h1: topes (insert m L) U = (A 1).image (insert m) ∪ A (-1) := by
    ext C
    simp only [mem_topes, mem_union, mem_image, memA, forall_mem_insert]
    constructor
    · rintro ⟨sub, x, hx, h0, h⟩
      by_cases c: m ∈ C
      · refine Or.inl ⟨C.erase m, ⟨by rwa [← subset_insert_iff], x, hx, ?_, fun l hl => ?_⟩,
          insert_erase c⟩
        · rwa [sg_mem c] at h0
        · rw [sg_congr (D := C) (by simp [ne hl])]; exact h l hl
      · exact Or.inr ⟨(subset_insert_iff_of_notMem c).1 sub, x, hx, by rwa [sg_not c] at h0, h⟩
    · rintro (⟨D, ⟨sub, x, hx, h0, h⟩, rfl⟩ | ⟨sub, x, hx, h0, h⟩)
      · refine ⟨insert_subset_insert _ sub, x, hx, by rwa [sg_mem (mem_insert_self _ _)],
          fun l hl => ?_⟩
        rw [sg_congr (D := D) (by simp [ne hl])]; exact h l hl
      · exact ⟨sub.trans (subset_insert _ _), x, hx, by rwa [sg_not fun c => hm (sub c)], h⟩
  have dis: Disjoint ((A 1).image (insert m)) (A (-1)) := by
    rw [disjoint_left]
    rintro _ h c
    obtain ⟨D, _, rfl⟩ := mem_image.1 h
    exact hm (((memA _ _).1 c).1 (mem_insert_self _ _))
  have inj: Set.InjOn (insert m) (A 1: Set (Finset Vec)) := by
    intro C hC D hD e
    have c: m ∉ C := fun h => hm (((memA _ _).1 hC).1 h)
    have d: m ∉ D := fun h => hm (((memA _ _).1 hD).1 h)
    rw [← erase_insert c, ← erase_insert d]
    exact congrArg (fun S => S.erase m) e
  have h2: A 1 ∪ A (-1) = topes L U := by
    ext C
    simp only [mem_topes, mem_union, memA]
    constructor
    · rintro (⟨s, x, hx, _, h⟩ | ⟨s, x, hx, _, h⟩) <;> exact ⟨s, x, hx, h⟩
    · rintro ⟨s, x, hx, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      obtain ⟨e, pos, he⟩ := nudge (insert m L) x v
      have z: m ⬝ᵥ (x + e • v) ≠ 0 ∨ m ⬝ᵥ x ≠ 0 := by
        by_contra n
        push Not at n
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, n.2, zero_add] at n
        exact mul_ne_zero pos.ne' mv n.1
      obtain ⟨y, hy, my, k⟩: ∃ y ∈ U, m ⬝ᵥ y ≠ 0 ∧ ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        rcases z with z | z
        · exact ⟨_, U.add_mem hx (U.smul_mem e hv), z,
            fun l hl => he l (mem_insert_of_mem hl) _ (h l hl)⟩
        · exact ⟨x, hx, z, h⟩
      rcases lt_or_gt_of_ne my with q | q
      · exact Or.inr ⟨s, y, hy, by linarith, k⟩
      · exact Or.inl ⟨s, y, hy, by linarith, k⟩
  have h3: A 1 ∩ A (-1) = topes L (U ⊓ K m) := by
    ext C
    simp only [mem_topes, mem_inter, memA, Submodule.mem_inf, mem_K]
    constructor
    · rintro ⟨⟨s, x, hx, mx, h⟩, _, y, hy, my, k⟩
      refine ⟨s, (-(m ⬝ᵥ y)) • x + (m ⬝ᵥ x) • y,
        ⟨U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy), ?_⟩, fun l hl => ?_⟩
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have := h l hl; have := k l hl
        have a := mul_pos (by linarith: 0 < -(m ⬝ᵥ y)) (h l hl)
        have b := mul_pos (by linarith: 0 < m ⬝ᵥ x) (k l hl)
        linarith
    · rintro ⟨s, x, ⟨hx, mx⟩, h⟩
      obtain ⟨v, hv, mv⟩ := hU
      have go (t: ℝ) (ht: t ≠ 0): ∃ y ∈ U, 0 < t * (m ⬝ᵥ y) ∧
          ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y) := by
        obtain ⟨e, pos, he⟩ := nudge L x ((t * (m ⬝ᵥ v)) • v)
        refine ⟨_, U.add_mem hx (U.smul_mem e (U.smul_mem _ hv)), ?_, fun l hl => he l hl _ (h l hl)⟩
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, mx, zero_add]
        have: 0 < e * ((t * (m ⬝ᵥ v)) * (t * (m ⬝ᵥ v))) :=
          mul_pos pos (mul_self_pos.2 (mul_ne_zero ht mv))
        linarith
      exact ⟨⟨s, go 1 (by norm_num)⟩, s, go (-1) (by norm_num)⟩
  rw [h1, card_union_of_disjoint dis, card_image_of_injOn inj, ← h2, ← h3,
    card_union_add_card_inter]
lemma mem_pencil {L: Finset Vec} {x k: Vec}: k ∈ pencil L x ↔ k ∈ L ∧ k ⬝ᵥ x = 0 := by
  simp [pencil]
noncomputable def pts (L: Finset Vec) (U: Submodule ℝ Vec) (c: ℕ): Finset (Finset Vec) :=
  L.powerset.filter fun S => c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x
lemma mem_pts {L: Finset Vec} {U: Submodule ℝ Vec} {c: ℕ} {S: Finset Vec} :
    S ∈ pts L U c ↔ c ≤ S.card ∧ ∃ x ∈ U, x ≠ 0 ∧ S = pencil L x := by
  simp only [pts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, x, _, _, rfl⟩
  exact filter_subset _ _
lemma vertices_eq (L: Finset Vec): vertices L = pts L ⊤ 2 := by
  ext S; simp [vertices, pts]
lemma mem_vertices {L S: Finset Vec} :
    S ∈ vertices L ↔ 2 ≤ S.card ∧ ∃ x: Vec, x ≠ 0 ∧ S = pencil L x := by
  simp [vertices_eq, mem_pts]
lemma pencil_erase {L: Finset Vec} {m: Vec} (hm: m ∉ L) (x: Vec) :
    (pencil (insert m L) x).erase m = pencil L x := by
  ext k
  simp only [mem_erase, mem_pencil, mem_insert]
  constructor
  · rintro ⟨n, h | h, z⟩
    · exact absurd h n
    · exact ⟨h, z⟩
  · rintro ⟨h, z⟩
    exact ⟨fun e => hm (e ▸ h), Or.inr h, z⟩
lemma pencil_eq {l k x y: Vec} (h: LinearIndependent ℝ ![l, k]) (hx: x ≠ 0) (hy: y ≠ 0)
    (lx: l ⬝ᵥ x = 0) (kx: k ⬝ᵥ x = 0) (ly: l ⬝ᵥ y = 0) (ky: k ⬝ᵥ y = 0) (M: Finset Vec) :
    pencil M x = pencil M y := by
  obtain ⟨c, rfl⟩ := same h hx lx kx ly ky
  have hc: c ≠ 0 := by rintro rfl; simp at hy
  ext j; simp [mem_pencil, hc]
theorem pts_insert {L: Finset Vec} {U: Submodule ℝ Vec} {c: ℕ} {m: Vec} (hm: m ∉ L)
    (rigid: ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → y ≠ 0 → pencil L x = pencil L y →
      c ≤ (pencil L x).card → pencil (insert m L) x = pencil (insert m L) y)
    (f: Finset Vec → ℕ) :
    ∑ S ∈ (pts (insert m L) U c).filter (fun S => c ≤ (S.erase m).card), f (S.erase m) =
      ∑ S ∈ pts L U c, f S := by
  refine sum_nbij (fun S => S.erase m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S h
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    exact mem_pts.2 ⟨n, x, hx, z, pencil_erase hm x⟩
  · intro S h T k e
    obtain ⟨h, n⟩ := mem_filter.1 h
    obtain ⟨k, _⟩ := mem_filter.1 k
    obtain ⟨_, x, hx, z, rfl⟩ := mem_pts.1 h
    obtain ⟨_, y, hy, w, rfl⟩ := mem_pts.1 k
    simp only [pencil_erase hm] at e n
    exact rigid x hx y hy z w e n
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    refine ⟨pencil (insert m L) x, ?_, pencil_erase hm x⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_pts, pencil_erase hm]
    exact ⟨⟨n.trans ((pencil_erase hm x) ▸ card_erase_le), x, hx, z, rfl⟩, n⟩
lemma topes_empty (U: Submodule ℝ Vec): (topes ∅ U).card = 1 := by
  have: topes ∅ U = {∅} := by
    ext C; simp only [mem_topes, subset_empty, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, 0, U.zero_mem, by simp⟩⟩
  rw [this, card_singleton]
lemma topes_single {U: Submodule ℝ Vec} {k: Vec} (h: ∃ v ∈ U, k ⬝ᵥ v ≠ 0) :
    (topes {k} U).card = 2 := by
  have := topes_insert (notMem_empty k) h
  rwa [topes_empty, topes_empty] at this
lemma topes_point {L: Finset Vec} (ne: L.Nonempty) {l m: Vec}
    (h: LinearIndependent ℝ ![l, m]) (off: ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0) :
    (topes L (K l ⊓ K m)).card = 2 := by
  have e: topes L (K l ⊓ K m) =
      {L.filter fun k => 0 < k ⬝ᵥ cr l m, L.filter fun k => k ⬝ᵥ cr l m < 0} := by
    ext C
    simp only [mem_topes, Submodule.mem_inf, mem_K, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, x, ⟨hl, hm⟩, hx⟩
      obtain ⟨c, rfl⟩ := para h hl hm
      simp only [dotProduct_smul, smul_eq_mul] at hx
      have c0: c ≠ 0 := by
        obtain ⟨k, hk⟩ := ne
        rintro rfl; simpa using hx k hk
      rcases lt_or_gt_of_ne c0 with q | q
      · right
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
      · left
        ext k
        rw [mem_filter]
        constructor
        · intro hk
          have := hx k (s hk)
          rw [sg_mem hk] at this
          exact ⟨s hk, by by_contra n; nlinarith⟩
        · rintro ⟨hk, n⟩
          by_contra hc
          have := hx k hk
          rw [sg_not hc] at this
          nlinarith
    · rintro (rfl | rfl)
      · refine ⟨filter_subset _ _, cr l m, ⟨left_cr l m, right_cr l m⟩, fun k hk => ?_⟩
        by_cases p: 0 < k ⬝ᵥ cr l m
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk); linarith
      · refine ⟨filter_subset _ _, -cr l m, ⟨by simp, by simp⟩, fun k hk => ?_⟩
        rw [dotProduct_neg]
        by_cases p: k ⬝ᵥ cr l m < 0
        · rw [sg_mem (mem_filter.2 ⟨hk, p⟩)]; linarith
        · rw [sg_not (fun q => p (mem_filter.1 q).2)]
          have := lt_of_le_of_ne (not_lt.1 p) (off k hk).symm; linarith
  rw [e, card_pair]
  obtain ⟨k, hk⟩ := ne
  intro q
  have := congrArg (k ∈ ·) q
  simp only [mem_filter, hk, true_and, eq_iff_iff] at this
  rcases lt_or_gt_of_ne (off k hk) with r | r
  · linarith [this.2 r]
  · linarith [this.1 r]
theorem line_topes {l: Vec} {L: Finset Vec} (ne: L.Nonempty) (hl: l ∉ L)
    (good: Good (insert l L)): (topes L (K l)).card = 2 * (pts L (K l) 1).card := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have ind: LinearIndependent ℝ ![l, k] := good.2 l (by simp) k (by simp) (by simpa using hl)
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_single ⟨v, a, by rw [b]; norm_num⟩]
    have: pts {k} (K l) 1 = {{k}} := by
      ext S
      rw [mem_pts, mem_singleton]
      constructor
      · rintro ⟨n, x, _, _, rfl⟩
        exact (subset_singleton_iff.1 (filter_subset _ _)).resolve_left
          (card_pos.1 n).ne_empty
      · rintro rfl
        refine ⟨by simp, cr l k, left_cr l k, cr_ne ind, ?_⟩
        ext j; simp only [mem_pencil, mem_singleton]
        exact ⟨fun h => ⟨h, h ▸ right_cr l j⟩, fun h => h.1⟩
    rw [this]; rfl
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have lm: l ≠ m := fun e => hl (by simp [e])
    have hl': l ∉ L := fun e => hl (mem_insert_of_mem e)
    have ind: LinearIndependent ℝ ![l, m] := good.2 l (by simp) m (by simp) lm
    have good': Good (insert l L) := good.mono (insert_subset_insert _ (subset_insert _ _))
    obtain ⟨v, a, b⟩ := solve ind 0 1
    rw [topes_insert hm ⟨v, a, by rw [b]; norm_num⟩, ih hl' good']
    have E := pts_insert (U := K l) (c := 1) hm (by
      intro x hx y hy x0 y0 e n
      obtain ⟨k, hk⟩ := card_pos.1 n
      have hk' := e ▸ hk
      rw [mem_pencil] at hk hk'
      exact pencil_eq (good'.2 l (by simp) k (by simp [hk.1]) (fun e => hl' (e ▸ hk.1)))
        x0 y0 hx hk.2 hy hk'.2 _) (fun _ => 1)
    rw [← card_eq_sum_ones, ← card_eq_sum_ones] at E
    rw [← E, ← card_filter_add_card_filter_not (s := pts (insert m L) (K l) 1)
      (fun S => 1 ≤ (S.erase m).card), mul_add]
    congr 1
    by_cases off: ∀ k ∈ L, k ⬝ᵥ cr l m ≠ 0
    · rw [topes_point ne ind off]
      have: (pts (insert m L) (K l) 1).filter (fun S => ¬ 1 ≤ (S.erase m).card) = {{m}} := by
        ext S
        rw [mem_filter, mem_singleton, mem_pts]
        constructor
        · rintro ⟨⟨n, _⟩, q⟩
          have: S.erase m = ∅ := by rw [← card_eq_zero]; omega
          exact ((erase_eq_empty_iff _ _).1 this).resolve_left (card_pos.1 n).ne_empty
        · rintro rfl
          refine ⟨⟨by simp, cr l m, left_cr l m, cr_ne ind, ?_⟩, by simp⟩
          ext j
          simp only [mem_pencil, mem_singleton, mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, right_cr l j⟩
          · rintro ⟨h | h, z⟩
            · exact h
            · exact absurd z (off j h)
      rw [this]; rfl
    · push Not at off
      obtain ⟨k, hk, z⟩ := off
      rw [card_eq_zero.2, card_eq_zero.2]
      · rw [filter_eq_empty_iff]
        intro S hS q
        obtain ⟨n, x, hx, x0, rfl⟩ := mem_pts.1 hS
        rw [pencil_erase hm] at q
        have none: pencil L x = ∅ := by rw [← card_eq_zero]; omega
        obtain ⟨j, hj⟩ := card_pos.1 n
        rw [mem_pencil, mem_insert] at hj
        rcases hj with ⟨rfl | hj, jx⟩
        · obtain ⟨c, rfl⟩ := para ind hx jx
          have: k ∈ pencil L (c • cr l j) := mem_pencil.2 ⟨hk, by rw [dotProduct_smul, z, smul_zero]⟩
          rw [none] at this; exact notMem_empty _ this
        · have := mem_pencil.2 ⟨hj, jx⟩
          rw [none] at this; exact notMem_empty _ this
      · rw [eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_, x, ⟨hx, mx⟩, h⟩ := mem_topes.1 hC
        obtain ⟨c, rfl⟩ := para ind hx mx
        have := h k hk
        rw [dotProduct_smul, z] at this
        simp at this
lemma line_pts {l: Vec} {L: Finset Vec} (hl: l ∉ L) :
    ((vertices (insert l L)).filter (l ∈ ·)).card = (pts L (K l) 1).card := by
  refine card_nbij (fun S => S.erase l) ?_ ?_ ?_
  · intro S h
    obtain ⟨h, m⟩ := mem_filter.1 h
    obtain ⟨n, x, z, rfl⟩ := mem_vertices.1 h
    refine mem_pts.2 ⟨?_, x, (mem_pencil.1 m).2, z, pencil_erase hl x⟩
    rw [card_erase_of_mem m]; omega
  · intro S h T k e
    rw [← insert_erase (mem_filter.1 h).2, ← insert_erase (mem_filter.1 k).2]
    exact congrArg (insert l) e
  · intro S h
    obtain ⟨n, x, hx, z, rfl⟩ := mem_pts.1 h
    have m: l ∈ pencil (insert l L) x := mem_pencil.2 ⟨mem_insert_self _ _, hx⟩
    refine ⟨pencil (insert l L) x, mem_filter.2 ⟨mem_vertices.2 ⟨?_, x, z, rfl⟩, m⟩,
      pencil_erase hl x⟩
    rw [← pencil_erase hl, card_erase_of_mem m] at n; omega
theorem euler {L: Finset Vec} (ne: L.Nonempty) (good: Good L) :
    (topes L ⊤).card = 2 + 2 * ∑ S ∈ vertices L, (S.card - 1) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton k =>
    have k0 := good.1 k (by simp)
    rw [topes_single ⟨k, Submodule.mem_top, sq_pos k0⟩, sum_eq_zero]
    · rfl
    intro S hS
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 hS
    have := card_le_card (filter_subset (fun l: Vec => l ⬝ᵥ x = 0) {k})
    rw [card_singleton] at this
    change 2 ≤ (filter (fun l: Vec => l ⬝ᵥ x = 0) {k}).card at n
    omega
  | cons m L hm ne ih =>
    rw [cons_eq_insert] at *
    have good' := good.mono (subset_insert m L)
    rw [topes_insert hm ⟨m, Submodule.mem_top, sq_pos (good.1 m (by simp))⟩, ih good', top_inf_eq,
      line_topes ne hm good, ← line_pts hm]
    have E := pts_insert (U := ⊤) (c := 2) hm (by
      intro x _ y _ x0 y0 e n
      obtain ⟨j, hj, k, hk, jk⟩ := one_lt_card.1 n
      have hj' := e ▸ hj
      have hk' := e ▸ hk
      rw [mem_pencil] at hj hk hj' hk'
      exact pencil_eq (good'.2 j hj.1 k hk.1 jk) x0 y0 hj.2 hk.2 hj'.2 hk'.2 _)
      (fun S => S.card - 1)
    rw [← vertices_eq, ← vertices_eq, sum_filter] at E
    rw [← E, card_filter, add_assoc, ← mul_add, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun S hS => ?_
    have n := (mem_vertices.1 hS).1
    by_cases h: m ∈ S
    · rw [card_erase_of_mem h, if_pos h]; split <;> omega
    · rw [erase_eq_of_notMem h, if_neg h, if_pos n]; rfl
noncomputable def fl (C: Finset Vec) (l: Vec): Finset Vec := symmDiff C {l}
lemma mem_fl {C: Finset Vec} {l k: Vec}: k ∈ fl C l ↔ (k ∈ C ∧ k ≠ l) ∨ (k = l ∧ k ∉ C) := by
  simp [fl, mem_symmDiff]
lemma fl_fl (C: Finset Vec) (l: Vec): fl (fl C l) l = C := by
  simp [fl]
lemma sg_fl (C: Finset Vec) (l: Vec): sg (fl C l) l = -sg C l := by
  by_cases h: l ∈ C <;> simp [sg, mem_fl, h]
lemma sg_fl_ne (C: Finset Vec) {l k: Vec} (h: k ≠ l): sg (fl C l) k = sg C k :=
  sg_congr (by simp [mem_fl, h])
lemma sg_sq (C: Finset Vec) (l: Vec): sg C l * sg C l = 1 := by
  rcases sg_or C l with h | h <;> simp [h]
lemma fl_sub {L C: Finset Vec} {l: Vec} (h: C ⊆ L) (hl: l ∈ L): fl C l ⊆ L := by
  intro k hk
  rcases mem_fl.1 hk with h' | h'
  · exact h h'.1
  · exact h'.1 ▸ hl
noncomputable abbrev T (L: Finset Vec): Finset (Finset Vec) := topes L ⊤
lemma mem_T {L C: Finset Vec}: C ∈ T L ↔ C ⊆ L ∧ ∃ x: Vec, ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ x) := by
  simp [T, mem_topes]
noncomputable def walls (L C: Finset Vec): Finset Vec := L.filter fun l => fl C l ∈ T L
lemma mem_walls {L C: Finset Vec} {l: Vec}: l ∈ walls L C ↔ l ∈ L ∧ fl C l ∈ T L := by
  simp [walls]
theorem walls_suffice {L C: Finset Vec} (good: Good L) (hC: C ∈ T L) {z: Vec}
    (hz: ∀ l ∈ walls L C, 0 < sg C l * (l ⬝ᵥ z)): ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ z) := by
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  let P: Finset (Finset Vec) := L.powerset.filter fun W =>
    ∀ y: Vec, (∀ l ∈ W, 0 < sg C l * (l ⬝ᵥ y)) → ∀ l ∈ L, 0 < sg C l * (l ⬝ᵥ y)
  obtain ⟨W, hW, min⟩ := P.exists_min_image card ⟨L, by simp [P]⟩
  obtain ⟨WL, suff⟩ := mem_filter.1 hW
  rw [mem_powerset] at WL
  refine suff z fun n hn => hz n (mem_walls.2 ⟨WL hn, ?_⟩)
  have bad: W.erase n ∉ P := fun h => by
    have := min _ h
    rw [card_erase_of_mem hn] at this
    have := card_pos.2 ⟨n, hn⟩
    omega
  simp only [P, mem_filter, mem_powerset, (erase_subset n W).trans WL, true_and, not_forall] at bad
  obtain ⟨y, hy, k, hk, nk⟩ := bad
  have ny: sg C n * (n ⬝ᵥ y) ≤ 0 := by
    by_contra q
    refine nk (suff y (fun l hl => ?_) k hk)
    by_cases e: l = n
    · subst e; exact not_le.1 q
    · exact hy l (mem_erase.2 ⟨e, hl⟩)
  have nx := hx n (WL hn)
  have ns := sg_sq C n
  set p: Vec := (-(sg C n * (n ⬝ᵥ y))) • x + (sg C n * (n ⬝ᵥ x)) • y with hp
  have np: n ⬝ᵥ p = 0 := by
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have wp: ∀ l ∈ W, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    simp only [hp, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have a := mul_nonneg (neg_nonneg.2 ny) (hx l (WL hl)).le
    have b := mul_pos nx (hy l (mem_erase.2 ⟨e, hl⟩))
    linarith
  have lp: ∀ l ∈ L, l ≠ n → 0 < sg C l * (l ⬝ᵥ p) := by
    intro l hl e
    by_contra q
    obtain ⟨v, v1, v2⟩ := solve (good.2 n (WL hn) l hl e.symm) (sg C n) (-sg C l)
    obtain ⟨t, pos, ht⟩ := nudge W p v
    have := suff (p + t • v) (fun j hj => ?_) l hl
    · rw [dotProduct_add, dotProduct_smul, v2, smul_eq_mul] at this
      have := sg_sq C l
      nlinarith
    · by_cases e: j = n
      · subst e
        rw [dotProduct_add, dotProduct_smul, v1, np, smul_eq_mul]
        nlinarith
      · exact ht j hj _ (wp j hj e)
  obtain ⟨t, pos, ht⟩ := nudge L p (-x)
  refine mem_T.2 ⟨fl_sub sub (WL hn), p + t • (-x), fun l hl => ?_⟩
  by_cases e: l = n
  · subst e
    rw [sg_fl, dotProduct_add, dotProduct_smul, dotProduct_neg, np, smul_eq_mul]
    nlinarith [mul_pos pos nx]
  · rw [sg_fl_ne C e]; exact ht l hl _ (lp l hl e)
lemma common_zero {B: Finset Vec} (h: B.card ≤ 2): ∃ u: Vec, u ≠ 0 ∧ ∀ b ∈ B, b ⬝ᵥ u = 0 := by
  let f: Vec →ₗ[ℝ] (B → ℝ) := (Matrix.of fun b: B => (b: Vec)).mulVecLin
  have: LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨u, u0, fun b hb => congrFun (LinearMap.mem_ker.1 hu) ⟨b, hb⟩⟩
lemma _root_.XMGascaArr.Arrangement.good {L: Finset Vec} (h: Arrangement L): Good L := ⟨h.ne_zero, h.distinct⟩
theorem blocked {L C A B: Finset Vec} (arr: Arrangement L) (hC: C ∈ T L)
    (cA: A.card ≤ 2) (cB: B.card ≤ 2) (hW: ∀ l ∈ walls L C, l ∈ A ∨ l ∈ B)
    (hA: ∀ a ∈ A, a ∈ walls L C ∧ ∀ l ∈ walls L (fl C a), l = a ∨ l ∈ B): False := by
  have good := arr.good
  obtain ⟨sub, x, hx⟩ := mem_T.1 hC
  obtain ⟨u, u0, hu⟩ := common_zero cB
  have conc: ∀ k ∈ L, k ∉ A → k ⬝ᵥ u = 0 := by
    intro k hk kA
    by_contra ku
    obtain ⟨t, pos, ht⟩ := nudge L ((-(sg C k * (k ⬝ᵥ u))) • u) x
    set z := (-(sg C k * (k ⬝ᵥ u))) • u + t • x with hz
    have kz: 0 < -sg C k * (k ⬝ᵥ z) := by
      refine ht k hk _ ?_
      rw [dotProduct_smul, smul_eq_mul]
      nlinarith [sg_sq C k, mul_self_pos.2 ku]
    have van: ∀ l ∈ L, l ⬝ᵥ u = 0 → 0 < sg C l * (l ⬝ᵥ z) := by
      intro l hl e
      rw [hz, dotProduct_add, dotProduct_smul, dotProduct_smul, e, smul_zero, zero_add, smul_eq_mul]
      nlinarith [mul_pos pos (hx l hl)]
    have nz: ∀ l ∈ L, l ⬝ᵥ z ≠ 0 := by
      intro l hl e
      by_cases q: l ⬝ᵥ u = 0
      · have := van l hl q; simp [e] at this
      · have := ht l hl (l ⬝ᵥ ((-(sg C k * (k ⬝ᵥ u))) • u)) (mul_self_pos.2 (by
          rw [dotProduct_smul, smul_eq_mul]
          have: sg C k ≠ 0 := fun h => by have := sg_sq C k; simp [h] at this
          exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero this ku)) q))
        rw [e] at this; simp at this
    by_cases all: ∀ a ∈ A, 0 < sg C a * (a ⬝ᵥ z)
    · have := walls_suffice good hC (z := z) (fun l hl => (hW l hl).elim (all l)
        fun b => van l (mem_walls.1 hl).1 (hu l b)) k hk
      linarith
    · push Not at all
      obtain ⟨a, ha, na⟩ := all
      obtain ⟨wa, h⟩ := hA a ha
      obtain ⟨aL, aT⟩ := mem_walls.1 wa
      have na': 0 < sg (fl C a) a * (a ⬝ᵥ z) := by
        rw [sg_fl]
        have: sg C a * (a ⬝ᵥ z) ≠ 0 := mul_ne_zero
          (fun h => by have := sg_sq C a; simp [h] at this) (nz a aL)
        have := lt_of_le_of_ne na this
        linarith
      have := walls_suffice good aT (z := z) (fun l hl => ?_) k hk
      · rw [sg_fl_ne C (fun e: k = a => kA (e.symm ▸ ha))] at this; linarith
      · by_cases e: l = a
        · rw [e]; exact na'
        · rw [sg_fl_ne C e]
          exact van l (mem_walls.1 hl).1 (hu l ((h l hl).resolve_left e))
  obtain ⟨m, hm, mA⟩: ∃ m ∈ L, m ∈ A → L ⊆ A := by
    by_cases h: L ⊆ A
    · obtain ⟨m, hm⟩ := arr.nonempty; exact ⟨m, hm, fun _ => h⟩
    · obtain ⟨m, hm, n⟩ := not_subset.1 h; exact ⟨m, hm, fun q => absurd q n⟩
  have cover: (vertices L).filter (m ∈ ·) ⊆
      insert (pencil L u) (A.image fun k => pencil L (cr m k)) := by
    intro S hS
    obtain ⟨hS, mS⟩ := mem_filter.1 hS
    obtain ⟨n, y, y0, rfl⟩ := mem_vertices.1 hS
    obtain ⟨k, kS, km⟩ := exists_mem_ne (Nat.lt_of_succ_le n) m
    rw [mem_pencil] at mS kS
    have ind := good.2 m hm k kS.1 km.symm
    by_cases kA: k ∈ A
    · exact mem_insert_of_mem (mem_image.2 ⟨k, kA,
        pencil_eq ind (cr_ne ind) y0 (left_cr _ _) (right_cr _ _) mS.2 kS.2 _⟩)
    · rw [mem_insert]; left
      exact pencil_eq ind y0 u0 mS.2 kS.2 (conc m hm fun h => kA (mA h kS.1)) (conc k kS.1 kA) _
  have := arr.four m hm
  have := card_le_card cover
  have := card_insert_le (pencil L u) (A.image fun k => pencil L (cr m k))
  have := card_image_le (s := A) (f := fun k => pencil L (cr m k))
  omega
noncomputable def dbl (L C: Finset Vec): Finset (Finset Vec) :=
  (vertices L).filter fun S => S.card = 2 ∧
    ∃ x: Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)
lemma mem_dbl {L C S: Finset Vec}: S ∈ dbl L C ↔ S.card = 2 ∧
    ∃ x: Vec, x ≠ 0 ∧ S = pencil L x ∧ ∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x) := by
  simp only [dbl, mem_filter, mem_vertices, and_iff_right_iff_imp]
  rintro ⟨h, x, x0, e, _⟩
  exact ⟨h.ge, x, x0, e⟩
lemma dbl_tope {L C S: Finset Vec} (good: Good L) (sub: C ⊆ L) (h: S ∈ dbl L C): C ∈ T L := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  obtain ⟨l, m, lm, e⟩ := card_eq_two.1 c
  have hl: l ∈ pencil L x := by simp [e]
  have hm: m ∈ pencil L x := by simp [e]
  rw [mem_pencil] at hl hm
  obtain ⟨v, v1, v2⟩ := solve (good.2 l hl.1 m hm.1 lm) (sg C l) (sg C m)
  obtain ⟨t, pos, ht⟩ := nudge L x v
  refine mem_T.2 ⟨sub, x + t • v, fun k hk => ?_⟩
  by_cases z: k ⬝ᵥ x = 0
  · have: k ∈ ({l, m}: Finset Vec) := e ▸ mem_pencil.2 ⟨hk, z⟩
    rw [mem_insert, mem_singleton] at this
    rw [dotProduct_add, dotProduct_smul, z, smul_eq_mul]
    have := sg_sq C k
    rcases this with _
    rcases ‹k = l ∨ k = m› with rfl | rfl
    · rw [v1]; nlinarith
    · rw [v2]; nlinarith
  · refine ht k hk _ (lt_of_le_of_ne (w k hk) (Ne.symm (mul_ne_zero ?_ z)))
    intro h; have := sg_sq C k; simp [h] at this
lemma dbl_fl {L C S: Finset Vec} {l: Vec} (h: S ∈ dbl L C) (hl: l ∈ S): S ∈ dbl L (fl C l) := by
  obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
  refine mem_dbl.2 ⟨c, x, x0, rfl, fun k hk => ?_⟩
  by_cases e: k = l
  · subst e; rw [(mem_pencil.1 hl).2]; simp
  · rw [sg_fl_ne C e]; exact w k hk
lemma dbl_sub {L C S: Finset Vec} (h: S ∈ dbl L C): S ⊆ L := by
  obtain ⟨_, x, _, rfl, _⟩ := mem_dbl.1 h
  exact filter_subset _ _
lemma dbl_walls {L C S: Finset Vec} (good: Good L) (hC: C ∈ T L) (h: S ∈ dbl L C) :
    S ⊆ walls L C := fun _ hl => mem_walls.2 ⟨dbl_sub h hl,
  dbl_tope good (fl_sub (mem_T.1 hC).1 (dbl_sub h hl)) (dbl_fl h hl)⟩
noncomputable def deg (L C: Finset Vec) (l: Vec): ℕ := ((dbl L C).filter (l ∈ ·)).card
lemma deg_fl (L C: Finset Vec) (l: Vec): deg L (fl C l) l = deg L C l := by
  unfold deg
  congr 1
  ext S
  simp only [mem_filter, and_congr_left_iff]
  exact fun hl => ⟨fun h => fl_fl C l ▸ dbl_fl h hl, fun h => dbl_fl h hl⟩
lemma dep {l x y z: Vec} (l0: l ≠ 0) (hx: l ⬝ᵥ x = 0) (hy: l ⬝ᵥ y = 0) (hz: l ⬝ᵥ z = 0) :
    ∃ a b c: ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ m: Vec,
      a * (m ⬝ᵥ x) + b * (m ⬝ᵥ y) + c * (m ⬝ᵥ z) = 0 := by
  let M: Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]
  have d: M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨l, l0, by
    ext i; fin_cases i <;> simpa [M, Matrix.mulVec, dotProduct_comm] using by assumption⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
  refine ⟨v 0, v 1, v 2, ?_, fun m => ?_⟩
  · by_contra n
    push Not at n
    exact v0 (by ext i; fin_cases i <;> simp [n])
  · have h i := congrFun hv i
    simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply,
      Matrix.cons_val] at h
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2
lemma deg_le {L: Finset Vec} (good: Good L) (C: Finset Vec) {l: Vec} (hl: l ∈ L) :
    deg L C l ≤ 2 := by
  by_contra n
  obtain ⟨S₁, h₁, S₂, h₂, S₃, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card.1 (not_le.1 n)
  have get: ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ (m x: Vec), m ∈ L ∧ l ⬝ᵥ x = 0 ∧ m ⬝ᵥ x = 0 ∧
      (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ x)) ∧ S = pencil L x ∧ S = {l, m} := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨c, x, x0, rfl, w⟩ := mem_dbl.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1 (by rw [card_erase_of_mem lS, c]: ((pencil L x).erase l).card = 1)
    have mS := mem_pencil.1 (mem_of_mem_erase (hm ▸ mem_singleton_self m))
    exact ⟨m, x, mS.1, (mem_pencil.1 lS).2, mS.2, w, rfl, by rw [← hm, insert_erase lS]⟩
  obtain ⟨a, x, aL, lx, ax, wx, ex, e₁⟩ := get _ h₁
  obtain ⟨b, y, bL, ly, hby, wy, ey, e₂⟩ := get _ h₂
  obtain ⟨c, z, cL, lz, cz, wz, ez, e₃⟩ := get _ h₃
  have str: ∀ {S R: Finset Vec} {m w: Vec}, S ≠ R → S = {l, m} → R.card = 2 → S.card = 2 →
      l ∈ R → R = pencil L w → m ∈ L → (∀ k ∈ L, 0 ≤ sg C k * (k ⬝ᵥ w)) →
      0 < sg C m * (m ⬝ᵥ w) := by
    intro S R m w ne e cR cS lR eR mL h
    refine lt_of_le_of_ne (h m mL) (Ne.symm (mul_ne_zero ?_ fun q => ne ?_))
    · intro h; have := sg_sq C m; simp [h] at this
    · refine eq_of_subset_of_card_le ?_ (by omega)
      rw [e, insert_subset_iff, singleton_subset_iff]
      exact ⟨lR, eR ▸ mem_pencil.2 ⟨mL, q⟩⟩
  have c₁ := (mem_dbl.1 (mem_filter.1 h₁).1).1
  have c₂ := (mem_dbl.1 (mem_filter.1 h₂).1).1
  have c₃ := (mem_dbl.1 (mem_filter.1 h₃).1).1
  have l₁ := (mem_filter.1 h₁).2
  have l₂ := (mem_filter.1 h₂).2
  have l₃ := (mem_filter.1 h₃).2
  have ay := str n₁₂ e₁ c₂ c₁ l₂ ey aL wy
  have az := str n₁₃ e₁ c₃ c₁ l₃ ez aL wz
  have bx := str n₁₂.symm e₂ c₁ c₂ l₁ ex bL wx
  have bz := str n₂₃ e₂ c₃ c₂ l₃ ez bL wz
  have cx := str n₁₃.symm e₃ c₁ c₃ l₁ ex cL wx
  have cy := str n₂₃.symm e₃ c₂ c₃ l₂ ey cL wy
  obtain ⟨p, q, r, nz, rel⟩ := dep (good.1 l hl) lx ly lz
  have ra: q * (sg C a * (a ⬝ᵥ y)) + r * (sg C a * (a ⬝ᵥ z)) = 0 := by
    linear_combination sg C a * rel a - sg C a * p * ax
  have rb: p * (sg C b * (b ⬝ᵥ x)) + r * (sg C b * (b ⬝ᵥ z)) = 0 := by
    linear_combination sg C b * rel b - sg C b * q * hby
  have rc: p * (sg C c * (c ⬝ᵥ x)) + q * (sg C c * (c ⬝ᵥ y)) = 0 := by
    linear_combination sg C c * rel c - sg C c * r * cz
  have two: ∀ {s t u v: ℝ}, 0 < u → 0 < v → s * u + t * v = 0 →
      (0 < s → t < 0) ∧ (s < 0 → 0 < t) ∧ (s = 0 → t = 0) := by
    intro s t u v hu hv h
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · by_contra n; nlinarith [mul_pos hs hu, mul_nonneg (not_lt.1 n) hv.le]
    · by_contra n; nlinarith [mul_pos (neg_pos.2 hs) hu, mul_nonneg (neg_nonneg.2 (not_lt.1 n)) hv.le]
    · subst hs; simpa [hv.ne'] using h
  have A := two ay az ra
  have B := two bx bz rb
  have D := two cx cy rc
  rcases lt_trichotomy p 0 with h | h | h
  · linarith [B.2.1 h, A.1 (D.2.1 h)]
  · simp [h, D.2.2 h, B.2.2 h] at nz
  · linarith [B.1 h, A.2.1 (D.1 h)]
lemma eight {L S: Finset Vec} (arr: Arrangement L) (hS: S ∈ vertices L) (c: S.card = 2) :
    8 ≤ ((T L).filter (S ∈ dbl L ·)).card := by
  have good := arr.good
  obtain ⟨_, x, x0, e⟩ := mem_vertices.1 hS
  obtain ⟨k, kL, kx⟩: ∃ k ∈ L, k ⬝ᵥ x ≠ 0 := by
    by_contra n
    push Not at n
    have eq: S = L := by rw [e]; exact filter_true_of_mem n
    obtain ⟨l, hl⟩ := arr.nonempty
    have h: (vertices L).filter (l ∈ ·) ⊆ {S} := by
      intro R hR
      obtain ⟨n, y, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hR).1
      rw [mem_singleton]
      exact eq_of_subset_of_card_le (eq ▸ filter_subset _ _) (by omega)
    have := card_le_card h
    have := arr.four l hl
    simp at *; omega
  let F: Vec → Finset (Finset Vec) := fun y =>
    S.powerset.image fun R => (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
  have hF: ∀ y: Vec, y ≠ 0 → S = pencil L y →
      (F y).card = 4 ∧ F y ⊆ (T L).filter (S ∈ dbl L ·) := by
    intro y y0 ey
    constructor
    · rw [card_image_of_injOn, card_powerset, c]
      · rfl
      intro R hR Q hQ eq
      have key: ∀ R ∈ S.powerset, ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) ∩ S = R := by
        intro R hR
        ext j
        simp only [mem_inter, mem_union, mem_filter]
        constructor
        · rintro ⟨h | h, jS⟩
          · rw [ey, mem_pencil] at jS; linarith [h.2, jS.2]
          · exact h
        · exact fun h => ⟨Or.inr h, mem_powerset.1 hR h⟩
      rw [← key R hR, ← key Q hQ]
      exact congrArg (· ∩ S) eq
    · intro C hC
      obtain ⟨R, hR, rfl⟩ := mem_image.1 hC
      rw [mem_powerset] at hR
      have sub: (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R ⊆ L :=
        union_subset (filter_subset _ _) (hR.trans (ey ▸ filter_subset _ _))
      have d: S ∈ dbl L ((L.filter fun j => 0 < j ⬝ᵥ y) ∪ R) := by
        refine mem_dbl.2 ⟨c, y, y0, ey, fun j hj => ?_⟩
        by_cases h: j ∈ (L.filter fun j => 0 < j ⬝ᵥ y) ∪ R
        · rw [sg_mem h]
          rcases mem_union.1 h with h | h
          · linarith [(mem_filter.1 h).2]
          · have := hR h; rw [ey, mem_pencil] at this; simp [this.2]
        · rw [sg_not h]
          have: ¬ 0 < j ⬝ᵥ y := fun q => h (mem_union_left _ (mem_filter.2 ⟨hj, q⟩))
          linarith
      exact mem_filter.2 ⟨dbl_tope good sub d, d⟩
  obtain ⟨a₁, b₁⟩ := hF x x0 e
  obtain ⟨a₂, b₂⟩ := hF (-x) (neg_ne_zero.2 x0) (by rw [e]; ext j; simp [mem_pencil])
  have dis: Disjoint (F x) (F (-x)) := by
    rw [disjoint_left]
    intro C h h'
    obtain ⟨R, hR, rfl⟩ := mem_image.1 h
    obtain ⟨Q, hQ, eq⟩ := mem_image.1 h'
    have kS: ∀ R ∈ S.powerset, k ∉ R := fun R hR h => by
      have := mem_powerset.1 hR h; rw [e, mem_pencil] at this; exact kx this.2
    have := congrArg (k ∈ ·) eq
    simp only [mem_union, mem_filter, kL, true_and, kS R hR, kS Q hQ, or_false, dotProduct_neg,
      eq_iff_iff] at this
    rcases lt_or_gt_of_ne kx with q | q
    · linarith [this.1 (by linarith)]
    · linarith [this.2 q]
  have := card_le_card (union_subset b₁ b₂)
  rw [card_union_of_disjoint dis, a₁, a₂] at this
  exact this
lemma sides {L: Finset Vec} (arr: Arrangement L) {l: Vec} (hl: l ∈ L) :
    ((T L).filter (fl · l ∈ T L)).card ≤ 4 * ((vertices L).filter (l ∈ ·)).card := by
  have ne: (L.erase l).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at n
    have e: L = {l} := n.resolve_left (ne_empty_of_mem hl)
    have h := arr.four l hl
    obtain ⟨S, hS⟩ := card_pos.1 (by omega: 0 < ((vertices L).filter (l ∈ ·)).card)
    obtain ⟨n, x, _, rfl⟩ := mem_vertices.1 (mem_filter.1 hS).1
    have := card_le_card (filter_subset (fun k: Vec => k ⬝ᵥ x = 0) L)
    have c: L.card = 1 := by rw [e, card_singleton]
    change 2 ≤ (L.filter fun k: Vec => k ⬝ᵥ x = 0).card at n
    omega
  have h := line_topes ne (notMem_erase l L) (by rw [insert_erase hl]; exact arr.good)
  rw [← line_pts (notMem_erase l L), insert_erase hl] at h
  have sub: (T L).filter (fl · l ∈ T L) ⊆
      topes (L.erase l) (K l) ∪ (topes (L.erase l) (K l)).image (insert l) := by
    intro C hC
    obtain ⟨hC, hD⟩ := mem_filter.1 hC
    obtain ⟨s, x, hx⟩ := mem_T.1 hC
    obtain ⟨_, y, hy⟩ := mem_T.1 hD
    have Z: C.erase l ∈ topes (L.erase l) (K l) := by
      refine mem_topes.2 ⟨erase_subset_erase _ s,
        (sg (fl C l) l * (l ⬝ᵥ y)) • x + (sg C l * (l ⬝ᵥ x)) • y, ?_, fun k hk => ?_⟩
      · rw [mem_K, sg_fl]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      · obtain ⟨kl, kL⟩ := mem_erase.1 hk
        rw [sg_congr (D := C) (by simp [kl])]
        have a := mul_pos (hy l hl) (hx k kL)
        have b := hy k kL
        rw [sg_fl_ne C kl] at b
        have b := mul_pos (hx l hl) b
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    by_cases c: l ∈ C
    · exact mem_union_right _ (mem_image.2 ⟨_, Z, insert_erase c⟩)
    · rw [erase_eq_of_notMem c] at Z; exact mem_union_left _ Z
  have a := card_le_card sub
  have b := card_union_le (topes (L.erase l) (K l)) ((topes (L.erase l) (K l)).image (insert l))
  have c := card_image_le (s := topes (L.erase l) (K l)) (f := insert l)
  omega
noncomputable def send (L C: Finset Vec) (l: Vec): ℕ :=
  if (walls L C).card = 3 ∧ deg L C l = 2 then 1 else 0
lemma handshake {L C: Finset Vec} (good: Good L) (hC: C ∈ T L) :
    ∑ l ∈ walls L C, deg L C l = 2 * (dbl L C).card := by
  simp only [deg, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (dbl_walls good hC hS)]
  exact (mem_dbl.1 hS).1
lemma nbrs {L C: Finset Vec} {l: Vec} (h: deg L C l = 2) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C := by
  obtain ⟨S, R, ne, e⟩ := card_eq_two.1 h
  have get: ∀ S ∈ (dbl L C).filter (l ∈ ·), ∃ m, l ≠ m ∧ S = {l, m} ∧ {l, m} ∈ dbl L C := by
    intro S h
    obtain ⟨h, lS⟩ := mem_filter.1 h
    obtain ⟨m, hm⟩ := card_eq_one.1
      (by rw [card_erase_of_mem lS, (mem_dbl.1 h).1]: (S.erase l).card = 1)
    have eS: S = {l, m} := by rw [← hm, insert_erase lS]
    exact ⟨m, (mem_erase.1 (hm ▸ mem_singleton_self m)).1.symm, eS, eS ▸ h⟩
  obtain ⟨m, lm, eS, hm⟩ := get S (by rw [e]; simp)
  obtain ⟨n, ln, eR, hn⟩ := get R (by rw [e]; simp)
  exact ⟨m, n, lm, ln, fun q => ne (by rw [eS, eR, q]), hm, hn⟩
lemma across {L C: Finset Vec} (good: Good L) (hC: C ∈ T L) {l: Vec} (hl: l ∈ walls L C)
    (h: send L (fl C l) l = 1) :
    ∃ m n, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ {l, m} ∈ dbl L C ∧ {l, n} ∈ dbl L C ∧
      m ∈ walls L C ∧ n ∈ walls L C ∧ walls L (fl C l) = {l, m, n} := by
  have q: (walls L (fl C l)).card = 3 ∧ deg L (fl C l) l = 2 := by
    by_contra n; simp [send, n] at h
  obtain ⟨m, n, lm, ln, mn, hm, hn⟩ := nbrs (deg_fl L C l ▸ q.2)
  have hD := (mem_walls.1 hl).2
  refine ⟨m, n, lm, ln, mn, hm, hn, dbl_walls good hC hm (by simp), dbl_walls good hC hn (by simp),
    (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · have a := dbl_walls good hD (dbl_fl hm (by simp: l ∈ ({l, m}: Finset Vec)))
    have b := dbl_walls good hD (dbl_fl hn (by simp: l ∈ ({l, n}: Finset Vec)))
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact a (by simp)
    · exact a (by simp)
    · exact b (by simp)
  · rw [q.1, card_eq_three.2 ⟨l, m, n, lm, ln, mn, rfl⟩]
lemma adjacent {L C: Finset Vec} (arr: Arrangement L) (hC: C ∈ T L) (four: (walls L C).card = 4)
    {a c: Vec} (ha: a ∈ walls L C) (hc: c ∈ walls L C) (ac: a ≠ c)
    (sa: send L (fl C a) a = 1) (sc: send L (fl C c) c = 1): {a, c} ∈ dbl L C := by
  by_contra no
  have cB: (((walls L C).erase a).erase c).card = 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ac.symm, hc⟩), card_erase_of_mem ha, four]
  refine blocked (A := {a, c}) (B := ((walls L C).erase a).erase c) arr hC card_le_two cB.le
    (fun l hl => ?_) fun b hb => ?_
  · simp only [mem_insert, mem_singleton, mem_erase]; tauto
  · have go: ∀ {a c: Vec}, a ∈ walls L C → send L (fl C a) a = 1 → {a, c} ∉ dbl L C →
        ∀ l ∈ walls L (fl C a), l = a ∨ (l ≠ a ∧ l ≠ c ∧ l ∈ walls L C) := by
      intro a c ha sa no l hl
      obtain ⟨m, n, am, an, _, hm, hn, wm, wn, e⟩ := across arr.good hC ha sa
      rw [e] at hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨am.symm, fun q => no (q ▸ hm), wm⟩
      · exact Or.inr ⟨an.symm, fun q => no (q ▸ hn), wn⟩
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine ⟨ha, fun l hl => (go ha sa no l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
    · refine ⟨hc, fun l hl => (go hc sc (pair_comm a b ▸ no) l hl).imp_right fun h => ?_⟩
      simp only [mem_erase]; tauto
theorem cell {L C: Finset Vec} (arr: Arrangement L) (hC: C ∈ T L) :
    (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l + 14 ≤
      5 * (walls L C).card + ∑ l ∈ walls L C, send L C l := by
  have good := arr.good
  have three: 3 ≤ (walls L C).card := by
    by_contra n
    exact blocked (A := ∅) (B := walls L C) arr hC (by simp) (by omega) (fun _ h => Or.inr h)
      (by simp)
  have H := handshake good hC
  have dl: ∀ l ∈ walls L C, deg L C l ≤ 2 := fun l hl => deg_le good C (mem_walls.1 hl).1
  have recv: ∀ l, send L (fl C l) l ≤ if deg L C l = 2 then 1 else 0 := by
    intro l; unfold send; rw [deg_fl]; split_ifs <;> simp_all
  have R := sum_le_sum (s := walls L C) fun l _ => recv l
  have E₁: ∑ l ∈ walls L C, deg L C l ≤
      ∑ l ∈ walls L C, (1 + if deg L C l = 2 then 1 else 0) :=
    sum_le_sum fun l hl => by have := dl l hl; split_ifs <;> omega
  have E₂: ∑ l ∈ walls L C, 2 * (if deg L C l = 2 then 1 else 0) ≤ ∑ l ∈ walls L C, deg L C l :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  have E₃: ∑ l ∈ walls L C, (if deg L C l = 2 then 1 else 0) ≤ ∑ _l ∈ walls L C, 1 :=
    sum_le_sum fun l _ => by split_ifs <;> omega
  rw [sum_add_distrib, ← card_eq_sum_ones] at E₁
  rw [← mul_sum] at E₂
  rw [← card_eq_sum_ones] at E₃
  have E₄ := sum_le_card_nsmul _ _ 2 dl
  rw [smul_eq_mul] at E₄
  by_cases tri: (walls L C).card = 3
  · have s: ∑ l ∈ walls L C, send L C l = ∑ l ∈ walls L C, if deg L C l = 2 then 1 else 0 :=
      sum_congr rfl fun l _ => by simp [send, tri]
    have r: ∑ l ∈ walls L C, send L (fl C l) l = 0 := by
      refine sum_eq_zero fun l hl => ?_
      by_contra n
      have one: send L (fl C l) l = 1 := by
        have := recv l; split_ifs at this <;> omega
      obtain ⟨m, k, lm, lk, mk, _, _, wm, wk, e⟩ := across good hC hl one
      refine blocked (A := {l}) (B := (walls L C).erase l) arr hC (by simp)
        (by rw [card_erase_of_mem hl, tri]) (fun j hj => ?_) fun a ha => ?_
      · simp only [mem_singleton, mem_erase]; tauto
      · rw [mem_singleton] at ha
        subst ha
        refine ⟨hl, fun j hj => ?_⟩
        rw [e] at hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_erase.2 ⟨lm.symm, wm⟩)
        · exact Or.inr (mem_erase.2 ⟨lk.symm, wk⟩)
    omega
  by_cases quad: (walls L C).card = 4
  · suffices (dbl L C).card + ∑ l ∈ walls L C, send L (fl C l) l ≤ 6 by omega
    by_contra big
    have d4: (dbl L C).card = 4 := by omega
    have card: ∑ l ∈ walls L C, send L (fl C l) l =
        ((walls L C).filter fun l => send L (fl C l) l = 1).card := by
      rw [card_filter]
      refine sum_congr rfl fun l _ => ?_
      have := recv l; split_ifs at * <;> omega
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.1
      (by omega: 2 < ((walls L C).filter fun l => send L (fl C l) l = 1).card)
    rw [mem_filter] at ha hb hc
    have hab := adjacent arr hC quad ha.1 hb.1 ab ha.2 hb.2
    have hac := adjacent arr hC quad ha.1 hc.1 ac ha.2 hc.2
    have hbc := adjacent arr hC quad hb.1 hc.1 bc hb.2 hc.2
    obtain ⟨S, hS, nS⟩ := exists_mem_notMem_of_card_lt_card
      (s := {{a, b}, {a, c}, {b, c}}) (t := dbl L C) (by
        have := card_le_three (a := ({a, b}: Finset Vec)) (b := {a, c}) (c := {b, c}); omega)
    simp only [mem_insert, mem_singleton, not_or] at nS
    have c2 := (mem_dbl.1 hS).1
    have full: ∀ {p q r: Vec}, p ∈ walls L C → q ≠ r → p ≠ q → p ≠ r → {p, q} ∈ dbl L C →
        {p, r} ∈ dbl L C → S ≠ {p, q} → S ≠ {p, r} → p ∉ S := by
      intro p q r hp qr pq pr h₁ h₂ n₁ n₂ pS
      have := dl p hp
      have: ({{p, q}, {p, r}, S}: Finset (Finset Vec)) ⊆ (dbl L C).filter (p ∈ ·) := by
        intro R hR
        simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl | rfl <;> simp [*]
      have := card_le_card this
      rw [card_eq_three.2 ⟨_, _, _, fun h => ?_, n₁.symm, n₂.symm, rfl⟩] at this
      · unfold deg at *; omega
      · have: q ∈ ({p, r}: Finset Vec) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        exact this.elim pq.symm qr
    have na := full ha.1 bc ab ac hab hac nS.1 nS.2.1
    have nb := full hb.1 ac ab.symm bc (pair_comm a b ▸ hab) hbc (pair_comm a b ▸ nS.1) nS.2.2
    have nc := full hc.1 ab ac.symm bc.symm (pair_comm a c ▸ hac) (pair_comm b c ▸ hbc)
      (pair_comm a c ▸ nS.2.1) (pair_comm b c ▸ nS.2.2)
    have sub: S ⊆ (((walls L C).erase a).erase b).erase c := by
      intro k hk
      simp only [mem_erase]
      exact ⟨fun e => nc (e ▸ hk), fun e => nb (e ▸ hk), fun e => na (e ▸ hk),
        dbl_walls good hC hS hk⟩
    have := card_le_card sub
    rw [card_erase_of_mem (by simp [mem_erase, ac.symm, bc.symm, hc.1]),
      card_erase_of_mem (by simp [mem_erase, ab.symm, hb.1]), card_erase_of_mem ha.1] at this
    omega
  omega
end Face
open Finset Face
open scoped Classical Matrix
theorem faceInequality: FaceInequality := by
  intro L arr
  have good := arr.good
  have loc := sum_le_sum fun C (hC: C ∈ T L) => cell arr hC
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at loc
  have swap: ∑ C ∈ T L, ∑ l ∈ walls L C, send L (fl C l) l =
      ∑ C ∈ T L, ∑ l ∈ walls L C, send L C l := by
    simp only [walls, sum_filter]
    rw [sum_comm, sum_comm (s := T L)]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fl · l) (fl · l) ?_ ?_ (fun _ _ => fl_fl _ _) (fun _ _ => fl_fl _ _)
      fun _ _ => rfl <;>
    · intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨hC.2, by rw [fl_fl]; exact hC.1⟩
  have E: (T L).card = _ := euler arr.nonempty good
  have W: ∑ C ∈ T L, (walls L C).card ≤ 4 * ∑ S ∈ vertices L, S.card := by
    calc _ = ∑ l ∈ L, ((T L).filter (fl · l ∈ T L)).card := by
          simp only [walls, card_filter]; exact sum_comm
      _ ≤ ∑ l ∈ L, 4 * ((vertices L).filter (l ∈ ·)).card := sum_le_sum fun l hl => sides arr hl
      _ = _ := by
          rw [← mul_sum]
          congr 1
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨_, x, _, rfl⟩ := mem_vertices.1 hS
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show pencil L x ⊆ L from filter_subset _ _)]
  have D: 8 * ((vertices L).filter (·.card = 2)).card ≤ ∑ C ∈ T L, (dbl L C).card := by
    calc _ = ∑ S ∈ (vertices L).filter (·.card = 2), 8 := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (vertices L).filter (·.card = 2), ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum fun S hS => eight arr (mem_filter.1 hS).1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ vertices L, ((T L).filter (S ∈ dbl L ·)).card :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [← card_filter, filter_mem_eq_inter,
            inter_eq_right.2 (show dbl L C ⊆ vertices L from filter_subset _ _)]
  have V: ∑ S ∈ vertices L, (S.card - 1) + (vertices L).card = ∑ S ∈ vertices L, S.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun S hS => Nat.sub_add_cancel (by have := (mem_vertices.1 hS).1; omega)
  have key: ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card: ℤ)) =
      7 * (vertices L).card - 2 * ((∑ S ∈ vertices L, S.card: ℕ): ℤ)
        - 2 * (((vertices L).filter (·.card = 2)).card: ℤ) := by
    rw [card_filter, card_eq_sum_ones]
    push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := (mem_vertices.1 hS).1
    split_ifs <;> omega
  rw [key]
  omega
end XMGascaArr
end
section
namespace XMGascaBudget
open Finset XMGascaArr XMGascaFaces
open scoped Classical Matrix
def Distinct (L: Finset Vec): Prop :=
  ∀ l ∈ L, ∀ m ∈ L, l ≠ m → LinearIndependent ℝ ![l, m]
theorem zero_iff_cross {l m x: Vec} (ind: LinearIndependent ℝ ![l, m]) (nx: x ≠ 0)
    (hl: l ⬝ᵥ x = 0) (hm: m ⬝ᵥ x = 0) (k: Vec): k ⬝ᵥ x = 0 ↔ k ⬝ᵥ (l ⨯₃ m) = 0 := by
  have nc := crossProduct_ne_zero_iff_linearIndependent.mpr ind
  have z: x ⨯₃ (l ⨯₃ m) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm x m, hl, hm, zero_smul, zero_smul,
      sub_zero]
  have e := cross_cross_eq_smul_sub_smul' k x (l ⨯₃ m)
  rw [z, map_zero, dotProduct_comm x k] at e
  have e := (sub_eq_zero.mp e.symm)
  constructor <;> intro h <;> rw [h, zero_smul] at e
  · exact (smul_eq_zero.mp e).resolve_right nx
  · exact (smul_eq_zero.mp e.symm).resolve_right nc
theorem pencil_unique {L: Finset Vec} (dis: Distinct L) {x y l m: Vec} (nx: x ≠ 0)
    (ny: y ≠ 0) (ne: l ≠ m) (lx: l ∈ pencil L x) (mx: m ∈ pencil L x)
    (ly: l ∈ pencil L y) (my: m ∈ pencil L y): pencil L x = pencil L y := by
  simp only [pencil, mem_filter] at lx mx ly my
  have ind := dis l lx.1 m mx.1 ne
  exact filter_congr fun k _ => (zero_iff_cross ind nx lx.2 mx.2 k).trans
    (zero_iff_cross ind ny ly.2 my.2 k).symm
theorem pencil_vertex {L: Finset Vec} {x: Vec} (nx: x ≠ 0) (two: 2 ≤ (pencil L x).card) :
    pencil L x ∈ vertices L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), two, x, nx, rfl⟩
theorem joined {L: Finset Vec} (dis: Distinct L) {l m: Vec} (hl: l ∈ L) (hm: m ∈ L)
    (ne: l ≠ m): ∃ S ∈ vertices L, l ∈ S ∧ m ∈ S := by
  have a: l ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hl, dot_self_cross l m⟩
  have b: m ∈ pencil L (l ⨯₃ m) := mem_filter.mpr ⟨hm, dot_cross_self l m⟩
  exact ⟨_, pencil_vertex (crossProduct_ne_zero_iff_linearIndependent.mpr (dis l hl m hm ne))
    (one_lt_card.mpr ⟨l, a, m, b, ne⟩), a, b⟩
theorem pair_count {L: Finset Vec} (dis: Distinct L) :
    ∑ S ∈ vertices L, S.card * S.card ≤ L.card * L.card - L.card + ∑ S ∈ vertices L, S.card := by
  have d: (vertices L: Set (Finset Vec)).PairwiseDisjoint offDiag := by
    intro S hS T hT ne
    refine disjoint_left.mpr fun p ps pt => ne ?_
    obtain ⟨_, _, x, nx, rfl⟩ := mem_filter.mp hS
    obtain ⟨_, _, y, ny, rfl⟩ := mem_filter.mp hT
    rw [mem_offDiag] at ps pt
    exact XMGascaBudget.pencil_unique dis nx ny ps.2.2 ps.1 ps.2.1 pt.1 pt.2.1
  have sub: (vertices L).biUnion offDiag ⊆ L.offDiag := by
    intro p hp
    obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hp
    have s := mem_powerset.mp (mem_filter.mp hS).1
    rw [mem_offDiag] at hp ⊢
    exact ⟨s hp.1, s hp.2.1, hp.2.2⟩
  have c := card_le_card sub
  rw [card_biUnion d, offDiag_card] at c
  have e: ∑ S ∈ vertices L, S.card * S.card =
      ∑ S ∈ vertices L, S.offDiag.card + ∑ S ∈ vertices L, S.card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ => by
      rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  omega
theorem weighted (face: FaceInequality) {L: Finset Vec} (dis: Distinct L)
    (big: 20 ≤ L.card) (cap: ∀ x: Vec, x ≠ 0 → (pencil L x).card ≤ 7) :
    ∑ S ∈ vertices L, penalty S.card + 14 + L.card ≤ L.card * L.card := by
  have size: ∀ S ∈ vertices L, 2 ≤ S.card ∧ S.card ≤ 7 := by
    intro S hS
    obtain ⟨_, two, x, nx, rfl⟩ := mem_filter.mp hS
    exact ⟨two, cap x nx⟩
  have arr: Arrangement L := by
    refine ⟨card_pos.mp (by omega), fun l hl => ?_, dis, fun l hl => ?_⟩
    · obtain ⟨m, hm, ne⟩ := exists_mem_ne (by omega: 1 < L.card) l
      exact (dis l hl m hm ne.symm).ne_zero 0
    · have sub: L.erase l ⊆ ((vertices L).filter fun S => l ∈ S).biUnion (·.erase l) := by
        intro m hm
        obtain ⟨ne, hm⟩ := mem_erase.mp hm
        obtain ⟨S, hS, ls, ms⟩ := joined dis hl hm ne.symm
        exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS, ls⟩, mem_erase.mpr ⟨ne, ms⟩⟩
      have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 6 fun S hS => by
        have := size S (mem_filter.mp hS).1
        rw [card_erase_of_mem (mem_filter.mp hS).2]
        omega)
      rw [card_erase_of_mem hl] at c
      omega
  have f := face L arr
  have e: 2 * ∑ S ∈ vertices L, (if S.card ≤ 3 then 1 else 7 - 2 * (S.card: ℤ)) +
      ∑ S ∈ vertices L, (penalty S.card: ℤ) + ∑ S ∈ vertices L, (S.card: ℤ) =
      ∑ S ∈ vertices L, (S.card: ℤ) * S.card := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨lo, hi⟩ := size S hS
    generalize S.card = j at lo hi
    interval_cases j <;> norm_num [penalty, indicator]
  have p := pair_count dis
  have q := Nat.le_mul_self L.card
  zify [q] at p ⊢
  linarith only [p, e, f]
theorem indexed {ι: Type*} {I: Finset ι} {f: ι → Finset Vec} {V: Finset (Finset Vec)}
    (mem: ∀ i ∈ I, 2 ≤ (f i).card → f i ∈ V)
    (inj: ∀ i ∈ I, ∀ j ∈ I, 2 ≤ (f i).card → f i = f j → i = j) :
    ∑ i ∈ I, penalty (f i).card ≤ ∑ S ∈ V, penalty S.card := by
  have e: ∑ i ∈ I, penalty (f i).card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card := by
    refine (sum_filter_of_ne fun i _ ne => ?_).symm
    by_contra lt
    have: (f i).card < 2 := not_le.mp lt
    generalize (f i).card = j at this ne
    interval_cases j <;> exact ne (by decide)
  have im: ∑ S ∈ (I.filter fun i => 2 ≤ (f i).card).image f, penalty S.card =
      ∑ i ∈ I.filter (fun i => 2 ≤ (f i).card), penalty (f i).card :=
    sum_image fun i hi j hj eq =>
      inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 eq
  rw [e, ← im]
  refine sum_le_sum_of_subset fun S hS => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hS
  exact mem i (mem_filter.mp hi).1 (mem_filter.mp hi).2
end XMGascaBudget
namespace OMA.S_g_gasca_maeztu_7.XM
noncomputable section
open Finset XMGascaArr XMGascaFaces XMGascaBudget
open scoped Classical Matrix
def nodeForm (p: Point): Vec := ![p.1, p.2, 1]
def lineForm (u: Equation): Vec := ![u.1, u.2.1, u.2.2]
theorem nodeForm_ne (p: Point): nodeForm p ≠ 0 := fun h => one_ne_zero (congrFun h 2)
theorem nodeForm_inj: Function.Injective nodeForm := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)
theorem lineForm_node (u: Equation) (p: Point): lineForm u ⬝ᵥ nodeForm p = 0 ↔ through u p := by
  simp [lineForm, nodeForm, through, add_assoc]
theorem nodes_distinct (A: Finset Point): Distinct (A.image nodeForm) := by
  intro l hl m hm ne
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  obtain ⟨q, _, rfl⟩ := mem_image.mp hm
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0: a * p.1 + b * q.1 = 0 := by simpa [nodeForm] using congrFun h 0
  have h1: a * p.2 + b * q.2 = 0 := by simpa [nodeForm] using congrFun h 1
  have h2: a + b = 0 := by simpa [nodeForm] using congrFun h 2
  have hb: b = -a := by linarith only [h2]
  subst hb
  have a0: a = 0 := by
    by_contra na
    refine ne (congrArg nodeForm (Prod.ext ?_ ?_))
    · exact mul_left_cancel₀ na (by linarith only [h0])
    · exact mul_left_cancel₀ na (by linarith only [h1])
  simp [a0]
theorem node_pencil (A: Finset Point) (u: Equation) :
    pencil (A.image nodeForm) (lineForm u) = (lineSet A u).image nodeForm := by
  unfold pencil lineSet
  rw [filter_image]
  congr 1
  exact filter_congr fun p _ => by rw [dotProduct_comm, lineForm_node]
theorem incidence_budget_seven (face: FaceInequality) {A: Finset Point} (h: IsGC 7 A)
    (cap: Capped A 7) :
    2*(linesOf A 3).card + 7*(linesOf A 4).card + 13*(linesOf A 5).card +
      20*(linesOf A 6).card + 28*(linesOf A 7).card ≤ 623 := by
  have size: (A.image nodeForm).card = 36 := by
    rw [card_image_of_injective _ nodeForm_inj, h.1]
  have w := weighted face (nodes_distinct A) (by omega) (by
    intro x nx
    have ex: x = lineForm (x 0, x 1, x 2) := by
      ext i; fin_cases i <;> rfl
    rw [ex, node_pencil, card_image_of_injective _ nodeForm_inj]
    by_cases g: proper (x 0, x 1, x 2)
    · exact cap _ g
    · obtain ⟨a, b⟩ := not_or.mp g
      have a: x 0 = 0 := not_not.mp a
      have b: x 1 = 0 := not_not.mp b
      have c: x 2 ≠ 0 := fun c => nx (by ext i; fin_cases i <;> assumption)
      have em: lineSet A (x 0, x 1, x 2) = ∅ :=
        filter_eq_empty_iff.mpr fun p _ t => c (by simpa [through, a, b] using t)
      rw [em]; decide)
  have i := indexed (I := traces A) (f := fun l => l.image nodeForm) (V := vertices (A.image nodeForm))
    (fun l hl two => by
      obtain ⟨u, g, rfl⟩ := trace_mem.mp hl
      rw [← node_pencil] at two ⊢
      refine pencil_vertex (fun z => ?_) two
      rcases g with g | g
      · exact g (congrFun z 0)
      · exact g (congrFun z 1))
    (fun l _ m _ _ e => image_injective nodeForm_inj e)
  simp only [card_image_of_injective _ nodeForm_inj] at i
  rw [sum_penalty] at i
  change 4*(linesOf A 3).card + 14*(linesOf A 4).card + 26*(linesOf A 5).card +
    40*(linesOf A 6).card + 56*(linesOf A 7).card ≤ _ at i
  rw [size] at w
  omega
end
end OMA.S_g_gasca_maeztu_7.XM
end
end
end

section
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem line_dvd_zeros {u: Equation} (hu: proper u) {d: ℕ} {F: Curve}
    (dF: F.totalDegree ≤ d) {R: Finset Point} (size: d < R.card) (on: ∀ p ∈ R, through u p)
    (zero: ∀ p ∈ R, valAt p F = 0): form u ∣ F := by
  obtain ⟨R',sub,size'⟩ := exists_subset_card_eq (show d+1 ≤ R.card from size)
  replace on: ∀ p ∈ R', through u p := fun p hp => on p (sub hp)
  replace zero: ∀ p ∈ R', valAt p F = 0 := fun p hp => zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e := (totalDegree_eq_zero_iff_eq_C (p := F)).mp (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R'.card by omega)
    have z := zero p hp
    rw [e] at z ⊢
    have: coeff 0 F = 0 := by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx: x ∈ R'): CanSep (d+1) R' x := by
    choose! l dl zl nl using fun q (hq: q ≠ x) => line_separates_two hq
    refine ⟨∏ q ∈ R'.erase x, l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a := sum_le_sum (s := R'.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur: Function.Surjective (samples R' (d+1)) := fun g => interpolate_users g fun x _ => sep x x.2
  have rk := LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g: DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj: Function.Injective g := fun a b e => mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w: ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) e)
  have dim: finrank ℝ (DSpace d) = finrank ℝ ↥(LinearMap.ker (samples R' (d+1))) := by
    rw [dim_space]
    have e: (d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2) := by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z: ↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w: ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) hv).symm⟩

namespace Saturated

variable {A R l m: Finset Point} {S: Point → Finset (Finset Point)}
  {u: Finset Point → Equation} {F Q G: Curve}

theorem common_dvd {d: ℕ} (nF: F ≠ 0) (dF: F.totalDegree + d ≤ 6)
    (zF: ∀ p ∈ R, valAt p F = 0) (dQ: Q.totalDegree ≤ 6)
    (zQ: ∀ p ∈ R, valAt p Q = 0) (nd: ¬ F ∣ Q)
    (rank: finrank ℝ (I R 6) = (d+2)*(d+1)/2 + 1)
    (g: G ∣ F) (h: G ∣ Q) {P: Curve} (dP: P.totalDegree ≤ 6)
    (zP: ∀ p ∈ R, valAt p P = 0): G ∣ P := by
  let f: (DSpace d × ℝ) →ₗ[ℝ] ↥(I R 6) :=
    { toFun := fun v => ⟨⟨F * v.1.val + C v.2 * Q, by
        rw [mem_restrictTotalDegree]
        exact (totalDegree_add ..).trans (max_le
          ((totalDegree_mul ..).trans ((Nat.add_le_add_left (deg_mem v.1) _).trans dF))
          ((totalDegree_mul ..).trans (by simpa using dQ)))⟩,
        mem_I.mpr (by
          intro p hp
          change valAt p (F * v.1.val + C v.2 * Q) = 0
          rw [map_add,map_mul,map_mul,zF p hp,zQ p hp,zero_mul,mul_zero,zero_add])⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        apply Subtype.ext
        change F * (v.1.val+w.1.val) + C (v.2+w.2) * Q =
          F * v.1.val + C v.2 * Q + (F * w.1.val + C w.2 * Q)
        rw [map_add]
        ring
      map_smul' := by
        intro a v
        apply Subtype.ext
        apply Subtype.ext
        change F * (a • v.1.val) + C (a*v.2) * Q = a • (F * v.1.val + C v.2 * Q)
        rw [map_mul,mul_smul_comm,smul_add,mul_assoc (C a),MvPolynomial.C_mul'] }
  have inj: Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have z: F * v.1.val + C v.2 * Q = 0 := congrArg (fun z: ↥(I R 6) => z.val.val) hv
    have b: v.2 = 0 := by
      by_contra h
      apply nd
      have a: F ∣ C v.2 * Q := by
        rw [eq_neg_of_add_eq_zero_right z]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      have c := dvd_mul_of_dvd_right a (C (v.2)⁻¹)
      rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul] at c
    rw [b,map_zero,zero_mul,add_zero] at z
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nF)) b
  have dim: finrank ℝ (DSpace d × ℝ) = finrank ℝ (I R 6) := by
    rw [finrank_prod,dim_space,Module.finrank_self,rank]
  let a: ↥(I R 6) := ⟨⟨P,(mem_restrictTotalDegree _ _ _).mpr dP⟩,mem_I.mpr zP⟩
  obtain ⟨v,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj a
  have w: F * v.1.val + C v.2 * Q = P := congrArg (fun z: ↥(I R 6) => z.val.val) e
  rw [← w]
  exact dvd_add (dvd_mul_of_dvd_left g _) (dvd_mul_of_dvd_right h _)

theorem no_common (h: IsGC 7 A) (cov: ∀ y ∈ A, IsCover A y (S y))
    (sl: l.card = 6) (sat: (users A S l).card = 7)
    {W: Finset (Finset Point)} (lw: l ∈ W) (size: 3 ≤ W.card)
    (all: ∀ x ∈ users A S l, W ⊆ S x): False := by
  obtain ⟨T,_,_,k,_,n⟩ := excess_union h cov (by omega) (by omega) lw (by omega) all
    (by omega) (by rw [sl,sat]; decide)
  have t: T.card = 3 ∨ T.card = 4 := by omega
  rcases t with e | e <;> rw [e,sat] at n <;> revert n <;> decide

theorem ranks (h: IsGC 7 A) (cov: ∀ y ∈ A, IsCover A y (S y))
    (hl: IsLine A l) (sl: l.card = 6) (sat: (users A S l).card = 7) :
    let R := A \ (l ∪ users A S l)
    finrank ℝ (I R 3) = 0 ∧ finrank ℝ (I R 4) = 1 ∧ finrank ℝ (I R 5) = 3 := by
  intro R
  obtain ⟨a,b,bd,up,top,sum,six,poly,fac⟩ := users_growth h S cov hl (card_pos.mp (by omega))
  rcases BinaryGrowth.boundary_sextic _ bd up (top.trans sl)
    (by rw [sum 6,six,sat]) poly with p | ⟨g,dg,dv⟩
  · rw [sum 3,sum 4,sum 5] at p
    exact p
  · obtain ⟨W,c,lW,co⟩ := fac g dv
    exact (no_common h cov sl sat lW (by omega) co).elim

theorem residual (h: IsGC 7 A) (cov: ∀ y ∈ A, IsCover A y (S y))
    (hl: IsLine A l) (sl: l.card = 6) (sat: (users A S l).card = 7) :
    let R := A \ (l ∪ users A S l)
    R.card = 23 ∧ ∃ F: Curve, F ≠ 0 ∧ F.totalDegree = 4 ∧ ∀ p ∈ R, valAt p F = 0 := by
  intro R
  have z := ranks h cov hl sl sat
  have a: l ∪ users A S l ⊆ A := union_subset hl.sub (filter_subset _ _)
  have b: Disjoint l (users A S l) := by
    rw [disjoint_left]
    intro x xl xu
    obtain ⟨xA,lx⟩ := mem_filter.mp xu
    have t: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,lx,xl⟩
    rw [(cov x xA).2.2] at t
    exact (notMem_erase _ _) t
  constructor
  · unfold R
    rw [card_sdiff_of_subset a,card_union_of_disjoint b,h.1,sl,sat]
  have p: 0 < finrank ℝ (I R 4) := by rw [z.2.1]; decide
  let _: Nontrivial ↥(I R 4) := (finrank_pos_iff (R := ℝ) (M := ↥(I R 4))).mp p
  obtain ⟨f,nf⟩ := exists_ne (0: ↥(I R 4))
  have nz: f.val.val ≠ 0 := fun hz => nf (Subtype.ext (Subtype.ext hz))
  refine ⟨f.val.val,nz,?_,mem_I.mp f.2⟩
  have ub := deg_mem f.val
  by_contra ne
  let g: ↥(I R 3) := ⟨⟨f.val.val,(mem_restrictTotalDegree _ _ _).mpr (by omega)⟩,
    mem_I.mpr (mem_I.mp f.2)⟩
  have sub: Subsingleton ↥(I R 3) := (finrank_zero_iff (R := ℝ) (M := ↥(I R 3))).mp z.1
  exact nz (congrArg (fun a: ↥(I R 3) => a.val.val) (sub.elim g 0))

theorem large_factor {T: Finset (Finset Point)} {d: ℕ}
    (hu: Eqs A u) (lines: ∀ m ∈ T, IsLine A m) (ra: R ⊆ A)
    (cover: R ⊆ T.biUnion id) (sz: T.card * d < R.card)
    (dF: F.totalDegree ≤ d) (zF: ∀ p ∈ R, valAt p F = 0) :
    ∃ m ∈ T, form (u m) ∣ F := by
  by_contra! none
  have small (m) (hm: m ∈ T): (m ∩ R).card ≤ d := by
    by_contra! big
    refine none m hm (line_dvd_zeros (hu m (lines m hm)).1 dF big ?_ ?_)
    · intro p hp
      exact (form_through ..).mp ((hu.mem (lines m hm) (ra (mem_inter.mp hp).2)).mpr (mem_inter.mp hp).1)
    exact fun p hp => zF p (mem_inter.mp hp).2
  have s: R ⊆ T.biUnion fun m => m ∩ R := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp (cover hp)
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨pm,hp⟩⟩
  exact (not_le_of_gt sz) ((card_le_card s).trans (card_biUnion_le_card_mul _ _ _ small))

theorem vanishing {x: Point} (cov: ∀ y ∈ A, IsCover A y (S y))
    (hx: x ∈ users A S l) :
    (A \ (l ∪ users A S l)) ⊆ ((S x).erase l).biUnion id := by
  intro p hp
  obtain ⟨pa,pn⟩ := mem_sdiff.mp hp
  have ne: p ≠ x := fun e => pn (mem_union_right _ (e.symm ▸ hx))
  have py: p ∈ (S x).biUnion id := by
    rw [(cov x (mem_filter.mp hx).1).2.2]
    exact mem_erase.mpr ⟨ne,pa⟩
  obtain ⟨m,hm,pm⟩ := mem_biUnion.mp py
  have ml: m ≠ l := fun e => pn (mem_union_left _ (e ▸ (show p ∈ m from pm)))
  exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml,hm⟩,pm⟩

theorem criterion (h: IsGC 7 A) (cap: Capped A 7)
    (cov: ∀ y ∈ A, IsCover A y (S y)) (hl: IsLine A l)
    (sl: l.card = 6) (sat: (users A S l).card = 7)
    (hu: Eqs A u) {x: Point} (hx: x ∈ users A S l)
    (nF: F ≠ 0) (dF: F.totalDegree = 4)
    (zF: ∀ p ∈ A \ (l ∪ users A S l), valAt p F = 0)
    (big: ∃ m ∈ (S x).erase l, form (u m) ∣ F) :
    F ∣ lp u ((S x).erase l) := by
  by_contra nd
  let R := A \ (l ∪ users A S l)
  let T := (S x).erase l
  have ra: R ⊆ A := sdiff_subset
  have nr: R.card = 23 := (residual h cov hl sl sat).1
  have cover: R ⊆ T.biUnion id := vanishing cov hx
  have lines (m) (hm: m ∈ T) := (cov x (mem_filter.mp hx).1).2.1 m (mem_erase.mp hm).2
  have deg (y) (hy: y ∈ users A S l): (lp u ((S y).erase l)).totalDegree ≤ 6 := by
    have sy := cov y (mem_filter.mp hy).1
    have g (m) (hm: m ∈ (S y).erase l) := (hu m (sy.2.1 m (mem_erase.mp hm).2)).1
    rw [show (lp u ((S y).erase l)).totalDegree = _ from partner_product g,
      card_erase_of_mem (mem_filter.mp hy).2,sy.1]
  have van (y) (hy: y ∈ users A S l) (p) (hp: p ∈ R) :
      valAt p (lp u ((S y).erase l)) = 0 := by
    exact (hu.zero (fun m hm => (cov y (mem_filter.mp hy).1).2.1 m (mem_erase.mp hm).2)
      (ra hp)).mpr (vanishing cov hy hp)
  have rk: finrank ℝ (I R 6) = 7 := (user_ranks_general h cov hl).1.trans sat
  have co (m) (hm: m ∈ T) (dvd: form (u m) ∣ F) (y) (hy: y ∈ users A S l) :
      m ∈ S y := by
    have d: form (u m) ∣ lp u ((S y).erase l) :=
      common_dvd (d := 2) nF (by omega) zF (deg x hx) (van x hx) nd rk dvd
        (dvd_prod_of_mem _ hm) (deg y hy) (van y hy)
    exact mem_of_mem_erase (hu.dvd
      (fun k h => (cov y (mem_filter.mp hy).1).2.1 k (mem_erase.mp h).2) (lines m hm) d)
  obtain ⟨m,hm,dm⟩ := big
  obtain ⟨P,hP⟩ := (show form (u m) ∣ F from dm)
  have dP: P.totalDegree ≤ 3 := by
    have nz: P ≠ 0 := fun e => nF (by rw [hP,e,mul_zero])
    have pr := (hu m (lines m hm)).1
    rw [hP,totalDegree_mul_of_isDomain (form_ne_zero pr) nz,form_deg pr] at dF
    omega
  have zm (p) (hp: p ∈ R \ m): valAt p P = 0 := by
    obtain ⟨pr,pn⟩ := mem_sdiff.mp hp
    have a := zF p pr
    rw [hP,map_mul,mul_eq_zero,hu.mem (lines m hm) (ra pr)] at a
    exact a.resolve_left pn
  have c: R \ m ⊆ (T.erase m).biUnion id := by
    intro p hp
    obtain ⟨pr,pn⟩ := mem_sdiff.mp hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (cover pr)
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => pn (e ▸ (show p ∈ t from pt)),ht⟩,pt⟩
  have sz: (T.erase m).card * 3 < (R \ m).card := by
    have := (lines m hm).le cap
    have e := card_le_card (inter_subset_left (s₁ := m) (s₂ := R))
    rw [card_erase_of_mem hm,show T.card = 6 by
      unfold T
      rw [card_erase_of_mem (mem_filter.mp hx).2,(cov x (mem_filter.mp hx).1).1],card_sdiff]
    omega
  obtain ⟨k,hk,dk⟩ := large_factor hu (fun q h => lines q (mem_erase.mp h).2)
    (sdiff_subset.trans ra) c sz dP zm
  obtain ⟨km,kt⟩ := mem_erase.mp hk
  have kl := (mem_erase.mp kt).1
  have ml := (mem_erase.mp hm).1
  have dk': form (u k) ∣ F := by rw [hP]; exact dvd_mul_of_dvd_right dk _
  refine no_common h cov sl sat (W := {k,m,l}) (by simp) (by simp [km,kl,ml]) ?_
  intro y hy t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact co _ kt dk' y hy
  · exact co _ hm dm y hy
  · exact (mem_filter.mp hy).2

theorem high_dvd (h: IsGC 7 A) (cap: Capped A 7)
    (cov: ∀ y ∈ A, IsCover A y (S y)) (hl: IsLine A l)
    (sl: l.card = 6) (sat: (users A S l).card = 7)
    (hu: Eqs A u) {x: Point} (hx: x ∈ users A S l)
    (nF: F ≠ 0) (dF: F.totalDegree = 4)
    (zF: ∀ p ∈ A \ (l ∪ users A S l), valAt p F = 0)
    (big: ∃ m ∈ (S x).erase l, 5 ≤ (m ∩ (A \ (l ∪ users A S l))).card) :
    F ∣ lp u ((S x).erase l) := by
  obtain ⟨m,hm,c⟩ := big
  have line := (cov x (mem_filter.mp hx).1).2.1 m (mem_erase.mp hm).2
  refine criterion h cap cov hl sl sat hu hx nF dF zF ⟨m,hm,?_⟩
  refine line_dvd_zeros (hu m line).1 dF.le (show 4 < _ from c) ?_
    (fun p hp => zF p (mem_inter.mp hp).2)
  intro p hp
  have a := (mem_sdiff.mp (mem_inter.mp hp).2).1
  exact (form_through ..).mp ((hu.mem line a).mpr (mem_inter.mp hp).1)

theorem high_pair (h: IsGC 7 A) (cap: Capped A 7)
    (cov: ∀ y ∈ A, IsCover A y (S y)) (hl: IsLine A l)
    (sl: l.card = 6) (sat: (users A S l).card = 7) :
    (∃ x ∈ users A S l, ∃ m ∈ (S x).erase l, 5 ≤ (m ∩ (A \ (l ∪ users A S l))).card) →
    ∃ H: Finset (Finset Point), H.card = 5 ∧ l ∈ H ∧
       (∀ x ∈ users A S l, (∃ m ∈ (S x).erase l,
          5 ≤ (m ∩ (A \ (l ∪ users A S l))).card) → H ⊆ S x) ∧
       (A \ H.biUnion id) ⊆ users A S l := by
  obtain ⟨_,F,nF,dF,zF⟩ := residual h cov hl sl sat
  obtain ⟨u,hu⟩ := eqs_exist A
  intro yes
  obtain ⟨x,hx,big⟩ := yes
  have f := high_dvd h cap cov hl sl sat hu hx nF dF zF big
  have lines (m) (hm: m ∈ (S x).erase l) := (cov x (mem_filter.mp hx).1).2.1 m (mem_erase.mp hm).2
  obtain ⟨G,sg,cg,eq,dv⟩ := hu.split lines f
  have no: l ∉ G := fun hl => notMem_erase _ _ (sg hl)
  refine ⟨insert l G,by rw [card_insert_of_notMem no,cg,dF],mem_insert_self ..,?_,?_⟩
  · intro y hy hyb
    have d := high_dvd h cap cov hl sl sat hu hy nF dF zF hyb
    refine insert_subset (mem_filter.mp hy).2 ?_
    intro m hm
    exact mem_of_mem_erase (hu.dvd
      (fun k hk => (cov y (mem_filter.mp hy).1).2.1 k (mem_erase.mp hk).2)
      (lines m (sg hm)) ((dv m hm).trans d))
  · intro y hy
    obtain ⟨ya,yn⟩ := mem_sdiff.mp hy
    by_contra yu
    have ny: y ∉ l := fun yl => yn (mem_biUnion.mpr ⟨l,mem_insert_self ..,yl⟩)
    have yg := (eq y ya).mp (zF y (mem_sdiff.mpr ⟨ya,by simp [ny,yu]⟩))
    exact yn (biUnion_subset_biUnion_of_subset_left id (subset_insert l G) yg)

end Saturated
end
end OMA.S_g_gasca_maeztu_7
end
end

section
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace Saturated
abbrev Line := Finset Point
abbrev Lines := Finset Line
variable {A l: Line} {S: Point → Lines} {x y: Point}

def high (A: Line) (S: Point → Lines) (l: Line) (x: Point): Prop :=
  ∃ m ∈ (S x).erase l, 5 ≤ (m ∩ (A \ (l ∪ users A S l))).card

def regular (S: Point → Lines) (x: Point): Prop :=
  (∀ W ⊆ S x, W.card = 5 → (W.biUnion id).card ≤ 29) ∧
  (∀ W ⊆ S x, W.card = 6 → (W.biUnion id).card ≤ 32)

theorem high_unique (h: IsGC 7 A) (cap: Capped A 7)
    (cov: ∀ y ∈ A, IsCover A y (S y)) (hl: IsLine A l)
    (sl: l.card = 6) (sat: (users A S l).card = 7)
    (hx: x ∈ users A S l) (rx: regular S x) (bx: high A S l x)
    (hy: y ∈ users A S l) (by': high A S l y): x = y := by
  obtain ⟨H,sz,_,co,_⟩ := high_pair h cap cov hl sl sat ⟨x,hx,bx⟩
  let U := A.filter fun z => H ⊆ S z
  have xu: x ∈ U := mem_filter.mpr ⟨(mem_filter.mp hx).1,co x hx bx⟩
  have yu: y ∈ U := mem_filter.mpr ⟨(mem_filter.mp hy).1,co y hy by'⟩
  by_contra xy
  have big := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  obtain ⟨E,s,c,m,e,_⟩ := fixed_union h cov (W := H) (by omega) ⟨x,xu⟩
    (by rw [sz]; unfold U at big; simp only [tri]; omega)
  have le := card_le_card s
  have xe: x ∈ A \ E.biUnion id := by rw [← e]; exact xu
  have sub := (m.off_users h cov (by omega)).2 x xe
  have n := m.2
  rcases (show E.card = 5 ∨ E.card = 6 by omega) with e | e
  · have := rx.1 E sub e
    rw [e] at n
    simp only [tri] at n
    omega
  · have := rx.2 E sub e
    rw [e] at n
    simp only [tri] at n
    omega

theorem residual_spread (h: IsGC 7 A)
    (cov: ∀ y ∈ A, IsCover A y (S y)) (hl: IsLine A l)
    (sl: l.card = 6) (sat: (users A S l).card = 7)
    (hx: x ∈ users A S l) (low: ¬ high A S l x) :
    let R := A \ (l ∪ users A S l)
    let T := (S x).erase l
    (∀ m ∈ T, 3 ≤ (m ∩ R).card ∧ (m ∩ R).card ≤ 4) ∧
    (T.filter fun m => (m ∩ R).card ≤ 3).card ≤ 1 ∧
    (T.filter fun m => m.card = 3).card ≤ 1 := by
  intro R T
  have sz: R.card = 23 := (residual h cov hl sl sat).1
  have nt: T.card = 6 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mp hx).2,(cov x (mem_filter.mp hx).1).1]
  have lo (m) (hm: m ∈ T): (m ∩ R).card ≤ 4 :=
    Nat.le_of_not_gt (fun b => low ⟨m,hm,b⟩)
  have s: R ⊆ T.biUnion fun m => m ∩ R := by
    intro p hp
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp (vanishing cov hx hp)
    exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨pm,hp⟩⟩
  have d: 23 ≤ ∑ m ∈ T, (m ∩ R).card := by
    rw [← sz]
    exact (card_le_card s).trans card_biUnion_le
  have one: (T.filter fun m => (m ∩ R).card ≤ 3).card ≤ 1 := by
    have a (m) (hm: m ∈ T) :
        (m ∩ R).card + (if (m ∩ R).card ≤ 3 then 1 else 0) ≤ 4 := by
      have := lo m hm
      split <;> omega
    have b := sum_le_sum a
    simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,nt] at b
    omega
  refine ⟨fun m hm => ⟨?_,lo m hm⟩,one,?_⟩
  · have b := sum_le_sum (s := T.erase m) (fun t ht => lo t (mem_erase.mp ht).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hm,nt] at b
    rw [← add_sum_erase _ _ hm] at d
    omega
  · refine (card_le_card ?_).trans one
    intro m hm
    obtain ⟨a,b⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨a,(card_le_card inter_subset_left).trans b.le⟩

theorem double_unique (h: IsGC 7 A) (cap: Capped A 7)
    (cov: ∀ y ∈ A, IsCover A y (S y)) (hl: IsLine A l)
    (sl: l.card = 6) (sat: (users A S l).card = 7) :
    ((users A S l).filter fun x => regular S x ∧
      2 ≤ ((S x).filter fun m => m.card = 3).card).card ≤ 1 := by
  have key (z: Point) (hz: z ∈ users A S l)
      (c: 2 ≤ ((S z).filter fun m => m.card = 3).card): high A S l z := by
    by_contra low
    have d := (residual_spread h cov hl sl sat hz low).2.2
    have e: ((S z).erase l).filter (fun m => m.card = 3) =
        (S z).filter (fun m => m.card = 3) := by
      ext m
      simp only [mem_filter,mem_erase]
      exact ⟨fun t => ⟨t.1.2,t.2⟩,fun t => ⟨⟨fun eq => by rw [eq,sl] at t; omega,t.1⟩,t.2⟩⟩
    rw [e] at d
    omega
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨xu,rx,bx⟩ := mem_filter.mp hx
  obtain ⟨yu,_,by'⟩ := mem_filter.mp hy
  exact high_unique h cap cov hl sl sat xu rx (key x xu bx) yu (key y yu by')

end Saturated
end
end OMA.S_g_gasca_maeztu_7
end
end

section

section

namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
namespace ClusterCharge

abbrev F := Finset Point
abbrev D := Finset F
variable {X: F} {R: F} {S: Point → D} {x: Point} {l: F}

structure Data (X: F) (R: F) (S: Point → D): Prop where
  gc: IsGC 7 X
  cap: ∀ l, IsLine X l → l.card ≤ 7
  three: ∀ W: D, (∀ l ∈ W, IsLine X l) → W.card = 3 → (W.biUnion id).card ≤ 20
  four: ∀ W: D, (∀ l ∈ W, IsLine X l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25
  sub: R ⊆ X
  cov: ∀ x ∈ X, IsCover X x (S x)
  core: ∀ W: D, (∀ l ∈ W, IsLine X l) → W.card = 5 → (W.biUnion id).card = 30 → R ⊆ W.biUnion id

theorem Data.not_max (h: Data X R S) {T: D} (mt: MaxUnion X T)
    (size: T.card = 3 ∨ T.card = 4): False := by
  have top := mt.2
  rcases size with e|e
  · have := h.three _ mt.1 e
    rw [e] at top
    simp only [tri] at top
    omega
  · have := h.four _ mt.1 e.le
    rw [e] at top
    simp only [tri] at top
    omega

theorem Data.lim (h: Data X R S) (l: F) (hl: IsLine X l) :
    (users X S l).card ≤
      if l.card = 7 then 11 else if l.card = 6 then 7 else if l.card = 5 then 6
      else if l.card = 4 then 3 else if l.card = 3 then 3 else 1 := by
  have c := h.cap _ hl
  by_cases a: l.card = 7
  · rw [if_pos a]
    by_contra! b
    rcases seven_caps h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl a (by omega) with
      ⟨W,_,e,m,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · exact h.not_max m (.inl e)
    · omega
    · omega
  by_cases short: l.card ≤ 2
  · have := two_cap h.gc h.cov hl short
    split_ifs <;> omega
  by_contra! big
  have ex: BinaryGrowth.Excess l.card (users X S l).card := by
    unfold BinaryGrowth.Excess
    split_ifs at big <;> omega
  obtain ⟨W,lw,m,n,_,u⟩ := short_caps h.gc h.cov hl (by omega) ex
  have lo: 5 ≤ W.card := by
    by_contra! low
    exact h.not_max m (by omega)
  by_cases f: W.card = 5
  · have a4 := h.four (W.erase l) (fun t ht => m.1 t (mem_of_mem_erase ht))
      (by rw [card_erase_of_mem lw,f])
    have a5 := m.2
    rw [f] at a5 u
    simp only [tri] at a5 u
    have v := card_union_le l ((W.erase l).biUnion id)
    change (id l ∪ _).card ≤ _ at v
    rw [← biUnion_insert,insert_erase lw] at v
    split_ifs at big <;> omega
  have f6: W.card = 6 := by omega
  rw [f6] at u
  simp only [tri] at u
  split_ifs at big <;> omega

theorem Data.lim5 (h: Data X R S) (hl: IsLine X l) (ls: l.card = 5)
    (hy: x ∈ users R S l): (users X S l).card ≤ 4 := by
  by_contra! big
  obtain ⟨W,_,m,n,e,_⟩ := short_caps h.gc h.cov hl (by omega) (by unfold BinaryGrowth.Excess; omega)
  have f: W.card = 5 := by
    by_contra no
    exact h.not_max m (by omega)
  have a := m.2
  rw [f] at a
  simp only [tri] at a
  obtain ⟨hz,b⟩ := mem_filter.mp hy
  have xx: x ∈ users X S l := mem_filter.mpr ⟨h.sub hz,b⟩
  rw [e] at xx
  exact (mem_sdiff.mp xx).2 (h.core W m.1 f (by omega) hz)

variable (h: Data X R S)
include h

theorem sub: R ⊆ X := h.sub

theorem fiveBound (hx: x ∈ R) {W: D} (ws: W ⊆ S x) (sz: W.card = 5) :
    (W.biUnion id).card ≤ 29 := by
  have cov := h.cov x (sub h hx)
  have ls: ∀ l ∈ W, IsLine X l := fun l hl => cov.2.1 l (ws hl)
  have b := union_lines_capacity h.gc (by omega: W.card ≤ 7) ls
  rw [sz] at b
  simp only [tri] at b
  by_contra! big
  have eq := h.core W ls sz (by omega) hx
  have hit := biUnion_subset_biUnion_of_subset_left id ws eq
  rw [cov.2.2] at hit
  exact notMem_erase _ _ hit

omit h in
theorem remBound {T W: D} (sw: W ⊆ T) {k: ℕ} (sm: ∀ l ∈ W, l.card ≤ k) :
    (T.biUnion id).card ≤ W.card * k + ((T \ W).biUnion id).card := by
  have c := (card_biUnion_le (s := W) (t := id)).trans (sum_le_sum sm)
  rw [sum_const, smul_eq_mul] at c
  calc
    _ = (W.biUnion id ∪ (T \ W).biUnion id).card := by
      rw [← union_biUnion, union_sdiff_of_subset sw]
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right c _)

def Special (T: D): Prop := ∃ W ⊆ T, W.card = 6 ∧ (W.biUnion id).card = 33

theorem sixBound (hx: x ∈ R) {W: D} (ws: W ⊆ S x)
    (sz: W.card = 6) (big: (W.biUnion id).card = 33) :
    (∀ l ∈ W, 4 ≤ l.card) ∧ (W.filter fun l => l.card = 4).card ≤ 2 := by
  constructor
  · intro l hl
    have m := fiveBound h hx ((erase_subset l W).trans ws) (by rw [card_erase_of_mem hl,sz])
    have b := card_union_le l ((W.erase l).biUnion id)
    have e: (W.biUnion id).card = (l ∪ (W.erase l).biUnion id).card := by
      change _ = (id l ∪ (W.erase l).biUnion id).card
      rw [← biUnion_insert,insert_erase hl]
    omega
  · by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
    have st := ts.trans (filter_subset _ W)
    have a := remBound st (k := 4) (fun l hl => le_of_eq (mem_filter.mp (ts hl)).2)
    have b := h.three (W \ T) (fun l hl => (h.cov x (sub h hx)).2.1 l (ws (mem_sdiff.mp hl).1))
      (by rw [card_sdiff_of_subset st,sz,tc])
    omega

theorem smallThree (hl: IsLine X l) (sz: l.card = 3) :
    (users R S l).card ≤ 1 := by
  by_contra! many
  have su: users R S l ⊆ users X S l :=
    fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have b := card_le_card su
  obtain ⟨W,lw,m,n,e,_⟩ := short_caps h.gc h.cov hl (by omega) (by unfold BinaryGrowth.Excess; omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (users R S l).card by omega)
  have yy := su hy
  rw [e] at yy
  have w6: W.card = 6 := by omega
  have sw := (m.off_users h.gc h.cov (by omega)).2 y yy
  have big := m.2
  rw [w6] at big
  simp only [tri] at big
  have lo := (sixBound h (mem_filter.mp hy).1 sw w6 (by omega)).1 l lw
  omega

theorem regular (hx: x ∈ R) (reg: ¬ Special (S x)) (hl: l ∈ S x) :
    3 ≤ l.card ∧ (l.card = 4 → (users R S l).card ≤ 2) := by
  obtain ⟨c,line,co⟩ := h.cov x (sub h hx)
  constructor
  · have w := card_erase_of_mem hl
    have cap := union_lines_capacity h.gc (W := (S x).erase l) (by omega)
      (fun m hm => line m (mem_erase.mp hm).2)
    rw [w,c] at cap
    simp only [tri] at cap
    have e: l ∪ ((S x).erase l).biUnion id = X.erase x := by
      change id l ∪ ((S x).erase l).biUnion id = _
      rw [← biUnion_insert,insert_erase hl,co]
    have b := card_union_le l (((S x).erase l).biUnion id)
    rw [e,card_erase_of_mem (sub h hx),h.gc.1] at b
    by_contra! low
    exact reg ⟨_,erase_subset l (S x),by omega,by omega⟩
  · intro sz
    by_contra! many
    have su: users R S l ⊆ users X S l :=
      fun _ hy => mem_filter.mpr ⟨sub h (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have b := card_le_card su
    obtain ⟨W,_,m,n,e,_⟩ := short_caps h.gc h.cov (line l hl) (by omega) (by unfold BinaryGrowth.Excess; omega)
    have xx: x ∈ users X S l := mem_filter.mpr ⟨sub h hx,hl⟩
    rw [e] at xx
    have sw := (m.off_users h.gc h.cov (by omega)).2 x xx
    have big := m.2
    by_cases w: W.card = 5
    · have := fiveBound h hx sw w
      rw [w] at big
      simp only [tri] at big
      omega
    have w6: W.card = 6 := by omega
    rw [w6] at big
    simp only [tri] at big
    exact reg ⟨_,sw,w6,by omega⟩

end ClusterCharge
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
def hit (k: ℕ) (l: F) := if l.card = k then 1 else 0
theorem hits (T: D) (k: ℕ) :
    ∑ l ∈ T, hit k l = (T.filter fun l => l.card = k).card := by
  simp only [hit,card_filter]

def weight (l: F) := 2 * hit 3 l + 7 * hit 4 l + 13 * hit 5 l + 20 * hit 6 l + 28 * hit 7 l
end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l: F} {R: F} {W: D} {S: Point → D} {x: Point}

theorem saturated_dvd {n d: ℕ} {P Q: Curve}
    (nz: P ≠ 0) (small: P.totalDegree + d ≤ n)
    (van: ∀ p ∈ Z, valAt p P = 0)
    (size: finrank ℝ (I Z n) = tri d)
    (degree: Q.totalDegree ≤ n) (vq: ∀ p ∈ Z, valAt p Q = 0) :
    P ∣ Q := by
  let f: DSpace d →ₗ[ℝ] ↥(I Z n) :=
    LinearMap.codRestrict _ ((mulBy P d).codRestrict (DSpace n) fun w =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add_left (deg_mem w) _).trans small))) (fun w =>
        mem_I.mpr fun p hp => by
          change valAt p (P * w.val) = 0
          rw [map_mul,van p hp,zero_mul])
  have inj: Function.Injective f := fun a b e => mulBy_inj nz d
    (congrArg (fun w: ↥(I Z n) => w.val.val) e)
  have dim: finrank ℝ (DSpace d) = finrank ℝ (I Z n) :=
    (dim_space d).trans size.symm
  let q: DSpace n := ⟨Q,(mem_restrictTotalDegree _ _ _).mpr degree⟩
  let z: ↥(I Z n) := ⟨q,mem_I.mpr vq⟩
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨w.val,(congrArg (fun w: ↥(I Z n) => w.val.val) hw).symm⟩

theorem remove_from_max (gc: IsGC 7 X) (cov: ∀ y ∈ X, IsCover X y (S y))
    (mw: MaxUnion X W) (w: W.card = 6) (lw: l ∈ W) :
    X \ (l ∪ users X S l) ⊆ (W.erase l).biUnion id := by
  obtain ⟨_,use⟩ := mw.off_users gc cov (by omega)
  intro y hy
  obtain ⟨yx,no⟩ := mem_sdiff.mp hy
  have yw: y ∈ W.biUnion id := by
    by_contra out
    exact no (mem_union_right _ (mem_filter.mpr ⟨yx,use y (mem_sdiff.mpr ⟨yx,out⟩) lw⟩))
  obtain ⟨r,hr,yr⟩ := mem_biUnion.mp yw
  have ne: r ≠ l := fun eq => no (mem_union_left _ (eq ▸ (show y ∈ r from yr)))
  exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨ne,hr⟩,yr⟩

theorem nonuser_card (gc: IsGC 7 X) (cov: ∀ y ∈ X, IsCover X y (S y))
    (hl: IsLine X l) :
    (X \ (l ∪ users X S l)).card + l.card + (users X S l).card = 36 := by
  have dis: Disjoint l (users X S l) := by
    apply disjoint_left.mpr
    intro y yl yu
    obtain ⟨yx,ly⟩ := mem_filter.mp yu
    have mem: y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,ly,yl⟩
    rw [(cov y yx).2.2] at mem
    exact notMem_erase _ _ mem
  have sub: l ∪ users X S l ⊆ X := union_subset hl.sub (filter_subset _ _)
  have n := card_le_card sub
  rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, gc.1]
  rw [card_union_of_disjoint dis, gc.1] at n
  omega

theorem eleven_cubic (gc: IsGC 7 X) (cap: Capped X 7)
    (cov: ∀ y ∈ X, IsCover X y (S y))
    (hl: IsLine X l) (ls: l.card = 7) (us: (users X S l).card = 11) :
    ∃ P: Curve, P.totalDegree = 3 ∧
      (∀ p ∈ X \ (l ∪ users X S l), valAt p P = 0) ∧
      ∀ Q: Curve, Q.totalDegree ≤ 5 →
        (∀ p ∈ X \ (l ∪ users X S l), valAt p Q = 0) → P ∣ Q := by
  let Z := X \ (l ∪ users X S l)
  have z: Z.card = 18 := by
    have n := nonuser_card gc cov hl
    unfold Z
    omega
  rcases seven_caps gc cap cov hl ls (by omega) with
    ⟨_,_,_,_,_,bad⟩ | ⟨_,c,_,q⟩ | ⟨bad,_⟩
  · omega
  · have pos: 0 < finrank ℝ (I Z 3) := by unfold Z; omega
    have: Nontrivial ↥(I Z 3) := finrank_pos_iff.mp pos
    obtain ⟨p,ne⟩ := exists_ne (0: I Z 3)
    let P: Curve := p.val.val
    have nz: P ≠ 0 := fun eq => ne (Subtype.ext (Subtype.ext eq))
    have van: ∀ y ∈ Z, valAt y P = 0 := mem_I.mp p.property
    have d: P.totalDegree = 3 := by
      have lo: P.totalDegree ≤ 3 := deg_mem p.val
      by_contra bad
      have a := curve_capacity gc (d := 2) (by decide) nz (by omega)
      have sub: Z ⊆ X.filter (fun y => valAt y P = 0) :=
        fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,van y hy⟩
      have b := card_le_card sub
      omega
    exact ⟨P,d,van,fun _ deg vq => saturated_dvd (d := 2) nz (by omega) van q deg vq⟩
  · omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l: F} {R: F} {W V T: D} {S: Point → D} {x: Point}

def Witness (_X: F) (R: F) (S: Point → D) (l: F) (W: D): Prop :=
  l ∈ W ∧ W.card = 6 ∧ (W.biUnion id).card = 33 ∧ ∃ x ∈ R, W ⊆ S x

def CommonCubic (X: F) (S: Point → D) (l: F) (P: Curve): Prop :=
  P.totalDegree = 3 ∧ ∀ Q: Curve, Q.totalDegree ≤ 5 →
    (∀ p ∈ X \ (l ∪ users X S l), valAt p Q = 0) → P ∣ Q

theorem Witness.maximal (hw: Witness X R S l W) (h: Data X R S): MaxUnion X W := by
  obtain ⟨_,w,c,x,hx,ws⟩ := hw
  exact ⟨fun t ht => (h.cov x (sub h hx)).2.1 t (ws ht),by rw [c,w]; decide⟩

theorem CommonCubic.factor {P: Curve} (hp: CommonCubic X S l P)
    (gc: IsGC 7 X) (cov: ∀ y ∈ X, IsCover X y (S y))
    {u: F → Equation} (hu: Eqs X u)
    (mw: MaxUnion X W) (w: W.card = 6) (lw: l ∈ W) :
    P ∣ lp u (W.erase l) := by
  have lines: ∀ t ∈ W.erase l, IsLine X t := fun t ht => mw.1 t (mem_of_mem_erase ht)
  apply hp.2
  · have p := partner_product (D := W.erase l) (u := u)
      (fun t ht => (hu t (lines t ht)).1)
    exact p.le.trans (by rw [card_erase_of_mem lw,w])
  intro y hy
  exact (hu.zero lines (mem_sdiff.mp hy).1).mpr (remove_from_max gc cov mw w lw hy)

theorem CommonCubic.four {P: Curve} (hp: CommonCubic X S l P)
    (gc: IsGC 7 X) (cov: ∀ y ∈ X, IsCover X y (S y))
    (mw: MaxUnion X W) (w: W.card = 6) (lw: l ∈ W) :
    ∃ G ⊆ W.erase l, G.card = 3 ∧
       (∀ p ∈ X, valAt p P = 0 ↔ p ∈ G.biUnion id) ∧
       ∀ V, MaxUnion X V → V.card = 6 → l ∈ V → insert l G ⊆ V := by
  obtain ⟨u,hu⟩ := eqs_exist X
  have lines: ∀ t ∈ W.erase l, IsLine X t := fun t ht => mw.1 t (mem_of_mem_erase ht)
  obtain ⟨G,gs,g,on,dvd⟩ := hu.split lines (hp.factor gc cov hu mw w lw)
  refine ⟨G,gs,g.trans hp.1,on,?_⟩
  intro V mv v lv
  have lines': ∀ t ∈ V.erase l, IsLine X t := fun t ht => mv.1 t (mem_of_mem_erase ht)
  refine insert_subset_iff.mpr ⟨lv,?_⟩
  intro t ht
  exact mem_of_mem_erase (hu.dvd lines' (lines t (gs ht))
    ((dvd t ht).trans (hp.factor gc cov hu mv v lv)))

theorem four_users (h: Data X R S) (hx: x ∈ R)
    (ts: T ⊆ S x) (tc: T.card = 4) :
    (X.filter fun y => T ⊆ S y).card ≤ 3 := by
  let A := X.filter fun y => T ⊆ S y
  have xa: x ∈ A := mem_filter.mpr ⟨sub h hx,ts⟩
  change A.card ≤ 3
  by_contra! big
  have bound: tri (7-T.card) < A.card + 2*(7-T.card)+1 := by
    rw [tc]; simp only [tri]; omega
  obtain ⟨E,te,lim,me,eq,_⟩ := fixed_union h.gc h.cov (by omega: T.card ≤ 6)
    ⟨x,xa⟩ bound
  have lo := card_le_card te
  have ct := me.2
  by_cases four: E.card = 4
  · have b := h.four E me.1 four.le
    rw [four] at ct
    simp only [tri] at ct
    omega
  have five: E.card = 5 := by omega
  have bx := (me.off_users h.gc h.cov (by omega)).2 x (eq ▸ xa)
  have lim5 := fiveBound h hx bx five
  rw [five] at ct
  simp only [tri] at ct
  omega

theorem fixed_three (h: Data X R S) (hw: Witness X R S l W)
    (tw: T ⊆ W) (tc: T.card = 4) :
    X \ W.biUnion id = X.filter fun y => T ⊆ S y := by
  have mw := hw.maximal h
  obtain ⟨_,w,_,x,hx,ws⟩ := hw
  obtain ⟨c,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [w] at c
  exact eq_of_subset_of_card_le (fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp hy).1, tw.trans (use y hy)⟩)
    ((four_users h hx (tw.trans ws) tc).trans c.ge)

theorem four_private_lower (h: Data X R S) (hw: Witness X R S l W)
    {m: F} (hm: m ∈ W): 4 ≤ (m \ (W.erase m).biUnion id).card := by
  obtain ⟨_,w,c,x,hx,ws⟩ := hw
  have lim := fiveBound h hx ((erase_subset m W).trans ws)
    (by rw [card_erase_of_mem hm,w])
  have e: m ∪ (W.erase m).biUnion id = W.biUnion id := by
    change id m ∪ (W.erase m).biUnion id = W.biUnion id
    rw [← biUnion_insert,insert_erase hm]
  have eq := card_union_add_card_inter m ((W.erase m).biUnion id)
  rw [e] at eq
  rw [card_sdiff,inter_comm]
  omega

theorem four_common_equal (h: Data X R S) (hw: Witness X R S l W)
    (hv: Witness X R S l V) (tw: T ⊆ W) (tv: T ⊆ V) (tc: T.card = 4): W = V := by
  have mw := hw.maximal h
  have mv := hv.maximal h
  have eq := (fixed_three h hw tw tc).trans (fixed_three h hv tv tc).symm
  refine eq_of_subset_of_card_le ?_ (le_of_eq (hv.2.1.trans hw.2.1.symm))
  intro m hm
  by_contra no
  let P := m \ (W.erase m).biUnion id
  have lower: 4 ≤ P.card := four_private_lower h hw hm
  have inc: P ⊆ (V \ T).biUnion fun t => m ∩ t := by
    intro y hy
    obtain ⟨ym,out⟩ := mem_sdiff.mp hy
    have yv: y ∈ V.biUnion id := by
      by_contra yo
      have a: y ∈ X \ V.biUnion id := mem_sdiff.mpr ⟨(mw.1 m hm).sub ym,yo⟩
      rw [← eq] at a
      exact (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨m,hm,ym⟩)
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yv
    have ne: t ≠ m := fun e => no (e ▸ ht)
    have nt: t ∉ T := fun tt => out (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,tw tt⟩,yt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,nt⟩,mem_inter.mpr ⟨ym,yt⟩⟩
  have one (t) (ht: t ∈ V \ T): (m ∩ t).card ≤ 1 :=
    (mw.1 m hm).overlap (mv.1 t (mem_sdiff.mp ht).1) (fun e => no (e.symm ▸ (mem_sdiff.mp ht).1))
  have upper := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum one))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset tv,hv.2.1,tc] at upper
  omega

theorem CommonCubic.unique {P: Curve} (hp: CommonCubic X S l P)
    (h: Data X R S) (hw: Witness X R S l W) (hv: Witness X R S l V): W = V := by
  obtain ⟨G,gs,g,_,shared⟩ := hp.four h.gc h.cov (hw.maximal h) hw.2.1 hw.1
  exact four_common_equal h hw hv (shared W (hw.maximal h) hw.2.1 hw.1)
    (shared V (hv.maximal h) hv.2.1 hv.1)
    (by rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g])

theorem eleven_unique (h: Data X R S) (ls: l.card = 7) (us: (users X S l).card = 11)
    (hw: Witness X R S l W) (hv: Witness X R S l V): W = V := by
  have cap: Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  obtain ⟨P,deg,_,fac⟩ := eleven_cubic h.gc cap h.cov ((hw.maximal h).1 l hw.1) ls us
  exact CommonCubic.unique (P := P) ⟨deg,fac⟩ h hw hv

theorem CommonCubic.tight {P: Curve} (hp: CommonCubic X S l P)
    (h: Data X R S) (hw: Witness X R S l W) (ls: l.card = 7)
    (enough: 18 ≤ (X.filter fun p => p ∉ l ∧ valAt p P = 0).card) :
    ∃ T ⊆ W, l ∈ T ∧ T.card = 4 ∧ (T.biUnion id).card = 25 ∧
      (∀ V, MaxUnion X V → V.card = 6 → l ∈ V → T ⊆ V) := by
  have mw := hw.maximal h
  obtain ⟨G,gs,g,on,shared⟩ := hp.four h.gc h.cov mw hw.2.1 hw.1
  let T := insert l G
  have tw := shared W mw hw.2.1 hw.1
  have tc: T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g]
  refine ⟨T,tw,mem_insert_self ..,tc,?_,shared⟩
  have hi := h.four T (fun t ht => mw.1 t (tw ht)) tc.le
  let B := X.filter fun p => p ∉ l ∧ valAt p P = 0
  have dis: Disjoint l B := disjoint_left.mpr fun _ hl hb => (mem_filter.mp hb).2.1 hl
  have inc: l ∪ B ⊆ T.biUnion id := by
    unfold T
    rw [biUnion_insert,id_eq]
    exact union_subset_union (Subset.rfl) (fun p hp =>
      (on p (mem_filter.mp hp).1).mp (mem_filter.mp hp).2.2)
  have low := card_le_card inc
  rw [card_union_of_disjoint dis,ls] at low
  change 18 ≤ B.card at enough
  omega

theorem tight_private (h: Data X R S) (hw: Witness X R S l W)
    (tw: T ⊆ W) (tc: T.card = 4) (tu: (T.biUnion id).card = 25) :
    (W \ T).card = 2 ∧ ∀ m ∈ W \ T,
      (m \ (W.erase m).biUnion id).card = 4 ∧ (m \ T.biUnion id).card = 4 := by
  refine ⟨by rw [card_sdiff_of_subset tw,hw.2.1,tc],?_⟩
  intro m hm
  obtain ⟨mw,mt⟩ := mem_sdiff.mp hm
  have mw': T ⊆ W.erase m := fun a ha =>
    mem_erase.mpr ⟨fun e => mt (e ▸ ha),tw ha⟩
  have lo := four_private_lower h hw mw
  have sub: m \ (W.erase m).biUnion id ⊆ m \ T.biUnion id :=
    sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left id mw')
  have mid := card_le_card sub
  obtain ⟨_,_,_,x,hx,ws⟩ := hw
  have top := fiveBound h hx ((insert_subset_iff.mpr ⟨mw,tw⟩).trans ws: insert m T ⊆ S x)
    (by rw [card_insert_of_notMem mt,tc])
  rw [biUnion_insert,id_eq] at top
  have eq := card_union_add_card_inter m (T.biUnion id)
  have upper: (m \ T.biUnion id).card ≤ 4 := by rw [card_sdiff,inter_comm]; omega
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset MvPolynomial

theorem residual_dep_count {A: Finset Point} (h: IsGC 7 A) {S: Point → Finset (Finset Point)}
    (cov: ∀ y ∈ A, IsCover A y (S y)) {W: Finset (Finset Point)} {d: ℕ}
    (size: W.card + d = 7) (non: (A.filter fun x => W ⊆ S x).Nonempty) :
    let U := A.filter fun x => W ⊆ S x
    let Z := W.biUnion id
    let D := A \ (Z ∪ U)
    (∀ y ∈ D, ¬ CanSep d D y) ∧ Z.card + U.card + D.card = 36 := by
  let U := A.filter fun x => W ⊆ S x
  let Z := W.biUnion id
  let D := A \ (Z ∪ U)
  obtain ⟨x₀,hx₀⟩ := non
  have ua {x} (hx: x ∈ U): x ∈ A := (mem_filter.mp hx).1
  have common (x) (hx: x ∈ U): W ⊆ S x := (mem_filter.mp hx).2
  have lines (t) (ht: t ∈ W): IsLine A t := (cov x₀ (ua hx₀)).2.1 t (common x₀ hx₀ ht)
  have nonempty (t) (ht: t ∈ W): IsLine A t ∧ t.Nonempty := ⟨lines t ht,card_pos.mp (by
    have := IsCover.line_lower h (ua hx₀) (cov x₀ (ua hx₀)) (common x₀ hx₀ ht); omega)⟩
  have ZA: Z ⊆ A := by
    intro y hy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hy
    exact (lines t ht).sub yt
  have away {x} (hx: x ∈ U): x ∉ Z := by
    intro m
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
    have a: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,common x hx ht,xt⟩
    rw [(cov x (ua hx)).2.2] at a
    exact notMem_erase _ _ a
  have ed: 7 - W.card = d := by omega
  have ea: ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have us (x) (hx: x ∈ U): CanSep d (A \ Z) x :=
    ⟨_,ed ▸ rest_separates (ua hx) (cov x (ua hx)) (common x hx) (fun t ht => (hu t ht).2)⟩
  have DY: D ⊆ A \ Z := fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun z => (mem_sdiff.mp hy).2 (mem_union_left _ z)⟩
  have dep: ∀ y ∈ D, ¬ CanSep d D y := by
    intro y hy sep
    have rest (z) (hz: z ∈ A \ Z) (nd: z ∉ D): CanSep d (A \ Z) z := by
      refine us z ?_
      by_contra nu
      exact nd (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hz).2 nu⟩)
    have s := canSep_of_rest (DY hy) rest sep
    have ya := (mem_sdiff.mp hy).1
    have use := uses_of_separator h (cov y ya) (by omega) nonempty (DY hy) (by rw [ed]; exact s)
    exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨ya,use⟩))
  have count: Z.card + U.card + D.card = 36 := by
    have dis: Disjoint Z U := disjoint_left.mpr fun y a b => away b a
    have a := card_sdiff_add_card_inter A (Z ∪ U)
    rw [inter_eq_right.mpr (union_subset ZA (fun y hy => ua hy)),card_union_of_disjoint dis,h.1] at a
    change D.card + _ = 36 at a
    omega
  exact ⟨dep,count⟩

theorem dep_remove_line {A D l: Finset Point} {d: ℕ}
    (sub: D ⊆ A) (hl: IsLine A l) (dep: ∀ y ∈ D, ¬ CanSep (d+1) D y) :
    ∀ y ∈ D \ l, ¬ CanSep d (D \ l) y := by
  obtain ⟨u,_,rfl⟩ := hl
  intro y hy sep
  obtain ⟨yd,off⟩ := mem_sdiff.mp hy
  apply dep y yd
  obtain ⟨G,a,b,c⟩ := sep
  refine ⟨G * form u, (totalDegree_mul ..).trans (Nat.add_le_add a (form_degree u)),?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero b fun e => off (mem_filter.mpr ⟨sub yd,(form_through _ _).mp e⟩)
  intro z hz ne
  rw [map_mul,mul_eq_zero]
  by_cases h: through u z
  · exact Or.inr ((form_through _ _).mpr h)
  exact Or.inl (c z (mem_sdiff.mpr ⟨hz,fun e => h (mem_filter.mp e).2⟩) ne)

theorem dependent_nine {A D: Finset Point} (sub: D ⊆ A)
    (non: D.Nonempty) (small: D.card ≤ 9) (dep: ∀ y ∈ D, ¬ CanSep 4 D y) :
    ∃ l, IsLine A l ∧ D ⊆ l := by
  have few: ∀ E ⊆ D, (∀ y ∈ E, CanSep 4 E y) → E.card ≤ 2*4 := by
    intro E s se
    by_contra! h
    have eq: E = D := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨y,hy⟩ := non
    exact dep y hy (se y hy)
  obtain ⟨u,p,on,_⟩ := collinear_of_dependent non dep few
  exact ⟨lineSet A u,⟨u,p,rfl⟩,fun y hy => mem_filter.mpr ⟨sub hy,on y hy⟩⟩

theorem dep_seven {A D: Finset Point} (sub: D ⊆ A)
    (non: D.Nonempty) (small: D.card ≤ 7) (dep: ∀ y ∈ D, ¬ CanSep 3 D y) :
    ∃ l, IsLine A l ∧ D ⊆ l := by
  have few: ∀ E ⊆ D, (∀ y ∈ E, CanSep 3 E y) → E.card ≤ 2*3 := by
    intro E s se
    by_contra! h
    have eq: E = D := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨y,hy⟩ := non
    exact dep y hy (se y hy)
  obtain ⟨u,p,on,_⟩ := collinear_of_dependent non dep few
  exact ⟨lineSet A u,⟨u,p,rfl⟩,fun y hy => mem_filter.mpr ⟨sub hy,on y hy⟩⟩

theorem rich_member {B: Finset Point} {T: Finset (Finset Point)}
    (ne: 0 < T.card) (cover: B ⊆ T.biUnion id) :
    ∃ m ∈ T, B.card ≤ T.card * (B ∩ m).card := by
  obtain ⟨m,hm,best⟩ := exists_max_image T (fun l => (B ∩ l).card) (card_pos.mp ne)
  refine ⟨m,hm,le_trans ?_ (card_biUnion_le_card_mul T (fun l => B ∩ l) (B ∩ m).card best)⟩
  apply card_le_card
  intro y hy
  obtain ⟨l,hl,yl⟩ := mem_biUnion.mp (cover hy)
  exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨hy,yl⟩⟩
namespace ClusterCharge
variable {X: F} {R: F} {S: Point → D}
theorem ten_pair_exclusion (h: Data X R S) {P: D}
    (two: P.card = 2) (big: 13 ≤ (P.biUnion id).card)
    (ten: (X.filter fun x => P ⊆ S x).card = 10)
   : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X.filter fun x => P ⊆ S x).card by omega)
  obtain ⟨xa,sub⟩ := mem_filter.mp hx
  let W := S x
  obtain ⟨seven,maxi,covered⟩ := h.cov x xa
  change W.card = 7 at seven
  change W.biUnion id = _ at covered
  let U := X.filter fun x => P ⊆ S x
  let Z := P.biUnion id
  let B := X \ (Z ∪ U)
  have bs: B ⊆ X := sdiff_subset
  change U.card = 10 at ten
  obtain ⟨dep,count⟩ := residual_dep_count h.gc h.cov
    (W := P) (d := 5) (by omega) (card_pos.mp (by change 0 < U.card; omega))
  change Z.card + U.card + B.card = 36 at count
  change 13 ≤ Z.card at big
  have lines: ∀ l ∈ P, IsLine X l := fun l hl => maxi l (sub hl)
  have cover: B ⊆ (W \ P).biUnion id := by
    intro y hy
    obtain ⟨yx,notin⟩ := mem_sdiff.mp hy
    have yw: y ∈ W.biUnion id := by
      rw [covered]
      exact mem_erase.mpr ⟨fun e => notin (mem_union_right _ (e.symm ▸ hx)),yx⟩
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp yw
    exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun lp =>
      notin (mem_union_left _ (mem_biUnion.mpr ⟨l,lp,yl⟩))⟩,yl⟩
  have wc: (W \ P).card = 5 := by rw [card_sdiff_of_subset sub,seven,two]
  have sparse (m: F) (ml: IsLine X m): 10 ≤ (B \ m).card := by
    by_contra! small
    have final (n: F) (nl: IsLine X n) (inc: B \ m ⊆ n): False := by
      have lns: ∀ a ∈ insert n (insert m P), IsLine X a := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact nl
        rcases mem_insert.mp ha with rfl | ha
        · exact ml
        exact lines a ha
      have sz := card_insert_le n (insert m P)
      have := card_insert_le m P
      have limit := h.four _ lns (by omega)
      have ij: Z ∪ B ⊆ (insert n (insert m P)).biUnion id := by
        rw [biUnion_insert,biUnion_insert]
        refine union_subset (subset_union_right.trans subset_union_right) ?_
        intro x hx
        by_cases t: x ∈ m
        · exact mem_union_right _ (mem_union_left _ t)
        exact mem_union_left _ (inc (mem_sdiff.mpr ⟨hx,t⟩))
      have dis: Disjoint Z B := disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp hy).2 (mem_union_left _ hx)
      have lower := card_le_card ij
      rw [card_union_of_disjoint dis] at lower
      omega
    rcases (B \ m).eq_empty_or_nonempty with e | non
    · exact final m ml (by rw [e]; exact empty_subset _)
    obtain ⟨n,nl,inc⟩ := dependent_nine (sdiff_subset.trans bs) non (by omega)
      (dep_remove_line (d:=4) bs ml dep)
    exact final n nl inc
  have lim (m: F) (ml: IsLine X m): (B ∩ m).card ≤ 3 := by
    have sp := sparse m ml
    have := card_sdiff_add_card_inter B m
    omega
  obtain ⟨m,hm,lo⟩ := rich_member (by omega: 0 < (W \ P).card) cover
  have ml := maxi m (mem_sdiff.mp hm).1
  rw [wc] at lo
  have cut := card_sdiff_add_card_inter B m
  have mn := sparse m ml
  have ub := lim m ml
  have eq: B.card = 13 := by omega
  have cover': B \ m ⊆ ((W \ P).erase m).biUnion id := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (cover (mem_sdiff.mp hx).1)
    exact mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ xl),hl⟩,xl⟩
  have wc': ((W \ P).erase m).card = 4 := by rw [card_erase_of_mem hm,wc]
  obtain ⟨n,hn,lo'⟩ := rich_member (by omega: 0 < ((W \ P).erase m).card) cover'
  rw [wc'] at lo'
  have nl := maxi n (mem_sdiff.mp (mem_erase.mp hn).2).1
  have le := (card_le_card (show (B \ m) ∩ n ⊆ B ∩ n from subset_inter (inter_subset_left.trans sdiff_subset) inter_subset_right)).trans (lim n nl)
  have cut' := card_sdiff_add_card_inter (B \ m) n
  have dp := dep_remove_line (d:=3) (sdiff_subset.trans bs) nl (dep_remove_line (d:=4) bs ml dep)
  obtain ⟨l,hl,cl⟩ := dep_seven (sdiff_subset.trans (sdiff_subset.trans bs))
    (card_pos.mp (by omega)) (by omega) dp
  have := (card_le_card (subset_inter (sdiff_subset.trans sdiff_subset) cl)).trans (lim l hl)
  omega

theorem no_common_ten (h: Data X R S) {l: F} (hl: IsLine X l)
    (lc: l.card = 7) (u: (users X S l).card = 10)
    (common: ∃ n ≠ l, ∀ x ∈ users X S l, n ∈ S x): False := by
  obtain ⟨n,ne,co⟩ := common
  have inc: users X S l ⊆ users X S n := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,co x hx⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (users X S l).card by omega)
  have nl := (h.cov x (mem_filter.mp hx).1).2.1 n (co x hx)
  have many := card_le_card inc
  have lim := h.lim n nl
  have nc: n.card = 7 := by split_ifs at lim <;> omega
  have big: 13 ≤ (({n,l}: D).biUnion id).card := by
    simp only [biUnion_insert,singleton_biUnion,id]
    have o := nl.overlap hl ne
    have := card_union_add_card_inter n l
    omega
  have eq: (X.filter fun x => ({n,l}: D) ⊆ S x) = users X S l := by
    ext y
    simp only [mem_filter,users,insert_subset_iff,singleton_subset_iff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,co y (mem_filter.mpr a),a.2⟩⟩
  exact ten_pair_exclusion h (by simp [ne]) big (by rw [eq,u])

end ClusterCharge
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l: F} {R: F} {S: Point → D}

theorem quartic_relation {P Q: Curve} (np: P ≠ 0) (nq: Q ≠ 0)
    (dp: P.totalDegree ≤ 4) (dq: Q.totalDegree ≤ 4)
    (vp: ∀ y ∈ Z, valAt y P = 0) (vq: ∀ y ∈ Z, valAt y Q = 0)
    (rk: finrank ℝ (I Z 5) ≤ 5) :
    ∃ a b: Curve, a ≠ 0 ∧ b ≠ 0 ∧ a.totalDegree ≤ 1 ∧ b.totalDegree ≤ 1 ∧
      P * a = Q * b := by
  let m: DSpace 1 × DSpace 1 →ₗ[ℝ] Curve :=
    (mulBy P 1).comp (LinearMap.fst ..) - (mulBy Q 1).comp (LinearMap.snd ..)
  let f: DSpace 1 × DSpace 1 →ₗ[ℝ] ↥(I Z 5) :=
    LinearMap.codRestrict _ (m.codRestrict (DSpace 5) fun w =>
      (mem_restrictTotalDegree _ _ _).mpr (show (P * w.1.val - Q * w.2.val).totalDegree ≤ 5 from
        (totalDegree_sub _ _).trans (max_le
          ((totalDegree_mul _ _).trans (Nat.add_le_add dp (deg_mem w.1)))
          ((totalDegree_mul _ _).trans (Nat.add_le_add dq (deg_mem w.2)))))) (fun w =>
        mem_I.mpr fun y hy => by
          change valAt y (P * w.1.val - Q * w.2.val) = 0
          rw [map_sub,map_mul,map_mul,vp y hy,vq y hy,zero_mul,zero_mul,sub_zero])
  have ni: ¬ Function.Injective f := by
    intro inj
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod,dim_space] at dim
    omega
  rw [injective_iff_map_eq_zero f] at ni
  push Not at ni
  obtain ⟨w,hw,nw⟩ := ni
  have rel: P * w.1.val - Q * w.2.val = 0 :=
    congrArg (fun z: ↥(I Z 5) => z.val.val) hw
  rw [sub_eq_zero] at rel
  refine ⟨w.1.val,w.2.val,?_,?_,deg_mem w.1,deg_mem w.2,rel⟩
  · intro z
    rw [z,mul_zero] at rel
    exact nw (Prod.ext (Subtype.ext z) (Subtype.ext ((mul_eq_zero.mp rel.symm).resolve_left nq)))
  · intro z
    rw [z,mul_zero] at rel
    exact nw (Prod.ext (Subtype.ext ((mul_eq_zero.mp rel).resolve_left np)) (Subtype.ext z))

theorem degree_four (rk: finrank ℝ (I Z 3) = 0)
    (p: ↥(I Z 4)) (np: p ≠ 0): p.val.val.totalDegree = 4 := by
  have d := deg_mem p.val
  by_contra n
  let q: DSpace 3 := ⟨p.val.val,(mem_restrictTotalDegree _ _ _).mpr (by omega)⟩
  let t: ↥(I Z 3) := ⟨q,mem_I.mpr (mem_I.mp p.property)⟩
  have nt: t ≠ 0 := fun h =>
    np (Subtype.ext (Subtype.ext (congrArg (fun z: ↥(I Z 3) => z.val.val) h)))
  have pos: 0 < finrank ℝ (I Z 3) := finrank_pos_iff.mpr ⟨t,0,nt⟩
  omega

theorem quartic_pair (gc: IsGC 7 X)
    (zero: finrank ℝ (I Z 3) = 0) (two: finrank ℝ (I Z 4) = 2) :
    ∃ P Q: Curve, ∃ x: Point, P ≠ 0 ∧ Q ≠ 0 ∧
      P.totalDegree = 4 ∧ Q.totalDegree = 4 ∧
      (∀ y ∈ Z, valAt y P = 0) ∧ (∀ y ∈ Z, valAt y Q = 0) ∧
      valAt x P ≠ 0 ∧ valAt x Q = 0 := by
  have: Nontrivial ↥(I Z 4) := finrank_pos_iff.mp (by omega: 0 < finrank ℝ (I Z 4))
  obtain ⟨p,np⟩ := exists_ne (0: I Z 4)
  have dp := degree_four zero p np
  have n: p.val.val ≠ 0 := fun e => np (Subtype.ext (Subtype.ext e))
  have some: ∃ x ∈ X, valAt x p.val.val ≠ 0 := by
    by_contra! vanish
    exact n (vanishing_zero gc p.val.val (by omega) vanish)
  obtain ⟨x,_,px⟩ := some
  let ev: ↥(I Z 4) →ₗ[ℝ] ℝ := (valAt x).toLinearMap.comp
    ((DSpace 4).subtype.comp (I Z 4).subtype)
  have ni: ¬ Function.Injective ev := by
    intro he
    have dim := LinearMap.finrank_le_finrank_of_injective he
    rw [Module.finrank_self] at dim
    omega
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨r,s,eq,diff⟩ := ni
  let q := r - s
  have nq: q ≠ 0 := sub_ne_zero.mpr diff
  have hq: ev q = 0 := by
    change valAt x (r.val.val - s.val.val) = 0
    rw [map_sub,sub_eq_zero]
    exact eq
  exact ⟨p.val.val,q.val.val,x,n,fun e => nq (Subtype.ext (Subtype.ext e)),dp,degree_four zero q nq,
    mem_I.mp p.property,mem_I.mp q.property,px,hq⟩

theorem cubic_base {P Q a b: Curve} {x: Point}
    (nq: Q ≠ 0) (dq: Q.totalDegree = 4)
    (px: valAt x P ≠ 0) (qx: valAt x Q = 0)
    (na: a ≠ 0) (da: a.totalDegree ≤ 1) (db: b.totalDegree ≤ 1)
    (rel: P * a = Q * b) (vp: ∀ y ∈ Z, valAt y P = 0)
    (vq: ∀ y ∈ Z, valAt y Q = 0) :
    ∃ H: Curve, H ≠ 0 ∧ H.totalDegree = 3 ∧
      (Z.filter fun y => valAt y H ≠ 0).card ≤ 1 := by
  have ax: valAt x a = 0 := by
    have h := congrArg (valAt x) rel
    rw [map_mul,map_mul,qx,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left px
  have da1: a.totalDegree = 1 := by
    by_contra notOne
    have c := (totalDegree_eq_zero_iff_eq_C (p := a)).mp (by omega)
    have z: coeff 0 a = 0 := by
      rw [c] at ax
      simpa [valAt] using ax
    exact na (by rw [c,z,map_zero])
  have nodiv: ¬ a ∣ b := by
    rintro ⟨k,hk⟩
    have eq: P = Q*k := by
      apply mul_right_cancel₀ na
      rw [rel,hk,mul_assoc,mul_comm k a]
    exact px (by rw [eq,map_mul,qx,zero_mul])
  obtain ⟨H,hq⟩ := ((deg_prime da1).dvd_mul.mp
    (show a ∣ Q * b by rw [← rel]; exact dvd_mul_left ..)).resolve_right nodiv
  have nh: H ≠ 0 := fun z => nq (by rw [hq,z,mul_zero])
  have hp: P = b*H := by
    apply mul_right_cancel₀ na
    rw [rel,hq]
    ring
  have dh: H.totalDegree = 3 := by
    rw [hq,totalDegree_mul_of_isDomain na nh,da1] at dq
    omega
  obtain ⟨u,hu⟩ := linear_form da
  obtain ⟨v,hv⟩ := linear_form db
  have properU: proper u := by
    by_contra bad
    obtain ⟨ha,hb⟩ := not_or.mp bad
    have hu1 := not_not.mp ha
    have hu2 := not_not.mp hb
    rw [hu] at ax
    have hu3 := (form_through u x).mp ax
    simp [through,hu1,hu2] at hu3
    exact na (by rw [hu]; simp [form,hu1,hu2,hu3])
  have both (y) (hy: y ∈ Z.filter fun z => valAt z H ≠ 0) :
      through u y ∧ through v y := by
    obtain ⟨yz,ny⟩ := mem_filter.mp hy
    have np := vp y yz
    have n := vq y yz
    rw [hp,map_mul,hv] at np
    rw [hq,map_mul,hu] at n
    exact ⟨(form_through u y).mp ((mul_eq_zero.mp n).resolve_right ny),
      (form_through v y).mp ((mul_eq_zero.mp np).resolve_right ny)⟩
  refine ⟨H,nh,dh,card_le_one.mpr ?_⟩
  intro y hy z hz
  by_contra ne
  rw [hu] at ax
  have t := through_of_shared properU ne (both y hy).1 (both z hz).1
    (both y hy).2 (both z hz).2 ((form_through u x).mp ax)
  exact px (by rw [hp,hv,map_mul,(form_through v x).mpr t,zero_mul])

theorem no_quartic_pencil (gc: IsGC 7 X)
    (dep: ∀ p ∈ Z, ¬ CanSep 6 Z p)
    (zero: finrank ℝ (I Z 3) = 0) (two: finrank ℝ (I Z 4) = 2)
    (five: finrank ℝ (I Z 5) ≤ 5): False := by
  obtain ⟨P,Q,x,np,nq,dp,dq,vp,vq,px,qx⟩ := quartic_pair gc zero two
  obtain ⟨a,b,na,_,da,db,rel⟩ := quartic_relation np nq dp.le dq.le vp vq five
  obtain ⟨H,nh,dh,one⟩ := cubic_base nq dq px qx na da db rel vp vq
  have vanish: ∀ p ∈ Z, valAt p H = 0 := by
    intro p hp
    by_contra nz
    refine dep p hp ⟨H,by omega,nz,?_⟩
    intro y hy ne
    by_contra ny
    exact ne (card_le_one.mp one y (mem_filter.mpr ⟨hy,ny⟩) p (mem_filter.mpr ⟨hp,nz⟩))
  let v: DSpace 3 := ⟨H,(mem_restrictTotalDegree _ _ _).mpr dh.le⟩
  let p: ↥(I Z 3) := ⟨v,mem_I.mpr vanish⟩
  have nz: p ≠ 0 := fun e => nh (congrArg (fun z: ↥(I Z 3) => z.val.val) e)
  have pos: 0 < finrank ℝ (I Z 3) := finrank_pos_iff.mpr ⟨p,0,nz⟩
  omega

theorem no_ten (h: Data X R S) (hl: IsLine X l) (lc: l.card = 7) :
    (users X S l).card ≠ 10 := by
  intro u
  have cap: Capped X 7 := fun v p => h.cap _ ⟨v,p,rfl⟩
  rcases seven_caps h.gc cap h.cov hl lc (by omega) with
    ⟨_,_,_,_,_,bad⟩ | ⟨bad,_⟩ | ⟨_,⟨zero,two,five⟩ | common⟩
  · omega
  · omega
  · have e: (X.filter fun y => ({l}: D) ⊆ S y) = users X S l := by
      ext y
      simp [users]
    have non: (X.filter fun y => ({l}: D) ⊆ S y).Nonempty := by
      rw [e]
      exact card_pos.mp (by omega)
    have dep := (residual_dep_count h.gc h.cov (W := {l}) (d := 6)
      (by simp) non).1
    rw [e,singleton_biUnion,id_eq] at dep
    exact no_quartic_pencil h.gc dep zero two five.le
  · exact no_common_ten h hl lc u common

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X l: F} {R: F} {W V T: D} {S: Point → D}

theorem eleven_structure (h: Data X R S)
    (ls: l.card = 7) (us: (users X S l).card = 11) (hw: Witness X R S l W) :
    ∃ T ⊆ W, l ∈ T ∧ T.card = 4 ∧ (T.biUnion id).card = 25 ∧
      T.biUnion id = X \ users X S l ∧
      (W \ T).card = 2 ∧ ∀ m ∈ W \ T,
        (m \ (W.erase m).biUnion id).card = 4 ∧ (m \ T.biUnion id).card = 4 := by
  have cap: Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have mw := hw.maximal h
  have hl := mw.1 l hw.1
  obtain ⟨P,deg,van,fac⟩ := eleven_cubic h.gc cap h.cov hl ls us
  have hp: CommonCubic X S l P := ⟨deg,fac⟩
  obtain ⟨G,gs,g,on,shared⟩ := hp.four h.gc h.cov mw hw.2.1 hw.1
  let T := insert l G
  have tw := shared W mw hw.2.1 hw.1
  have tc: T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g]
  have hi := h.four T (fun t ht => mw.1 t (tw ht)) tc.le
  have inc: X \ users X S l ⊆ T.biUnion id := by
    intro p hp
    obtain ⟨px,nu⟩ := mem_sdiff.mp hp
    unfold T
    rw [biUnion_insert,id_eq]
    by_cases pl: p ∈ l
    · exact mem_union_left _ pl
    exact mem_union_right _ ((on p px).mp (van p
      (mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩)))
  have cnt: (X \ users X S l).card = 25 := by
    have incU: users X S l ⊆ X := filter_subset _ _
    rw [card_sdiff_of_subset incU,h.gc.1,us]
  have eq := eq_of_subset_of_card_le inc (hi.trans cnt.ge)
  have full: (T.biUnion id).card = 25 := eq ▸ cnt
  exact ⟨T,tw,mem_insert_self ..,tc,full,eq.symm,tight_private h hw tw tc full⟩

theorem many_unique (h: Data X R S) (us: 10 ≤ (users X S l).card)
    (hw: Witness X R S l W) (hv: Witness X R S l V): W = V := by
  have hl := (hw.maximal h).1 l hw.1
  have lim := h.lim l hl
  have ls: l.card = 7 := by split_ifs at lim <;> omega
  have ten := no_ten h hl ls
  rw [if_pos ls] at lim
  exact eleven_unique h ls (by omega) hw hv

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X Z l: F} {R: F} {W T: D} {S: Point → D}

theorem eleven_trace_cap (h: Data X R S) (hl: IsLine X l)
    (ls: l.card = 7) (us: (users X S l).card = 11)
    (m: F) (ml: IsLine X m) :
    ((X \ (l ∪ users X S l)) ∩ m).card ≤ 6 := by
  let Z := X \ (l ∪ users X S l)
  have c: Z.card = 18 := by
    have eq := nonuser_card h.gc h.cov hl
    unfold Z; omega
  have zs: Z ⊆ X := sdiff_subset
  have e: (X.filter fun y => ({l}: D) ⊆ S y) = users X S l := by
    ext y
    simp [users]
  have non: (X.filter fun y => ({l}: D) ⊆ S y).Nonempty := by
    rw [e]
    exact card_pos.mp (by omega)
  have dep := (residual_dep_count h.gc h.cov (W := {l}) (d := 6)
    (by simp) non).1
  rw [e,singleton_biUnion,id_eq] at dep
  have cut := dep_remove_line (d := 5) zs ml dep
  change (Z ∩ m).card ≤ 6
  by_contra! large
  have hi := (card_le_card (inter_subset_right (s₁ := Z) (s₂ := m))).trans (h.cap m ml)
  have part := card_sdiff_add_card_inter Z m
  have n: (Z \ m).card = 11 := by omega
  have few: ∀ E ⊆ Z \ m, (∀ p ∈ E, CanSep 5 E p) → E.card ≤ 2*5 := by
    intro E s se
    by_contra! big
    have eq: E = Z \ m := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Z \ m).card by omega)
    exact cut p hp (se p hp)
  obtain ⟨u,good,on,_⟩ := collinear_of_dependent (card_pos.mp (by omega: 0 < (Z \ m).card)) cut few
  have inc: Z \ m ⊆ lineSet X u := fun p hp =>
    mem_filter.mpr ⟨zs (mem_sdiff.mp hp).1,on p hp⟩
  have lim := (card_le_card inc).trans (h.cap _ ⟨u,good,rfl⟩)
  omega

theorem eleven_six (h: Data X R S) (hw: Witness X R S l W)
    (ls: l.card = 7) (us: (users X S l).card = 11)
    (tw: T ⊆ W) (lt: l ∈ T) (tc: T.card = 4)
    (eq: T.biUnion id = X \ users X S l) :
    ∀ m ∈ T.erase l, (m \ l).card = 6 ∧ (m \ (T.erase m).biUnion id) = m \ l := by
  have lines := (hw.maximal h).1
  have hl := lines l hw.1
  let Z := X \ (l ∪ users X S l)
  have c: Z.card = 18 := by
    have z := nonuser_card h.gc h.cov hl
    unfold Z; omega
  intro m hm
  obtain ⟨ne,mt⟩ := mem_erase.mp hm
  have upper: (m \ l).card ≤ 6 := by
    have inc: m \ l ⊆ Z ∩ m := by
      intro p hp
      obtain ⟨pm,pl⟩ := mem_sdiff.mp hp
      have pu: p ∈ T.biUnion id := mem_biUnion.mpr ⟨m,mt,pm⟩
      rw [eq] at pu
      obtain ⟨px,nu⟩ := mem_sdiff.mp pu
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩,pm⟩
    exact (card_le_card inc).trans (eleven_trace_cap h hl ls us m (lines m (tw mt)))
  let B := (T.erase l).erase m
  have bc: B.card = 2 := by
    unfold B
    rw [card_erase_of_mem hm,card_erase_of_mem lt,tc]
  have small (t) (ht: t ∈ B): (Z ∩ t).card ≤ 6 :=
    eleven_trace_cap h hl ls us t (lines t (tw (mem_of_mem_erase (mem_of_mem_erase ht))))
  have b := card_biUnion_le_card_mul B (fun t => Z ∩ t) 6 small
  let U := (T.erase m).biUnion id
  have inc: Z ⊆ (m \ U) ∪ B.biUnion (fun t => Z ∩ t) := by
    intro p hp
    obtain ⟨px,out⟩ := mem_sdiff.mp hp
    have pl: p ∉ l := fun hl => out (mem_union_left _ hl)
    by_cases pu: p ∈ U
    · obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pu
      have tl: t ≠ l := fun e => pl (e ▸ (show p ∈ t from pt))
      have tb: t ∈ B := mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_erase.mpr ⟨tl,(mem_erase.mp ht).2⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,tb,mem_inter.mpr ⟨hp,pt⟩⟩)
    have pt: p ∈ T.biUnion id := by
      rw [eq]
      exact mem_sdiff.mpr ⟨px,fun hu => out (mem_union_right _ hu)⟩
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pt
    have tm: t = m := by
      by_contra n
      exact pu (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨n,ht⟩,pt⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨tm ▸ (show p ∈ t from pt),pu⟩)
  have low := (card_le_card inc).trans (card_union_le _ _)
  have sub: m \ U ⊆ m \ l := sdiff_subset_sdiff Subset.rfl
    (fun _ hp => mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,lt⟩,hp⟩)
  have middle := card_le_card sub
  have hi: (m \ l).card ≤ (m \ U).card := by omega
  exact ⟨by omega,eq_of_subset_of_card_le sub hi⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W: D} {S: Point → D}

theorem six_fixed (h: Data X R S) (hw: Witness X R S l W) (ls: l.card = 6)
    (us: (users X S l).card = 7) :
    ∃ H ⊆ W, H.card = 5 ∧ l ∈ H ∧ X \ H.biUnion id ⊆ users X S l ∧
      ∀ y ∈ users X S l, Saturated.high X S l y ↔ y ∈ X \ W.biUnion id := by
  let Z := X \ (l ∪ users X S l)
  have mw := hw.maximal h
  have lw := hw.1
  have wc := hw.2.1
  have line := mw.1 l lw
  have cap: Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have sz: Z.card = 23 := (Saturated.residual h.gc h.cov line ls us).1
  have cover := remove_from_max h.gc h.cov mw wc lw
  have wide: ∃ m ∈ W.erase l, 5 ≤ (m ∩ Z).card := by
    by_contra! no
    have inc: Z ⊆ (W.erase l).biUnion fun m => m ∩ Z := by
      intro x hx
      obtain ⟨m,hm,mem⟩ := mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨mem,hx⟩⟩
    have small (m) (hm: m ∈ W.erase l): (m ∩ Z).card ≤ 4 := by
      have := no m hm
      omega
    have bound := (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum small))
    rw [sum_const,smul_eq_mul,card_erase_of_mem lw,wc,sz] at bound
    omega
  obtain ⟨c,use⟩ := mw.off_users h.gc h.cov (by omega)
  rw [wc] at c
  change (X \ W.biUnion id).card = 3 at c
  have member (x) (hx: x ∈ X \ W.biUnion id): x ∈ users X S l :=
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx lw⟩
  have high (x) (hx: x ∈ X \ W.biUnion id): Saturated.high X S l x := by
    obtain ⟨m,hm,wide⟩ := wide
    exact ⟨m,mem_erase.mpr ⟨(mem_erase.mp hm).1,use x hx (mem_of_mem_erase hm)⟩,wide⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (X \ W.biUnion id).card by omega)
  obtain ⟨H,hc,lh,co,inc⟩ :=
    Saturated.high_pair h.gc cap h.cov line ls us ⟨x,member x hx,high x hx⟩
  have hw': H ⊆ W := by
    have xa := (mem_sdiff.mp hx).1
    have ya := (mem_sdiff.mp hy).1
    have eq: W = S x ∩ S y := eq_of_subset_of_card_le
      (subset_inter (use x hx) (use y hy))
      ((common_factor_count xa ne (h.cov x xa) (h.cov y ya)).trans wc.ge)
    rw [eq]
    exact subset_inter (co x (member x hx) (high x hx)) (co y (member y hy) (high y hy))
  refine ⟨H,hw',hc,lh,inc,?_⟩
  obtain ⟨T,th,tc⟩ := exists_subset_card_eq (show 4 ≤ H.card by omega)
  intro z hz
  refine ⟨fun b => ?_,high z⟩
  rw [fixed_three h hw (th.trans hw') tc]
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,th.trans (co z hz b)⟩

theorem six_low (h: Data X R S) (hw: Witness X R S l W) (ls: l.card = 6)
    (us: (users X S l).card = 7) :
    ∀ y ∈ users X S l, y ∈ W.biUnion id → ¬ Saturated.high X S l y := by
  obtain ⟨_,_,_,_,_,eq⟩ := six_fixed h hw ls us
  exact fun y hy yw hi => (mem_sdiff.mp ((eq y hy).mp hi)).2 yw

theorem six_limit (h: Data X R S) (hw: Witness X R S l W) (ls: l.card = 6)
    (us: (users X S l).card = 7) (m: F) (ml: IsLine X m) :
    (m ∩ (X \ (l ∪ users X S l))).card ≤ 6 := by
  let Z := X \ (l ∪ users X S l)
  have mw := hw.maximal h
  have wc := hw.2.1
  have some': ∃ y ∈ users X S l, y ∈ W.biUnion id := by
    by_contra! notin
    have sub: users X S l ⊆ X \ W.biUnion id := fun y hy =>
      mem_sdiff.mpr ⟨(mem_filter.mp hy).1,notin y hy⟩
    have c := (mw.off_users h.gc h.cov (by omega)).1
    rw [wc] at c
    change (X \ W.biUnion id).card = 3 at c
    have := card_le_card sub
    omega
  obtain ⟨y,hy,yw⟩ := some'
  have low := six_low h hw ls us y hy yw
  let T := (S y).erase l
  have tc: T.card = 6 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mp hy).2,(h.cov y (mem_filter.mp hy).1).1]
  by_contra! b
  have n: m ∉ T := fun ht => low ⟨m,ht,by omega⟩
  have co: m ∩ Z ⊆ T.biUnion fun t => m ∩ t := by
    intro p hp
    obtain ⟨t,ht,mem⟩ := mem_biUnion.mp (Saturated.vanishing h.cov hy (mem_inter.mp hp).2)
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨(mem_inter.mp hp).1,mem⟩⟩
  have bound (t) (ht: t ∈ T): (m ∩ t).card ≤ 1 :=
    ml.overlap ((h.cov y (mem_filter.mp hy).1).2.1 t (mem_of_mem_erase ht))
      (fun e => n (e.symm ▸ ht))
  have upper := (card_le_card co).trans (card_biUnion_le.trans (sum_le_sum bound))
  rw [sum_const,smul_eq_mul,tc] at upper
  change 6 < (m ∩ Z).card at b
  omega

theorem six_four (h: Data X R S) (hw: Witness X R S l W) (ls: l.card = 6)
    (us: (users X S l).card = 7) :
    let Z := X \ (l ∪ users X S l)
    ∃ q ∈ W.erase l, Z ⊆ ((W.erase l).erase q).biUnion id ∧
      (q \ (W.erase q).biUnion id).card = 4 ∧ q \ (W.erase q).biUnion id ⊆ users X S l ∧
      ∀ m ∈ (W.erase l).erase q, m \ l = m ∩ Z ∧ 5 ≤ (m ∩ Z).card ∧ (m ∩ Z).card ≤ 6 := by
  intro Z
  have mw := hw.maximal h
  have wc := hw.2.1
  have lw := hw.1
  have sz: Z.card = 23 := (Saturated.residual h.gc h.cov (mw.1 l lw) ls us).1
  obtain ⟨H,hs,hc,lh,inc,_⟩ := six_fixed h hw ls us
  obtain ⟨q,eq⟩ := card_eq_one.mp (show (W \ H).card = 1 by
    rw [card_sdiff_of_subset hs,wc,hc])
  have qh: q ∈ W \ H := by rw [eq]; exact mem_singleton_self _
  obtain ⟨qw,nq⟩ := mem_sdiff.mp qh
  have ne: q ≠ l := fun e => nq (e.symm ▸ lh)
  have he: W.erase q = H := eq_of_subset_of_card_le
    (fun m hm => by
      by_contra out
      have diff := mem_sdiff.mpr ⟨mem_of_mem_erase hm,out⟩
      rw [eq,mem_singleton] at diff
      exact (mem_erase.mp hm).1 diff)
    (by rw [hc,card_erase_of_mem qw,wc])
  have hu: X \ H.biUnion id = users X S l := by
    obtain ⟨x,hx,sx⟩ := hw.2.2.2
    have hb := fiveBound h hx (hs.trans sx) hc
    have subx: H.biUnion id ⊆ X := biUnion_subset.mpr fun m hm => (mw.1 m (hs hm)).sub
    apply eq_of_subset_of_card_le inc
    rw [card_sdiff_of_subset subx,h.gc.1,us]
    omega
  let G := (W.erase l).erase q
  have ge: G = H.erase l := by unfold G; rw [erase_right_comm,he]
  have gc: G.card = 4 := by rw [ge,card_erase_of_mem lh,hc]
  have gs: G ⊆ W := (erase_subset q (W.erase l)).trans (erase_subset l W)
  have zh: Z ⊆ H.biUnion id := by
    intro y hy
    by_contra out
    exact (mem_sdiff.mp hy).2 (mem_union_right _
      (inc (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,out⟩)))
  have cover: Z ⊆ G.biUnion id := by
    rw [ge]
    intro y hy
    obtain ⟨m,hm,ym⟩ := mem_biUnion.mp (zh hy)
    have ml: m ≠ l := fun e => (mem_sdiff.mp hy).2 (mem_union_left _
      (e ▸ (show y ∈ m from ym)))
    exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml,hm⟩,ym⟩
  refine ⟨q,mem_erase.mpr ⟨ne,qw⟩,cover,?_,?_,?_⟩
  · have dis: Disjoint l Z := disjoint_left.mpr fun _ yl yz =>
      (mem_sdiff.mp yz).2 (mem_union_left _ yl)
    have low := card_le_card (union_subset (show l ⊆ H.biUnion id from
      fun _ yl => mem_biUnion.mpr ⟨l,lh,yl⟩) zh)
    rw [card_union_of_disjoint dis,ls,sz,← he] at low
    have e: q ∪ (W.erase q).biUnion id = W.biUnion id := by
      change id q ∪ (W.erase q).biUnion id = W.biUnion id
      rw [← biUnion_insert,insert_erase qw]
    have cl := card_union_add_card_inter q ((W.erase q).biUnion id)
    rw [e,hw.2.2.1] at cl
    refine le_antisymm ?_ (four_private_lower h hw qw)
    rw [card_sdiff,inter_comm]
    omega
  · rw [he]
    exact fun y hy => inc (mem_sdiff.mpr ⟨(mw.1 q qw).sub (mem_sdiff.mp hy).1,
      (mem_sdiff.mp hy).2⟩)
  · have bound (m) (hm: m ∈ G): (m ∩ Z).card ≤ 6 :=
      six_limit h hw ls us m (mw.1 m (gs hm))
    have co: Z ⊆ G.biUnion fun t => t ∩ Z := by
      intro p hp
      obtain ⟨m,hm,mem⟩ := mem_biUnion.mp (cover hp)
      exact mem_biUnion.mpr ⟨m,hm,mem_inter.mpr ⟨mem,hp⟩⟩
    intro m hm
    change m ∈ G at hm
    refine ⟨?_,?_,bound m hm⟩
    · ext p
      simp only [Z,← hu,mem_sdiff,mem_inter,mem_union]
      have pm: p ∈ m → p ∈ H.biUnion id := fun t => mem_biUnion.mpr
        ⟨m,mem_of_mem_erase (ge ▸ hm),t⟩
      have px: p ∈ m → p ∈ X := fun h => (mw.1 m (gs hm)).sub h
      tauto
    have low: Z.card ≤ ∑ t ∈ G, (t ∩ Z).card := (card_le_card co).trans card_biUnion_le
    rw [← add_sum_erase _ _ hm,sz] at low
    have top := sum_le_sum (s := G.erase m) (fun t ht => bound t (mem_of_mem_erase ht))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hm,gc] at top
    omega

theorem six_spare (h: Data X R S) (hw: Witness X R S l W) (ls: l.card = 6)
    (us: (users X S l).card = 7) :
    ∃ q ∈ W.erase l, (q \ (W.erase q).biUnion id).card = 4 ∧
      q \ (W.erase q).biUnion id ⊆ users X S l ∧
      (∀ m ∈ (W.erase l).erase q, (m \ l).card ≤ 6) ∧
      ∀ m ∈ (W.erase l).erase q, 5 ≤ m.card ∧ ∀ y ∈ q \ (W.erase q).biUnion id, m ∉ S y := by
  obtain ⟨q,qw,_,four,inc,hits⟩ := six_four h hw ls us
  refine ⟨q,qw,four,inc,?_,?_⟩
  · intro m hm
    rw [(hits m hm).1]
    exact (hits m hm).2.2
  intro m hm
  refine ⟨(hits m hm).2.1.trans (card_le_card inter_subset_left),?_⟩
  intro y hy inS
  have yw: y ∈ W.biUnion id := mem_biUnion.mpr
    ⟨q,mem_of_mem_erase qw,(mem_sdiff.mp hy).1⟩
  exact six_low h hw ls us y (inc hy) yw
    ⟨m,mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hm)).1,inS⟩,(hits m hm).2.1⟩

theorem six_unique {V: D} (h: Data X R S) (ls: l.card = 6)
    (us: (users X S l).card = 7) (hw: Witness X R S l W) (hv: Witness X R S l V) :
    W = V := by
  obtain ⟨_,_,_,_,_,ew⟩ := six_fixed h hw ls us
  obtain ⟨_,_,_,_,_,ev⟩ := six_fixed h hv ls us
  obtain ⟨c,uw⟩ := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1]; decide)
  have uv := ((hv.maximal h).off_users h.gc h.cov (by rw [hv.2.1]; decide)).2
  have shared (x) (hx: x ∈ X \ W.biUnion id): V ⊆ S x := by
    have xl: x ∈ users X S l := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,uw x hx hw.1⟩
    exact uv x ((ev x xl).mp ((ew x xl).mpr hx))
  rw [hw.2.1] at c
  change (X \ W.biUnion id).card = 3 at c
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (X \ W.biUnion id).card by omega)
  have xa := (mem_sdiff.mp hx).1
  have ya := (mem_sdiff.mp hy).1
  have lim := common_factor_count xa ne (h.cov x xa) (h.cov y ya)
  exact (eq_of_subset_of_card_le (subset_inter (uw x hx) (uw y hy))
    (lim.trans hw.2.1.ge)).trans (eq_of_subset_of_card_le
      (subset_inter (shared x hx) (shared y hy)) (lim.trans hv.2.1.ge)).symm

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W: D} {S: Point → D} {x: Point}

theorem six_no_double (h: Data X R S) (hw: Witness X R S l W)
    (ls: l.card = 6) (us: (users X S l).card = 7)
    (hx: x ∈ users X S l) (reg: Saturated.regular S x) :
    ((S x).filter fun m => m.card = 3).card ≤ 1 := by
  have mw := hw.maximal h
  have xw: x ∈ W.biUnion id := by
    by_contra no
    have off := (mw.off_users h.gc h.cov (by rw [hw.2.1]; decide)).2 x
      (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,no⟩)
    have bad := reg.2 W off hw.2.1
    rw [hw.2.2.1] at bad
    omega
  have low := six_low h hw ls us x hx xw
  have d := (Saturated.residual_spread h.gc h.cov (mw.1 l hw.1) ls us hx low).2.2
  refine (card_le_card ?_).trans d
  intro m hm
  obtain ⟨m1,m2⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by rw [e] at m2; omega,m1⟩,m2⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X: F} {R: F} {S: Point → D} {W V: D} {l: F}

theorem residual_intersections (mw: MaxUnion X W) (mv: MaxUnion X V) :
    (W.biUnion id ∩ V.biUnion id).card ≤ ((W ∩ V).biUnion id).card +
      ∑ t ∈ W \ V, min t.card (V \ W).card := by
  let D₁ := (W ∩ V).biUnion id
  let T := fun t: F => t ∩ (V \ W).biUnion id
  have inc: W.biUnion id ∩ V.biUnion id ⊆ D₁ ∪ (W \ V).biUnion T := by
    intro x hx
    obtain ⟨p,hp,xp⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    obtain ⟨q,hq,xq⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    by_cases pv: p ∈ V
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_inter.mpr ⟨hp,pv⟩,xp⟩)
    by_cases qw: q ∈ W
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_inter.mpr ⟨qw,hq⟩,xq⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p,mem_sdiff.mpr ⟨hp,pv⟩,mem_inter.mpr
        ⟨xp,mem_biUnion.mpr ⟨q,mem_sdiff.mpr ⟨hq,qw⟩,xq⟩⟩⟩)
  have per (t) (ht: t ∈ W \ V): (T t).card ≤ min t.card (V \ W).card := by
    refine le_min (card_le_card inter_subset_left) ?_
    have split: T t ⊆ (V \ W).biUnion fun u => t ∩ u := by
      intro x hx
      obtain ⟨xt,xv⟩ := mem_inter.mp hx
      obtain ⟨u,hu,xu⟩ := mem_biUnion.mp xv
      exact mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨xt,xu⟩⟩
    have o (u) (hu: u ∈ V \ W): (t ∩ u).card ≤ 1 :=
      (mw.1 t (mem_sdiff.mp ht).1).overlap (mv.1 u (mem_sdiff.mp hu).1)
        (fun e => (mem_sdiff.mp ht).2 (e.symm ▸ (mem_sdiff.mp hu).1))
    simpa using (card_le_card split).trans (card_biUnion_le_card_mul (V \ W) (fun u => t ∩ u) 1 o)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum per)) _))

theorem six_unshared (h: Data X R S)
    (hw: Witness X R S l W) (hv: Witness X R S l V) (ls: l.card = 6)
    (two: 2 ≤ (W.filter fun m => m.card = 4).card): W = V := by
  by_contra neq
  have mw := hw.maximal h
  have mv := hv.maximal h
  have w := hw.2.1
  have v := hv.2.1
  let C := W ∩ V
  have a: (W \ V).card + C.card = 6 := (card_sdiff_add_card_inter W V).trans w
  have b: (V \ W).card + C.card = 6 := by
    rw [show C = V ∩ W from inter_comm _ _,card_sdiff_add_card_inter,v]
  have lm: l ∈ C := mem_inter.mpr ⟨hw.1,hv.1⟩
  have cl: ∀ t ∈ C, IsLine X t := fun t ht => mw.1 t (mem_inter.mp ht).1
  have pos := card_pos.mpr (show C.Nonempty from ⟨l,lm⟩)
  have up: C.card ≤ 3 := by
    by_contra! big
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 4 ≤ C.card by omega)
    exact neq (four_common_equal h hw hv (ts.trans inter_subset_left)
      (ts.trans inter_subset_right) tc)
  have xs: W.biUnion id ∪ V.biUnion id ⊆ X := union_subset
    (biUnion_subset.mpr fun t ht => (mw.1 t ht).sub)
    (biUnion_subset.mpr fun t ht => (mv.1 t ht).sub)
  have xlim := card_le_card xs
  rw [h.gc.1] at xlim
  change _ ≤ 36 at xlim
  have count := card_union_add_card_inter (W.biUnion id) (V.biUnion id)
  rw [hw.2.2.1,hv.2.2.1] at count
  let f := fun t: F => min t.card (V \ W).card
  have cost (Y: D): ∑ t ∈ Y, f t ≤ Y.card * (V \ W).card := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := Y) (f := f) fun t _ => min_le_right t.card (V \ W).card)
  have cap: 30 ≤ (C.biUnion id).card + ∑ t ∈ W \ V, f t := by
    exact le_trans (by omega: 30 ≤ (W.biUnion id ∩ V.biUnion id).card)
      (residual_intersections mw mv)
  have short := cost (W \ V)
  have alt: C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases alt with e | e | e
  · obtain ⟨z,hz⟩ := card_eq_one.mp e
    have zl: l = z := mem_singleton.mp (hz ▸ lm)
    have top: (C.biUnion id).card = 6 := by rw [hz,← zl,singleton_biUnion]; exact ls
    let F₄ := W.filter fun t => t.card = 4
    have inc: F₄ ⊆ W \ V := by
      intro t ht
      obtain ⟨tw,tc⟩ := mem_filter.mp ht
      refine mem_sdiff.mpr ⟨tw,fun tv => ?_⟩
      have tm: t ∈ C := mem_inter.mpr ⟨tw,tv⟩
      have tl: t = l := (mem_singleton.mp (hz ▸ tm)).trans zl.symm
      rw [tl] at tc
      omega
    change 2 ≤ F₄.card at two
    have q := card_le_card inc
    have p: (V \ W).card = 5 := by omega
    have r := cost ((W \ V) \ F₄)
    rw [card_sdiff_of_subset inc,p] at r
    have s: ∑ t ∈ F₄, f t ≤ F₄.card * 4 := by
      simpa only [sum_const,smul_eq_mul] using
        (sum_le_sum (s := F₄) (f := f) fun t ht =>
          (min_le_left t.card (V \ W).card).trans (le_of_eq (mem_filter.mp ht).2))
    rw [← sum_sdiff inc] at cap
    omega
  · have y: (C.erase l).card = 1 := by rw [card_erase_of_mem lm,e]
    have sz := (card_biUnion_le (s := C.erase l) (t := id)).trans
      (sum_le_sum fun t ht => h.cap t (cl t (mem_erase.mp ht).2))
    rw [sum_const,smul_eq_mul,y] at sz
    have le: (C.biUnion id).card ≤ l.card + ((C.erase l).biUnion id).card := by
      have eq: C.biUnion id = l ∪ (C.erase l).biUnion id := by
        change _ = id l ∪ _
        rw [← biUnion_insert,insert_erase lm]
      rw [eq]
      exact card_union_le _ _
    rw [show (V \ W).card = 4 by omega] at short
    omega
  · have := h.three C cl e
    rw [show (V \ W).card = 3 by omega] at short
    omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l m q c: F} {R: F} {W T V: D} {S: Point → D}

theorem Q_three_users (h: Data X R S) (tc: T.card = 3) :
    (X.filter fun x => T ⊆ S x).card ≤ 6 := by
  by_contra! big
  obtain ⟨E,le,up,me,_,_⟩ := fixed_union h.gc h.cov (by omega: T.card ≤ 6)
    (card_pos.mp (by omega)) (by rw [tc]; simp only [tri]; omega)
  have lo := card_le_card le
  have sz := me.2
  by_cases t: E.card = 3
  · have b := h.three E me.1 t
    rw [t] at sz
    simp only [tri] at sz
    omega
  have f: E.card = 4 := by omega
  have b := h.four E me.1 f.le
  rw [f] at sz
  simp only [tri] at sz
  omega

theorem Q_disjoint_user (h: Data X R S) (ne: l ≠ m) (cl: IsLine X c)
    (cu: Disjoint c (users X S l)) (high: 7 ≤ (users X S l ∩ users X S m).card) :
    (c \ (l ∪ m)).card ≤ 5 := by
  by_contra! six
  have ne1: c ≠ l := by
    intro e
    have su: c \ (l ∪ m) = ∅ := sdiff_eq_empty_iff_subset.mpr (e ▸ subset_union_left)
    simp [su] at six
  have ne2: c ≠ m := by
    intro e
    have su: c \ (l ∪ m) = ∅ := sdiff_eq_empty_iff_subset.mpr (e ▸ subset_union_right)
    simp [su] at six
  have inc: users X S l ∩ users X S m ⊆ X.filter (fun x => ({c,l,m}: D) ⊆ S x) := by
    intro x hx
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    obtain ⟨xx,ls⟩ := mem_filter.mp xl
    have ms := (mem_filter.mp xm).2
    refine mem_filter.mpr ⟨xx,insert_subset_iff.mpr ⟨?_,insert_subset_iff.mpr ⟨ls,
      singleton_subset_iff.mpr ms⟩⟩⟩
    by_contra miss
    obtain ⟨sz,lines,co⟩ := h.cov x xx
    let C := S x \ {l,m}
    have card: C.card = 5 := by
      have sub: ({l,m}: D) ⊆ S x := insert_subset_iff.mpr ⟨ls,singleton_subset_iff.mpr ms⟩
      unfold C
      rw [card_sdiff_of_subset sub,sz]
      simp [ne]
    have sub: c \ (l ∪ m) ⊆ C.biUnion (fun a => c ∩ a) := by
      intro p hp
      obtain ⟨pc,out⟩ := mem_sdiff.mp hp
      have nx: p ≠ x := fun e => disjoint_left.mp cu (e ▸ pc) xl
      have inx: p ∈ (S x).biUnion id := by rw [co]; exact mem_erase.mpr ⟨nx,cl.sub pc⟩
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp inx
      have no: a ∉ ({l,m}: D) := by
        simp only [mem_insert,mem_singleton]
        rintro (rfl | rfl)
        · exact out (mem_union_left _ pa)
        · exact out (mem_union_right _ pa)
      exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,mem_inter.mpr ⟨pc,pa⟩⟩
    have bound (a) (ha: a ∈ C): (c ∩ a).card ≤ 1 :=
      cl.overlap (lines a (mem_sdiff.mp ha).1) (fun e => miss (e.symm ▸ (mem_sdiff.mp ha).1))
    have d := (card_le_card sub).trans (card_biUnion_le_card_mul C (fun a => c ∩ a) 1 bound)
    omega
  have b := Q_three_users (T := {c,l,m}) h (by simp [ne,ne1,ne2])
  have := card_le_card inc
  omega

theorem Q_cover_loss (h: Data X R S) (ne: l ≠ m)
    (high: 7 ≤ (users X S l ∩ users X S m).card)
    (eq: T.biUnion id = X \ users X S l)
    (lines: ∀ a ∈ T, IsLine X a) (vt: V ⊆ T) :
    (V.biUnion id \ (l ∪ m)).card ≤ V.card * 5 := by
  have cover: V.biUnion id \ (l ∪ m) ⊆ V.biUnion (fun a => a \ (l ∪ m)) := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨pa,out⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le_card_mul V _ 5 ?_)
  intro a ha
  apply Q_disjoint_user h ne (lines a (vt ha)) _ high
  refine disjoint_left.mpr ?_
  intro p pa up
  have pt: p ∈ T.biUnion id := mem_biUnion.mpr ⟨a,vt ha,pa⟩
  rw [eq] at pt
  exact (mem_sdiff.mp pt).2 up

theorem Q_no_same_core (h: Data X R S) (ne: l ≠ m)
    (hs: l.card = 7) (ms: m.card = 7) (high: 7 ≤ (users X S l ∩ users X S m).card)
    (eq: T.biUnion id = X \ users X S l)
    (lines: ∀ a ∈ T, IsLine X a) (lt: l ∈ T) (tc: T.card = 4)
    (size: (T.biUnion id).card = 25): m ∉ T := by
  intro mt
  let V := T \ {l,m}
  have vt: V ⊆ T := sdiff_subset
  have vc: V.card = 2 := by
    have sub: ({l,m}: D) ⊆ T := insert_subset_iff.mpr ⟨lt,singleton_subset_iff.mpr mt⟩
    unfold V
    rw [card_sdiff_of_subset sub,tc]
    simp [ne]
  have inc: T.biUnion id \ (l ∪ m) ⊆ V.biUnion id \ (l ∪ m) := by
    intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp mem
    have no: a ∉ ({l,m}: D) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact out (mem_union_left _ pa)
      · exact out (mem_union_right _ pa)
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,pa⟩,out⟩
  have low := (card_le_card inc).trans (Q_cover_loss h ne high eq lines vt)
  have ub := (card_le_card (show T.biUnion id ∩ (l ∪ m) ⊆ l ∪ m from inter_subset_right)).trans
    (card_union_le l m)
  have := card_sdiff_add_card_inter (T.biUnion id) (l ∪ m)
  omega

theorem Q_off (lt: l ∈ T) (hs: l.card = 7) (size: (T.biUnion id).card = 25) :
    ((T.erase l).biUnion id \ l).card = 18 := by
  have eq: T.biUnion id = l ∪ (T.erase l).biUnion id := by
    change T.biUnion id = id l ∪ _
    rw [← biUnion_insert,insert_erase lt]
  rw [eq] at size
  have cnt := card_union_add_card_inter l ((T.erase l).biUnion id)
  have s := card_sdiff_add_card_inter ((T.erase l).biUnion id) l
  rw [inter_comm] at s
  omega

theorem Q_no_shared_spare (h: Data X R S) (hw: Witness X R S l W)
    (ne: l ≠ m) (hs: l.card = 7) (ms: m.card = 7)
    (tw: T ⊆ W) (lt: l ∈ T) (tc: T.card = 4) (ts: (T.biUnion id).card = 25)
    (te: T.biUnion id = X \ users X S l)
    (vw: V ⊆ W) (mv: m ∈ V) (vc: V.card = 4) (vs: (V.biUnion id).card = 25)
    (ve: V.biUnion id = X \ users X S m)
    (qt: q ∈ W \ T) (qv: q ∈ W \ V): False := by
  have mw := hw.maximal h
  have lines := mw.1
  obtain ⟨qw,nt⟩ := mem_sdiff.mp qt
  have nv := (mem_sdiff.mp qv).2
  have high: 7 ≤ (users X S l ∩ users X S m).card := by
    have inc: X \ (W.erase q).biUnion id ⊆ users X S l ∩ users X S m := by
      intro p hp
      obtain ⟨px,no⟩ := mem_sdiff.mp hp
      have ts': T ⊆ W.erase q := fun a ha =>
        mem_erase.mpr ⟨fun e => nt (e ▸ ha),tw ha⟩
      have vs': V ⊆ W.erase q := fun a ha =>
        mem_erase.mpr ⟨fun e => nv (e ▸ ha),vw ha⟩
      apply mem_inter.mpr
      constructor
      · by_contra neg
        apply no
        apply biUnion_subset_biUnion_of_subset_left id ts'
        rw [te]
        exact mem_sdiff.mpr ⟨px,neg⟩
      · by_contra neg
        apply no
        apply biUnion_subset_biUnion_of_subset_left id vs'
        rw [ve]
        exact mem_sdiff.mpr ⟨px,neg⟩
    obtain ⟨_,sz,_,x,hx,ws⟩ := hw
    have limit := fiveBound h hx ((erase_subset q W).trans ws)
      (by rw [card_erase_of_mem qw,sz])
    have cnt := card_sdiff_add_card_inter X ((W.erase q).biUnion id)
    have bound: (X ∩ (W.erase q).biUnion id).card ≤ 29 :=
      (card_le_card inter_subset_right).trans limit
    have low := card_le_card inc
    rw [h.gc.1] at cnt
    omega
  have ntm := Q_no_same_core h ne hs ms high te (fun a ha => lines a (tw ha)) lt tc ts
  have nvl := Q_no_same_core h ne.symm ms hs (by rw [inter_comm]; exact high) ve
    (fun a ha => lines a (vw ha)) mv vc vs
  have uni: insert q (insert l V) = W := by
    have nq: q ∉ insert l V := fun e => (mem_insert.mp e).elim (fun e => nt (e.symm ▸ lt)) nv
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨qw,insert_subset_iff.mpr ⟨tw lt,vw⟩⟩)
    rw [card_insert_of_notMem nq,card_insert_of_notMem nvl,vc,hw.2.1]
  have common: T.erase l = V.erase m := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨nal,at'⟩ := mem_erase.mp ha
      have aw := tw at'
      rw [← uni] at aw
      have av := (mem_insert.mp ((mem_insert.mp aw).resolve_left
        (fun e => nt (e ▸ at')))).resolve_left nal
      exact mem_erase.mpr ⟨fun e => ntm (e ▸ at'),av⟩
    · rw [card_erase_of_mem lt,card_erase_of_mem mv,tc,vc]
  have lo1 := Q_off lt hs ts
  have lo2 := Q_off mv ms vs
  rw [← common] at lo2
  let C := (T.erase l).biUnion id
  have c3: (T.erase l).card = 3 := by rw [card_erase_of_mem lt,tc]
  have b: C.card ≤ 20 := h.three _ (fun a ha => lines a (tw (mem_of_mem_erase ha))) c3
  have loss := Q_cover_loss h ne high te (fun a ha => lines a (tw ha)) (erase_subset l T)
  rw [c3] at loss
  have ic: (C \ l) ∩ (C \ m) ⊆ C \ (l ∪ m) := by
    intro y hy
    obtain ⟨a,b'⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun z =>
      (mem_union.mp z).elim (mem_sdiff.mp a).2 (mem_sdiff.mp b').2⟩
  have c := (card_le_card ic).trans loss
  have d: ((C \ l) ∪ (C \ m)).card ≤ 20 :=
    (card_le_card (union_subset sdiff_subset sdiff_subset)).trans b
  have a := card_union_add_card_inter (C \ l) (C \ m)
  change (C \ l).card = 18 at lo1
  change (C \ m).card = 18 at lo2
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X l m n q: F} {R: F} {W T V: D} {S: Point → D}

theorem Q_erase_bound {f: F → F} (tc: T.card = 4) (bound: ∀ a ∈ T, (f a).card ≤ 6)
    (mt: m ∈ T) (nt: n ∈ T) (ne: n ≠ m) :
    (((T.erase m).erase n).biUnion f).card ≤ 12 := by
  have d := card_biUnion_le_card_mul ((T.erase m).erase n) f 6
    (fun a ha => bound a (mem_of_mem_erase (mem_of_mem_erase ha)))
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne,nt⟩),card_erase_of_mem mt,tc] at d
  exact d

theorem Q_biU_pair {f: F → F} (tc: T.card = 4) (bound: ∀ a ∈ T, (f a).card ≤ 6)
    (cnt: (T.biUnion f).card = 23) (mt: m ∈ T) (nt: n ∈ T) (ne: n ≠ m)
    (mc: 18 ≤ ((T.erase m).biUnion f).card) (nc: 18 ≤ ((T.erase n).biUnion f).card) :
    (f n).card = 6 ∧ 13 ≤ ((T.erase m).biUnion f ∩ (T.erase n).biUnion f).card := by
  have rem := Q_erase_bound tc bound mt nt ne
  let C := (T.erase m).erase n
  have en: (T.erase m).biUnion f = f n ∪ C.biUnion f := by
    unfold C
    rw [← biUnion_insert,insert_erase (mem_erase.mpr ⟨ne,nt⟩)]
  have cap := card_union_le (f n) (C.biUnion f)
  rw [← en] at cap
  change (C.biUnion f).card ≤ 12 at rem
  have eq: (f n).card = 6 := by have := bound n nt; omega
  have inter: (T.erase m).biUnion f ∪ (T.erase n).biUnion f ⊆ T.biUnion f :=
    union_subset (biUnion_subset_biUnion_of_subset_left f (erase_subset m T))
      (biUnion_subset_biUnion_of_subset_left f (erase_subset n T))
  have u := card_le_card inter
  have ad := card_union_add_card_inter ((T.erase m).biUnion f) ((T.erase n).biUnion f)
  exact ⟨eq,by omega⟩

theorem Q_two_large {f: F → F} (tc: T.card = 4) (bound: ∀ a ∈ T, (f a).card ≤ 6)
    (cnt: (T.biUnion f).card = 23) (vt: V ⊆ T)
    (large: ∀ a ∈ V, 18 ≤ ((T.erase a).biUnion f).card): V.card ≤ 2 := by
  by_contra! many
  obtain ⟨D',inc,sz⟩ := exists_subset_card_eq (show 3 ≤ V.card from many)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  have av := inc (show a ∈ ({a,b,c}: D) by simp)
  have bv := inc (show b ∈ ({a,b,c}: D) by simp)
  have cv := inc (show c ∈ ({a,b,c}: D) by simp)
  have at' := vt av
  have bt := vt bv
  have ct := vt cv
  have three := Q_biU_pair tc bound cnt at' bt ab.symm (large a av) (large b bv)
  have small := Q_erase_bound tc bound at' bt ab.symm
  let G := (T.erase a).erase b
  have ii: (T.erase a).biUnion f ∩ (T.erase b).biUnion f ⊆ G.biUnion f ∪ (f a ∩ f b) := by
    intro p hp
    obtain ⟨a',b'⟩ := mem_inter.mp hp
    obtain ⟨s,hs,ps⟩ := mem_biUnion.mp a'
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp b'
    by_cases sb: s = b
    · by_cases ta: t = a
      · exact mem_union_right _ (mem_inter.mpr ⟨ta ▸ pt,sb ▸ ps⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_erase.mpr ⟨ta,mem_of_mem_erase ht⟩⟩,pt⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨sb,hs⟩,ps⟩)
  have upper := (card_le_card ii).trans (card_union_le _ _)
  change (G.biUnion f).card ≤ 12 at small
  have ints: 1 ≤ (f a ∩ f b).card := by omega
  have h1 := bound a at'
  have h2 := bound b bt
  have cover := card_union_add_card_inter (f a) (f b)
  have sub: ({a,b}: D) ⊆ T.erase c :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨ac,at'⟩,singleton_subset_iff.mpr (mem_erase.mpr ⟨bc,bt⟩)⟩
  have sz: ({a,b}: D).card = 2 := by simp [ab]
  have rem := card_biUnion_le_card_mul (T.erase c \ {a,b}) f 6
    (fun t ht => bound t (mem_of_mem_erase (mem_sdiff.mp ht).1))
  rw [card_sdiff_of_subset sub,card_erase_of_mem ct,sz,tc] at rem
  have total := card_union_le (({a,b}: D).biUnion f) ((T.erase c \ {a,b}).biUnion f)
  rw [← union_biUnion,union_sdiff_of_subset sub,biUnion_insert,singleton_biUnion] at total
  have := large c cv
  omega

noncomputable def Q_priv (W: D) (m: F) := m \ (W.erase m).biUnion id
noncomputable def Q_four (W: D) := W.filter fun m => (Q_priv W m).card = 4

theorem Q_tails (h: Data X R S) (hw: Witness X R S l W)
    (ls: l.card = 6) (qw: q ∈ W.erase l) (q4: (Q_priv W q).card = 4)
    (bound: ∀ m ∈ (W.erase l).erase q, (m \ l).card ≤ 6) :
    let K := Q_four W
    let V := (K.erase l).erase q
    V.card ≤ 2 ∧ (∀ m ∈ V, ¬ Disjoint m q) ∧
    (2 ≤ V.card → ∀ m ∈ V, m.card = 6 → Disjoint m l) := by
  intro K V
  let T := (W.erase l).erase q
  let f: F → F := fun a => a \ l
  have vt: V ⊆ T := by
    intro a ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    obtain ⟨ne',ka⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨ne',(mem_filter.mp ka).1⟩⟩
  have tc: T.card = 4 := by
    unfold T
    rw [card_erase_of_mem qw,card_erase_of_mem hw.1,hw.2.1]
  have cnt: (T.biUnion f).card = 23 := by
    have eq: (T.biUnion f) = (W.erase q).biUnion id \ l := by
      ext p
      constructor
      · intro hp
        obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
        obtain ⟨nq,hl⟩ := mem_erase.mp ha
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nq,mem_of_mem_erase hl⟩,
          (mem_sdiff.mp pa).1⟩,(mem_sdiff.mp pa).2⟩
      intro hp
      obtain ⟨p',out⟩ := mem_sdiff.mp hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp p'
      obtain ⟨nq,aw⟩ := mem_erase.mp ha
      exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nq,mem_erase.mpr ⟨fun e => out (e ▸ pa),aw⟩⟩,
        mem_sdiff.mpr ⟨pa,out⟩⟩
    have ls': l ⊆ (W.erase q).biUnion id :=
      fun _ hy => mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨(mem_erase.mp qw).1.symm,hw.1⟩,hy⟩
    rw [eq,card_sdiff_of_subset ls',ls]
    have m: W.biUnion id = q ∪ (W.erase q).biUnion id := by
      change W.biUnion id = id q ∪ _
      rw [← biUnion_insert,insert_erase (mem_of_mem_erase qw)]
    have a := card_union_add_card_inter q ((W.erase q).biUnion id)
    rw [← m,hw.2.2.1] at a
    unfold Q_priv at q4
    rw [card_sdiff,inter_comm] at q4
    omega
  have info (m: F) (hm: m ∈ V) :
      18 ≤ ((T.erase m).biUnion f).card ∧ ¬ Disjoint m q := by
    have mt := vt hm
    have mw := mem_of_mem_erase (mem_of_mem_erase mt)
    have m4: (Q_priv W m).card = 4 :=
      (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hm))).2
    have inc: T.biUnion f ⊆ (T.erase m).biUnion f ∪ (Q_priv W m ∪ (m ∩ q)) := by
      intro p hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp hp
      by_cases e: a = m
      · subst a
        obtain ⟨pm,nl⟩ := mem_sdiff.mp pa
        by_cases pq: p ∈ q
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨pm,pq⟩))
        by_cases out: p ∈ (W.erase m).biUnion id
        · obtain ⟨a,ha,pa⟩ := mem_biUnion.mp out
          obtain ⟨nm,aw⟩ := mem_erase.mp ha
          have at': a ∈ T := mem_erase.mpr ⟨fun e => pq (e ▸ pa),
            mem_erase.mpr ⟨fun e => nl (e ▸ pa),aw⟩⟩
          exact mem_union_left _ (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨nm,at'⟩,
            mem_sdiff.mpr ⟨pa,nl⟩⟩)
        exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨pm,out⟩))
      exact mem_union_left _ (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨e,ha⟩,pa⟩)
    have ad := (card_le_card inc).trans (card_union_le _ _)
    have a := card_union_le (Q_priv W m) (m ∩ q)
    have lines := (hw.maximal h).1
    have b := (lines m mw).overlap (lines q (mem_of_mem_erase qw)) (mem_erase.mp mt).1
    have ub := card_biUnion_le_card_mul (T.erase m) f 6
      (fun t ht => bound t (mem_of_mem_erase ht))
    rw [card_erase_of_mem mt,tc] at ub
    refine ⟨by omega,fun d => ?_⟩
    have zero := disjoint_iff_inter_eq_empty.mp d
    have: (m ∩ q).card = 0 := card_eq_zero.mpr zero
    omega
  have large := fun a ha => (info a ha).1
  refine ⟨Q_two_large tc bound cnt vt large,fun m hm => (info m hm).2,?_⟩
  intro many m hm mc
  obtain ⟨n,hn,ne⟩ := exists_mem_ne (show 1 < V.card from many) m
  have eq: (m \ l).card = 6 :=
    (Q_biU_pair tc bound cnt (vt hn) (vt hm) ne.symm (large n hn) (large m hm)).1
  have := card_sdiff_add_card_inter m l
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l m q: F} {R: F} {W T V: D} {S: Point → D}

def QHot (X: F) (S: Point → D) (m: F): Prop :=
  (m.card = 6 ∧ (users X S m).card = 7) ∨
    (m.card = 7 ∧ (users X S m).card = 11)

structure QPack (X: F) (S: Point → D) (W: D) (l: F) (B: D): Prop where
  mem: l ∈ W
  sub: B ⊆ W.erase l
  inside: B ⊆ Q_four W
  small: ∀ q ∈ W, q.card = 4 → q ∈ B
  used: ∀ q ∈ B, Q_priv W q ⊆ users X S l
  shape :
    (l.card = 6 ∧ B.card = 1 ∧ ∀ q ∈ B,
      (∀ m ∈ (W.erase l).erase q, (m \ l).card ≤ 6) ∧
        ∀ m ∈ (W.erase l).erase q, ∀ y ∈ Q_priv W q, m ∉ S y) ∨
    (l.card = 7 ∧ B.card = 2 ∧ (∀ q ∈ W, q.card = 5 → q ∈ B) ∧
      ∃ T ⊆ W, l ∈ T ∧ T.card = 4 ∧ (T.biUnion id).card = 25 ∧
        T.biUnion id = X \ users X S l ∧ B = W \ T)

theorem Q_exists (h: Data X R S) (hw: Witness X R S l W) (hot: QHot X S l) :
    ∃ B, QPack X S W l B := by
  rcases hot with ⟨ls,us⟩ | ⟨ls,us⟩
  · obtain ⟨q,qw,four,inc,bound,low⟩ := six_spare h hw ls us
    refine ⟨{q},hw.1,singleton_subset_iff.mpr qw,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_of_mem_erase qw,four⟩),?_,?_,
      Or.inl ⟨ls,card_singleton _,?_⟩⟩
    · intro a aw ac
      rw [mem_singleton]
      by_contra ne
      have al: a ≠ l := by intro e; rw [e,ls] at ac; contradiction
      have b := (low a (mem_erase.mpr ⟨ne,mem_erase.mpr ⟨al,aw⟩⟩)).1
      omega
    · intro a ha
      rw [mem_singleton.mp ha]
      exact inc
    · intro a ha
      rw [mem_singleton.mp ha]
      exact ⟨bound,fun m hm => (low m hm).2⟩
  obtain ⟨T,tw,lt,tc,ts,te,bc,priv⟩ := eleven_structure h ls us hw
  have core := eleven_six h hw ls us tw lt tc te
  have force (a) (aw: a ∈ W) (sz: a.card ≤ 5): a ∈ W \ T := by
    refine mem_sdiff.mpr ⟨aw,fun at' => ?_⟩
    have ne: a ≠ l := by intro e; rw [e,ls] at sz; omega
    have ha := (core a (mem_erase.mpr ⟨ne,at'⟩)).1
    have: (a \ l).card ≤ a.card := card_le_card sdiff_subset
    omega
  refine ⟨W \ T,hw.1,?_,?_,(fun a aw eq => force a aw (by omega)),?_,
    Or.inr ⟨ls,bc,(fun a aw eq => force a aw eq.le),T,tw,lt,tc,ts,te,rfl⟩⟩
  · intro a ha
    obtain ⟨aw,nt⟩ := mem_sdiff.mp ha
    exact mem_erase.mpr ⟨fun e => nt (e.symm ▸ lt),aw⟩
  · intro a ha
    exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,(priv a ha).1⟩
  intro a ha y hy
  obtain ⟨aw,nt⟩ := mem_sdiff.mp ha
  obtain ⟨ya,out⟩ := mem_sdiff.mp hy
  by_contra no
  have sub: T ⊆ W.erase a := fun t ht =>
    mem_erase.mpr ⟨fun e => nt (e ▸ ht),tw ht⟩
  apply out
  apply biUnion_subset_biUnion_of_subset_left id sub
  rw [te]
  exact mem_sdiff.mpr ⟨((hw.maximal h).1 a aw).sub ya,no⟩

theorem Q_share_six (p: QPack X S W l T) (r: QPack X S W m V)
    (ne: l ≠ m) (qt: q ∈ T) (qv: q ∈ V)
    (none: ∀ a ∈ (W.erase l).erase q, ∀ y ∈ Q_priv W q, a ∉ S y): False := by
  have q4: (Q_priv W q).card = 4 := (mem_filter.mp (p.inside qt)).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q_priv W q).card by omega)
  have mq: m ≠ q := (mem_erase.mp (r.sub qv)).1.symm
  have mm := mem_erase.mpr ⟨mq,mem_erase.mpr ⟨ne.symm,r.mem⟩⟩
  exact none m mm y hy (mem_filter.mp (r.used q qv hy)).2

theorem Q_pack_disjoint (h: Data X R S) (hw: Witness X R S l W)
    (p: QPack X S W l T) (r: QPack X S W m V) (ne: l ≠ m): Disjoint T V := by
  refine disjoint_left.mpr ?_
  intro q qt qv
  rcases p.shape with ⟨_,_,low⟩ | ⟨ls,_,_,A,aw,la,ac,az,ae,ta⟩
  · exact Q_share_six p r ne qt qv (low q qt).2
  rcases r.shape with ⟨_,_,low⟩ | ⟨ms,_,_,B,bw,mb,bc,bz,be,vb⟩
  · exact Q_share_six r p ne.symm qv qt (low q qv).2
  rw [ta] at qt
  rw [vb] at qv
  exact Q_no_shared_spare h hw ne ls ms aw la ac az ae bw mb bc bz be qt qv

theorem Q_pack_upper (h: Data X R S) (hw: Witness X R S l W) {H: D}
    {B: F → D} (packs: ∀ m ∈ H, QPack X S W m (B m)) :
    ∑ m ∈ H, (B m).card ≤ (Q_four W).card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun m hm => (packs m hm).inside)
  intro a ha b hb ne
  have wa: Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
  exact Q_pack_disjoint h wa (packs a ha) (packs b hb) ne

theorem Q_four_six (h: Data X R S) (hw: Witness X R S l W)
    (p: QPack X S W l T) (ls: l.card = 6) :
    (Q_four W).card ≤ 4 ∧ (4 ≤ (Q_four W).card → l ∈ Q_four W) := by
  rcases p.shape with ⟨_,tc,low⟩ | ⟨lc,_⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    have aw := p.sub ha
    have a4: (Q_priv W a).card = 4 := (mem_filter.mp (p.inside ha)).2
    have bound := (Q_tails h hw ls aw a4 (low a ha).1).1
    have er: a ∈ (Q_four W).erase l := mem_erase.mpr ⟨(mem_erase.mp aw).1,p.inside ha⟩
    rw [card_erase_of_mem er] at bound
    by_cases lk: l ∈ Q_four W
    · rw [card_erase_of_mem lk] at bound
      exact ⟨by omega,fun _ => lk⟩
    rw [erase_eq_of_notMem lk] at bound
    exact ⟨by omega,by omega⟩
  omega

theorem Q_surplus (h: Data X R S) (hw: Witness X R S l W) {H: D}
    {B: F → D} (packs: ∀ m ∈ H, QPack X S W m (B m))
    (many: 4 ≤ H.card) :
    (Q_four W).card = 4 ∧ H = Q_four W ∧ ∀ m ∈ H, m.card = 6 := by
  have upper := Q_pack_upper h hw packs
  have cost (a: F) (ha: a ∈ H): 1 ≤ (B a).card := by
    rcases (packs a ha).shape with ⟨_,s,_⟩ | ⟨_,s,_⟩ <;> omega
  have lower := sum_le_sum cost
  rw [sum_const,smul_eq_mul] at lower
  have some: ∃ a ∈ H, a.card = 6 := by
    by_contra! no
    have all (a: F) (ha: a ∈ H): 2 ≤ (B a).card := by
      rcases (packs a ha).shape with ⟨s,_⟩ | ⟨_,s,_⟩
      · exact False.elim (no a ha s)
      exact s.ge
    have b := sum_le_sum all
    rw [sum_const,smul_eq_mul] at b
    have c: (Q_four W).card ≤ W.card := card_le_card (filter_subset _ _)
    have := hw.2.1
    omega
  obtain ⟨a,ha,ca⟩ := some
  have wa: Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
  have up := (Q_four_six h wa (packs a ha) ca).1
  have cnt: (Q_four W).card = 4 := by omega
  have six (a: F) (ha: a ∈ H): a.card = 6 := by
    rcases (packs a ha).shape with ⟨s,_⟩ | ⟨_,s,_⟩
    · exact s
    have d := sum_le_sum (s := H.erase a) (fun b hb => cost b (mem_of_mem_erase hb))
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at d
    rw [← add_sum_erase _ _ ha,s] at upper
    omega
  have sub: H ⊆ Q_four W := by
    intro b hb
    have wb: Witness X R S b W := ⟨(packs b hb).mem,hw.2⟩
    exact (Q_four_six h wb (packs b hb) (six b hb)).2 cnt.ge
  exact ⟨cnt,eq_of_subset_of_card_le sub (by omega),six⟩

theorem Q_crowded (h: Data X R S) (hw: Witness X R S l W)
    (p: QPack X S W l T) (lk: l ∈ Q_four W) (ls: l.card = 6)
    (cnt: (Q_four W).card = 4) :
    ∃ q ∈ Q_four W, q ≠ l ∧
      (∀ m ∈ (Q_four W).erase l, m ≠ q → ¬ Disjoint m q) ∧
      ∀ m ∈ (Q_four W).erase l, m ≠ q → m.card = 6 → Disjoint m l := by
  rcases p.shape with ⟨_,tc,low⟩ | ⟨lc,_⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
    have aw := p.sub ha
    have ak := p.inside ha
    have ne := (mem_erase.mp aw).1
    have a4: (Q_priv W a).card = 4 := (mem_filter.mp ak).2
    have c: 2 ≤ (((Q_four W).erase l).erase a).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,ak⟩),card_erase_of_mem lk,cnt]
    obtain ⟨_,meet,dis⟩ := Q_tails h hw ls aw a4 (low a ha).1
    exact ⟨a,ak,ne,fun m hm ma => meet m (mem_erase.mpr ⟨ma,hm⟩),
      fun m hm ma => dis c m (mem_erase.mpr ⟨ma,hm⟩)⟩
  omega

theorem Q_card (h: Data X R S) (hw: Witness X R S l W) {H: D}
    {B: F → D} (packs: ∀ m ∈ H, QPack X S W m (B m)): H.card ≤ 3 := by
  by_contra! many
  obtain ⟨cnt,e,six⟩ := Q_surplus h hw packs many
  subst H
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Q_four W).card by omega)
  have wa: Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
  obtain ⟨b,hb,ne,meet,_⟩ := Q_crowded h wa (packs a ha) ha (six a ha) cnt
  have wb: Witness X R S b W := ⟨(packs b hb).mem,hw.2⟩
  obtain ⟨c,_,_,_,dis⟩ := Q_crowded h wb (packs b hb) hb (six b hb) cnt
  have two: 1 < (((Q_four W).erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hb⟩),card_erase_of_mem ha,cnt]
    decide
  obtain ⟨m,hm,mc⟩ := exists_mem_ne two c
  obtain ⟨mb,ma⟩ := mem_erase.mp hm
  have mk := mem_of_mem_erase ma
  exact meet m ma mb (dis m (mem_erase.mpr ⟨mb,mk⟩) mc (six m mk))

theorem high_bounds (h: Data X R S) (hw: Witness X R S l W) :
    let H := W.filter fun m => (m.card = 6 ∧ (users X S m).card = 7) ∨
      (m.card = 7 ∧ (users X S m).card = 11)
    let K := W.filter fun m => m.card = 4
    H.card ≤ 3 ∧ (1 ≤ K.card → H.card ≤ 1) ∧
      (2 ≤ K.card → ∀ m ∈ H, m.card = 7 ∧ ∀ n ∈ W, n.card ≠ 5) := by
  intro H K
  have ex (m) (hm: m ∈ H): ∃ B, QPack X S W m B :=
    Q_exists h ⟨(mem_filter.mp hm).1,hw.2⟩ (mem_filter.mp hm).2
  choose! B packs using ex
  have take (m) (hm: m ∈ H): K ⊆ B m := by
    intro q hq
    exact (packs m hm).small q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  refine ⟨Q_card h hw packs,?_,?_⟩
  · intro low
    obtain ⟨q,hq⟩ := card_pos.mp low
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have wa: Witness X R S a W := ⟨(packs a ha).mem,hw.2⟩
    exact disjoint_left.mp (Q_pack_disjoint h wa (packs a ha) (packs b hb) ne)
      (take a ha hq) (take b hb hq)
  intro low m hm
  have c := card_le_card (take m hm)
  rcases (packs m hm).shape with ⟨_,sz,_⟩ | ⟨ms,sz,force,_⟩
  · omega
  have eq := eq_of_subset_of_card_le (take m hm) (by omega)
  refine ⟨ms,?_⟩
  intro n hn five
  have kn: n ∈ K := eq.symm ▸ force n hn five
  have four := (mem_filter.mp kn).2
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W: D} {S: Point → D} {x: Point}

def Hot (X: F) (S: Point → D) (m: F): Prop :=
  (m.card = 6 ∧ (users X S m).card = 7) ∨ (m.card = 7 ∧ (users X S m).card = 11)

noncomputable def fours (W: D): ℕ := (W.filter fun m => m.card = 4).card
noncomputable def active (S: Point → D) (x: Point): D :=
  if w: Special (S x) then w.choose else S x

noncomputable def ecost (X: F) (S: Point → D) (W: D) (l: F): ℕ :=
  if l.card = 4 then 2310 else if Hot X S l then (if l.card = 6 then 2940 else 3051)
  else if l.card = 7 ∨ (2 ≤ fours W ∧ l.card = 6) then 3593 else 3300

noncomputable def charge (X: F) (S: Point → D) (x: Point) (l: F): ℕ :=
  if Special (S x) then ecost X S (active S x) l else
    if l.card = 3 then 1980 else
    if 2 ≤ ((S x).filter fun t => t.card = 3).card then 2898 else 2745

theorem active_sub: active S x ⊆ S x := by
  unfold active
  split
  · next w => exact w.choose_spec.1
  exact Subset.rfl

theorem active_info (hx: Special (S x)) :
    (active S x).card = 6 ∧ ((active S x).biUnion id).card = 33 := by
  rw [active,dif_pos hx]
  exact hx.choose_spec.2

def Shapes (X: F) (S: Point → D) (W: D): Prop :=
  let H := W.filter (Hot X S)
  H.card ≤ 3 ∧ (1 ≤ fours W → H.card ≤ 1) ∧
    (2 ≤ fours W → ∀ m ∈ H, m.card = 7 ∧ ∀ n ∈ W, n.card ≠ 5)

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W V: D} {S: Point → D} {x: Point}

theorem regular_aux (h: Data X R S) (hx: x ∈ R) (reg: ¬ Special (S x)) :
    Saturated.regular S x := by
  refine ⟨fun W ws sz => fiveBound h hx ws sz,?_⟩
  intro W ws sz
  have b := union_lines_capacity h.gc (show W.card ≤ 7 by omega)
    (fun l hl => (h.cov x (sub h hx)).2.1 l (ws hl))
  rw [sz] at b
  simp only [tri] at b
  by_contra! big
  exact reg ⟨W,ws,sz,by omega⟩

theorem row_regular (h: Data X R S) (hx: x ∈ R) (reg: ¬ Special (S x)) :
    18450 ≤ ∑ l ∈ active S x, charge X S x l := by
  obtain ⟨sz,ls,co⟩ := h.cov x (sub h hx)
  have few: ((S x).filter fun l => l.card = 3).card ≤ 2 := by
    by_contra! many
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ _ from many)
    have st := ts.trans (filter_subset _ (S x))
    have a := remBound st (k := 3) (fun l hl => le_of_eq (mem_filter.mp (ts hl)).2)
    have b := h.four (S x \ T) (fun l hl => ls l (mem_sdiff.mp hl).1)
      (by rw [card_sdiff_of_subset st,sz,tc])
    rw [co,card_erase_of_mem (sub h hx),h.gc.1] at a
    omega
  rw [active,dif_neg reg]
  let v := if 2 ≤ ((S x).filter fun t => t.card = 3).card then 2898 else 2745
  have cg (l) (_hl: l ∈ S x) :
      v ≤ charge X S x l + (v - 1980) * (if l.card = 3 then 1 else 0) := by
    simp only [charge,reg,if_false,v]
    split_ifs <;> omega
  have s := sum_le_sum cg
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const,smul_eq_mul,sz] at s
  unfold v at s
  split at s <;> omega

noncomputable def paid (R: F) (S: Point → D) (l: F): F := users R (active S) l

theorem paid_sub: paid R S l ⊆ users R S l := by
  intro y hy
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨a,active_sub b⟩

theorem paid_X (h: Data X R S): paid R S l ⊆ users X S l := by
  intro y hy
  obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
  exact mem_filter.mpr ⟨sub h a,b⟩

theorem paid_witness (hx: x ∈ paid R S l) (sp: Special (S x)) :
    Witness X R S l (active S x) :=
  ⟨(mem_filter.mp hx).2,(active_info sp).1,(active_info sp).2,x,
    (mem_filter.mp hx).1,active_sub⟩

theorem off_paid (h: Data X R S) (hx: x ∈ paid R S l) :
    x ∈ X \ (active S x).biUnion id := by
  have ha := sub h (mem_filter.mp hx).1
  refine mem_sdiff.mpr ⟨ha,fun m => ?_⟩
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp m
  have bad: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,active_sub ht,xt⟩
  rw [(h.cov x ha).2.2] at bad
  exact notMem_erase _ _ bad

theorem witness_triple (h: Data X R S) (hw: Witness X R S l W) :
    (X \ W.biUnion id).card = 3 ∧ X \ W.biUnion id ⊆ users X S l := by
  have sz := hw.2.1
  obtain ⟨n,use⟩ := (hw.maximal h).off_users h.gc h.cov (by omega)
  rw [sz] at n
  exact ⟨n,fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx hw.1⟩⟩

theorem five_shared (h: Data X R S) (hw: Witness X R S l W) (hv: Witness X R S l V)
    (small: (users X S l).card ≤ 4): X \ W.biUnion id = X \ V.biUnion id := by
  obtain ⟨wc,ws⟩ := witness_triple h hw
  obtain ⟨vc,vs⟩ := witness_triple h hv
  have joint := card_le_card (union_subset ws vs)
  have cut := card_union_add_card_inter (X \ W.biUnion id) (X \ V.biUnion id)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((X \ W.biUnion id) ∩ (X \ V.biUnion id)).card by omega)
  have w := hw.2.1
  have v := hv.2.1
  have sw := (hw.maximal h).off_users h.gc h.cov (by omega) |>.2 y (mem_inter.mp hy).1
  have sv := (hv.maximal h).off_users h.gc h.cov (by omega) |>.2 y (mem_inter.mp hy).2
  have s := card_le_card (union_subset sw sv)
  have a := (h.cov y (mem_sdiff.mp (mem_inter.mp hy).1).1).1
  have := card_union_add_card_inter W V
  obtain ⟨T,t,tc⟩ := exists_subset_card_eq (show 4 ≤ (W ∩ V).card by omega)
  exact (fixed_three h hw (t.trans inter_subset_left) tc).trans
    (fixed_three h hv (t.trans inter_subset_right) tc).symm

theorem special_limit (h: Data X R S) (hw: Witness X R S l W)
    (uniq: ∀ V, Witness X R S l V → X \ W.biUnion id = X \ V.biUnion id) :
    ((paid R S l).filter fun x => Special (S x)).card ≤ 3 := by
  rw [← (witness_triple h hw).1]
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  rw [uniq _ (paid_witness a b)]
  exact off_paid h a

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W: D} {S: Point → D} {x: Point}

theorem charge_ord (reg: ¬ Special (S x)): charge X S x l ≤ 2898 := by
  simp only [charge,reg,if_false]
  split_ifs <;> omega

theorem total_cost {U: F} {f: Point → ℕ} {P: Point → Prop} [DecidablePred P]
    {a b: ℕ} (hb: a ≤ b)
    (one: ∀ y ∈ U, ¬ P y → f y ≤ a) (two: ∀ y ∈ U, P y → f y ≤ b) :
    ∑ y ∈ U, f y ≤ U.card * a + (U.filter P).card * (b-a) := by
  have aux (y) (hy: y ∈ U): f y ≤ a + (if P y then 1 else 0) * (b-a) := by
    by_cases t: P y
    · rw [if_pos t,one_mul]
      have := two y hy t
      omega
    rw [if_neg t,zero_mul,add_zero]
    exact one y hy t
  have c := sum_le_sum aux
  simp only [sum_add_distrib,← sum_mul,← card_filter,sum_const,smul_eq_mul] at c
  exact c

theorem six_cost (h: Data X R S) (hl: IsLine X l) (ls: l.card = 6) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 19800 := by
  let U := paid R S l
  have inc: U ⊆ users X S l := paid_X h
  have sz := card_le_card inc
  have lim := h.lim l hl
  simp only [ls,show (6:ℕ) ≠ 7 by decide, if_false,if_true] at lim
  change (∑ y ∈ U, charge X S y l) ≤ _
  by_cases high: (users X S l).card = 7
  · have hot: Hot X S l := Or.inl ⟨ls,high⟩
    by_cases seen: ∃ W, Witness X R S l W
    · obtain ⟨W,hw⟩ := seen
      have exceptional := special_limit h hw (fun V hv => by rw [six_unique h ls high hw hv])
      have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
        (by decide: 2745 ≤ 2940) (by
          intro y hy reg
          have reg' := regular_aux h (mem_filter.mp hy).1 reg
          have few := six_no_double h hw ls high (inc hy) reg'
          simp [charge,reg,ls,show ¬2 ≤ ((S y).filter fun t => t.card = 3).card by omega])
        (by intro y _ sp; simp [charge,sp,ecost,hot,ls])
      change (U.filter fun y => Special (S y)).card ≤ _ at exceptional
      omega
    have reg (y) (hy: y ∈ U): ¬ Special (S y) := fun sp => seen ⟨_,paid_witness hy sp⟩
    have few := Saturated.double_unique h.gc (fun u p => h.cap _ ⟨u,p,rfl⟩) h.cov hl ls high
    let P := fun y => 2 ≤ ((S y).filter fun m => m.card = 3).card
    have low: (U.filter P).card ≤ 1 := by
      refine (card_le_card ?_).trans few
      intro y hy
      obtain ⟨mem,two⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨inc mem,regular_aux h (mem_filter.mp mem).1 (reg y mem),two⟩
    have c := total_cost (U := U) (P := P) (f := fun y => charge X S y l)
      (by decide: 2745 ≤ 2898) (by
        intro y hy nd
        unfold P at nd
        simp [charge,reg y hy,ls,nd]) (fun y hy _ => charge_ord (reg y hy))
    omega
  by_cases rare: ∃ W, Witness X R S l W ∧ 2 ≤ fours W
  · obtain ⟨W,hw,n⟩ := rare
    have ex := special_limit h hw (fun V hv => by rw [six_unshared h hw hv ls n])
    change (U.filter fun y => Special (S y)).card ≤ _ at ex
    have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
      (by decide: 2898 ≤ 3593) (fun y _ reg => charge_ord reg)
      (by
        intro y _ sp
        simp only [charge,sp,if_true,ecost]
        split_ifs <;> omega)
    omega
  have a (y) (hy: y ∈ U): charge X S y l ≤ 3300 := by
    by_cases sp: Special (S y)
    · have no: ¬ 2 ≤ fours (active S y) := fun t => rare ⟨_,paid_witness hy sp,t⟩
      simp [charge, sp, ecost, no, ls, Hot, high]
    exact (charge_ord sp).trans (by decide)
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul] at c
  omega

theorem five_cost (h: Data X R S) (hl: IsLine X l) (ls: l.card = 5) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 12870 := by
  let U := paid R S l
  have subU: U ⊆ users X S l := paid_X h
  rcases U.eq_empty_or_nonempty with e|⟨y,hy⟩
  · change (∑ y ∈ U, _) ≤ _
    simp [e]
  have small := h.lim5 hl ls (paid_sub hy)
  have size := (card_le_card subU).trans small
  have bd: (U.filter fun y => Special (S y)).card ≤ 3 := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.filter fun y => Special (S y)).card by omega)
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have hw: Witness X R S l (active S x) := paid_witness a b
    exact (not_le.mpr big) (special_limit h hw (fun _ hv => five_shared h hw hv small))
  have c := total_cost (U := U) (P := fun y => Special (S y)) (f := fun y => charge X S y l)
    (by decide: 2898 ≤ 3300) (fun y _ reg => charge_ord reg)
    (by intro y _ sp; simp [charge,sp,ecost,Hot,ls])
  change (∑ y ∈ U, charge X S y l) ≤ _
  omega

theorem four_cost (h: Data X R S) (hl: IsLine X l) (ls: l.card = 4) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 6930 := by
  let U := paid R S l
  have subU: U ⊆ users X S l := paid_X h
  have small := h.lim l hl
  simp [ls] at small
  have size := (card_le_card subU).trans small
  change (∑ y ∈ U, charge X S y l) ≤ _
  by_cases few: U.card ≤ 2
  · have a (y) (_hy: y ∈ U): charge X S y l ≤ 2898 := by
      by_cases sp: Special (S y)
      · simp [charge,sp,ecost,ls]
      exact charge_ord sp
    have c := sum_le_sum a
    rw [sum_const,smul_eq_mul] at c
    omega
  have a (y) (hy: y ∈ U): charge X S y l ≤ 2310 := by
    have sp: Special (S y) := by
      by_contra reg
      obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
      exact few ((card_le_card paid_sub).trans ((regular h a reg b).2 ls))
    simp [charge,sp,ecost,ls]
  have c := sum_le_sum a
  rw [sum_const,smul_eq_mul] at c
  omega

theorem short_cost (h: Data X R S) (hl: IsLine X l) (ls: l.card ≤ 3) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 990 * weight l := by
  have ok (y) (hy: y ∈ paid R S l): l.card = 3 ∧ charge X S y l = 1980 := by
    obtain ⟨a,b⟩ := mem_filter.mp (paid_sub hy)
    have reg: ¬ Special (S y) := by
      intro sp
      have := (sixBound h a active_sub (active_info sp).1 (active_info sp).2).1 l (mem_filter.mp hy).2
      omega
    have eq := le_antisymm ls (regular h a reg b).1
    exact ⟨eq,by simp [charge,reg,eq]⟩
  rcases (paid R S l).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · simp [e]
  have eq := (ok y hy).1
  have n := (card_le_card (paid_sub (S:=S) (R:=R) (l:=l))).trans (smallThree h hl eq)
  have c := sum_le_sum (s := paid R S l) (fun t ht => (ok t ht).2.le)
  rw [sum_const,smul_eq_mul] at c
  simp [weight,hit,eq]
  omega
end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X: F} {R: F} {W: D} {S: Point → D} {x: Point}

theorem row_special (h: Data X R S) (hx: x ∈ R) (sp: Special (S x))
    (shape: Shapes X S (active S x)) :
    18450 ≤ ∑ l ∈ active S x, charge X S x l := by
  simp only [charge,sp,if_true]
  let U := active S x
  have us: U ⊆ S x := active_sub
  obtain ⟨sz,big⟩ := active_info sp
  change U.card = 6 at sz
  change (U.biUnion id).card = 33 at big
  change 18450 ≤ ∑ l ∈ U, ecost X S U l
  obtain ⟨lo,few⟩ := sixBound h hx us sz big
  have up (l) (hl: l ∈ U) := h.cap l ((h.cov x (sub h hx)).2.1 l (us hl))
  change Shapes X S U at shape
  obtain ⟨hot3,hot1,only7⟩ := shape
  unfold fours at hot1 only7
  by_cases two: 2 ≤ (U.filter fun l => l.card = 4).card
  · have budget (l) (hl: l ∈ U) :
        l.card + 3 * (if l.card = 4 then 1 else 0) + 2 * (if l.card = 5 then 1 else 0) ≤ 7 := by
      have := up l hl
      split_ifs <;> omega
    have sum := sum_le_sum budget
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at sum
    have count := card_biUnion_le (s := U) (t := id)
    simp only [id_eq,big] at count
    have nf: (U.filter fun l => l.card = 5).card ≤ 1 := by omega
    have alt: (U.filter (Hot X S)).card = 0 ∨ (U.filter fun l => l.card = 5).card = 0 := by
      rcases (U.filter (Hot X S)).eq_empty_or_nonempty with he | ⟨m,hm⟩
      · exact Or.inl (by rw [he,card_empty])
      exact Or.inr (card_eq_zero.mpr (filter_eq_empty_iff.mpr (only7 two m hm).2))
    have pc (l) (hl: l ∈ U) :
        3593 ≤ ecost X S U l + 1283 * (if l.card = 4 then 1 else 0) +
          293 * (if l.card = 5 then 1 else 0) + 542 * (if Hot X S l then 1 else 0) := by
      have a := lo l hl
      have b := up l hl
      have c: Hot X S l → l.card = 7 := fun h' => (only7 two l (mem_filter.mpr ⟨hl,h'⟩)).1
      have f: 2 ≤ fours U := two
      by_cases hu: Hot X S l
      · have seven := c hu
        simp only [ecost,hu,if_true,seven]
        norm_num
      · simp only [ecost,f,true_and, hu, if_false]
        split_ifs <;> omega
    have hot := hot1 (by omega)
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at c
    change 6 * 3593 ≤ (∑ l ∈ U, ecost X S U l) +
      1283 * (U.filter fun l => l.card = 4).card + 293 * (U.filter fun l => l.card = 5).card +
      542 * (U.filter (Hot X S)).card at c
    omega
  · have pc (l) (_hl: l ∈ U) :
        3300 ≤ ecost X S U l + 990 * (if l.card = 4 then 1 else 0) +
          360 * (if Hot X S l then 1 else 0) := by
      unfold ecost
      split_ifs <;> omega
    have c := sum_le_sum pc
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← card_filter, sz] at c
    change 6 * 3300 ≤ (∑ l ∈ U, ecost X S U l) +
      990 * (U.filter fun l => l.card = 4).card +
      360 * (U.filter (Hot X S)).card at c
    omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {S: Point → D}

theorem seven_paid_split (h: Data X R S) :
    (paid R S l).card + (users (X \ R) S l).card ≤ (users X S l).card := by
  have dis: Disjoint (paid R S l) (users (X \ R) S l) :=
    disjoint_left.mpr fun y a b =>
      (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_filter.mp a).1
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  exact union_subset (paid_X h) fun y hy =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩

theorem eleven_paid_bound (h: Data X R S) (ls: l.card = 7)
    (us: (users X S l).card = 11) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ (paid R S l).card * 2898 + 459 := by
  have few: ((paid R S l).filter fun x => Special (S x)).card ≤ 3 := by
    rcases ((paid R S l).filter fun x => Special (S x)).eq_empty_or_nonempty with e | non
    · rw [e,card_empty]
      decide
    obtain ⟨x,hx⟩ := non
    obtain ⟨xp,spec⟩ := mem_filter.mp hx
    have hw := paid_witness (X := X) xp spec
    refine special_limit h hw fun V hv => ?_
    rw [eleven_unique h ls us hw hv]
  have hot: Hot X S l := Or.inr ⟨ls,us⟩
  have point (x) (_hx: x ∈ paid R S l) :
      charge X S x l ≤ 2898 + 153 * (if Special (S x) then 1 else 0) := by
    simp only [charge,ecost,hot,if_true,ls]
    split_ifs <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at b
  omega

theorem seven_cost (h: Data X R S) (hl: IsLine X l) (ls: l.card = 7) :
    (∑ y ∈ paid R S l, charge X S y l) ≤ 27720 +
      (if (users (X \ R) S l).card ≤ 1 then 1719 else 0) +
      (if (users (X \ R) S l).card = 0 then 2898 else 0) := by
  have both := seven_paid_split (l := l) h
  by_cases hot: (users X S l).card = 11
  · have hi := eleven_paid_bound h ls hot
    split_ifs <;> omega
  have cap := h.lim l hl
  rw [if_pos ls] at cap
  have bad := no_ten h hl ls
  have point (x) (_hx: x ∈ paid R S l): charge X S x l ≤ 3593 := by
    simp only [charge,ecost,ls]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  split_ifs <;> omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W: D} {S: Point → D} {x: Point}

noncomputable def fee (B: F) (S: Point → D) (l: F) :=
  (if (users B S l).card ≤ 1 then 1719 else 0) +
  (if (users B S l).card = 0 then 2898 else 0)

theorem external_cost (h: Data X R S) (hl: IsLine X l) :
    (∑ x ∈ paid R S l, charge X S x l) ≤ 990 * weight l +
      (if l.card = 7 then fee (X \ R) S l else 0) := by
  have c := h.cap l hl
  by_cases small: l.card ≤ 3
  · exact (short_cost h hl small).trans (Nat.le_add_right _ _)
  rcases (show l.card = 4 ∨ l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a|a
  · simpa [weight,hit,a] using four_cost h hl a
  · simpa [weight,hit,a] using five_cost h hl a
  · simpa [weight,hit,a] using six_cost h hl a
  simpa [weight,hit,a,fee,add_assoc] using seven_cost h hl a

theorem account (h: Data X R S) :
    (∑ l ∈ XM.traces X, ∑ x ∈ paid R S l, charge X S x l) =
      ∑ x ∈ R, ∑ l ∈ active S x, charge X S x l := by
  simp only [paid,users,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have ss: active S x ⊆ XM.traces X := fun l hl =>
    XM.trace_mem.mpr ((h.cov x (sub h hx)).2.1 l (active_sub hl))
  rw [← sum_filter,filter_mem_eq_inter, inter_eq_right.mpr ss]

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {R: F} {W: D} {S: Point → D} {x: Point}

theorem charge_row (h: Data X R S) (hx: x ∈ R) :
    18450 ≤ ∑ l ∈ active S x, charge X S x l := by
  by_cases sp: Special (S x)
  · obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (active S x).card by rw [(active_info sp).1]; decide)
    have hw: Witness X R S m (active S x) := paid_witness (mem_filter.mpr ⟨hx,hm⟩) sp
    apply row_special h hx sp
    have eq: (active S x).filter (Hot X S) = (active S x).filter (fun m =>
        (m.card = 6 ∧ (users X S m).card = 7) ∨ (m.card = 7 ∧ (users X S m).card = 11)) := by
      ext m
      simp only [mem_filter,Hot]
    unfold Shapes
    rw [eq]
    exact high_bounds h hw
  exact row_regular h hx sp

theorem side_slack (h: Data X R S) (hl: IsLine X l)
    (sz: 3 ≤ l.card) (many: 3 ≤ (users (X \ R) S l).card) :
    (∑ x ∈ paid R S l, charge X S x l) + 1980 ≤ 990 * weight l := by
  have both := seven_paid_split (l := l) h
  have point (x) (_hx: x ∈ paid R S l): charge X S x l ≤ 3593 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  have lim := h.lim l hl
  have cap := h.cap l hl
  by_cases ls: l.card = 7
  · have ne := no_ten h hl ls
    rw [if_pos ls] at lim
    have pr: weight l = 28 := by simp [weight,hit,ls]
    rw [pr]
    by_cases hot: (users X S l).card = 11
    · have c := eleven_paid_bound h ls hot
      omega
    omega
  generalize (∑ x ∈ paid R S l, charge X S x l) = z at b ⊢
  rcases (show l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 by omega) with a|a|a|a <;>
    simp [weight,hit,a] at lim ⊢ <;> omega

noncomputable def extra (X: F) (S: Point → D) (x: Point) :=
  (∑ l ∈ active S x, charge X S x l) - 18450

theorem charging (h: Data X R S) :
    18450 * R.card + (∑ x ∈ R, extra X S x) ≤
      ∑ l ∈ XM.traces X, ∑ x ∈ paid R S l, charge X S x l := by
  have lower := sum_le_sum (s := R) (fun x hx =>
    show 18450 + extra X S x ≤ ∑ l ∈ active S x, charge X S x l from by
      unfold extra
      have := charge_row h hx
      omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← account h] at lower
  exact lower

def Outside (C: D) (l: F): Prop := l ∉ C ∧ l.card = 7

theorem mixed (h: Data X R S) {C T: D} (car: ∀ l ∈ C, IsLine X l)
    (side: ∀ l ∈ T, IsLine X l ∧ l ∉ C ∧ 3 ≤ l.card ∧ 3 ≤ (users (X \ R) S l).card) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) + 1980 * T.card ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  have cap: XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget: (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs: C ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (car l hl)
  have ts: T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl: l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) + (if l ∈ C then 990 * weight l else 0) +
          (if l ∈ T then 1980 else 0) ≤
        990 * weight l + (if l ∈ C then ∑ x ∈ paid R S l, charge X S x l else 0) +
          (if Outside C l then fee (X \ R) S l else 0) := by
    by_cases lt: l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_slack h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc: l ∈ C
    · rw [if_pos lc,if_pos lc]
      omega
    simpa [lc,Outside] using external_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum, sum_const, smul_eq_mul] at bd
  have arith (a b d e f i j k: ℕ)
      (q: a ≤ 623) (r: 18450 * b + d ≤ e)
      (s: e + 990 * f + i * 1980 ≤ 990 * a + j + k) :
      18450 * b + d + 990 * f + 1980 * i ≤ 616770 + j + k := by omega
  exact arith _ _ _ _ _ _ _ _ budget (charging h) bd

theorem mixed_plain (h: Data X R S) {C: D} (car: ∀ l ∈ C, IsLine X l) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  simpa using mixed h (T := ∅) car (by simp)

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

structure Carrier (X: F) (C: D): Prop where
  lines: ∀ l ∈ C, IsLine X l
  five: C.card = 5
  thirty: (C.biUnion id).card = 30

variable {X R l: F} {C W: D} {S: Point → D} {x: Point}

theorem Carrier.sub (c: Carrier X C): C.biUnion id ⊆ X :=
  biUnion_subset.mpr fun _ ht => (c.lines _ ht).sub

theorem Carrier.maximal (c: Carrier X C): MaxUnion X C :=
  ⟨c.lines,by rw [c.thirty,c.five]; decide⟩

theorem Carrier.core (h: Data X R S) (c: Carrier X C): R ⊆ C.biUnion id :=
  h.core _ c.lines c.five c.thirty

theorem Carrier.cover (h: Data X R S) (c: Carrier X C) :
    ∀ y ∈ X \ C.biUnion id, C ⊆ S y :=
  (c.maximal.off_users h.gc h.cov (by rw [c.five]; decide)).2

theorem Carrier.out_count (h: Data X R S) (c: Carrier X C) :
    (X \ C.biUnion id).card = 6 := by
  rw [card_sdiff_of_subset c.sub,h.gc.1,c.thirty]

theorem Carrier.priv (h: Data X R S) (c: Carrier X C) (hl: l ∈ C) :
    5 ≤ (l \ (C.erase l).biUnion id).card := by
  have b := h.four (C.erase l) (fun t ht => c.lines _ (mem_of_mem_erase ht))
    (by rw [card_erase_of_mem hl,c.five])
  have e: l ∪ (C.erase l).biUnion id = C.biUnion id := by
    change id l ∪ _ = _
    rw [← biUnion_insert,insert_erase hl]
  have u := card_union_add_card_inter l ((C.erase l).biUnion id)
  rw [e,c.thirty] at u
  rw [card_sdiff,inter_comm]
  omega

theorem Carrier.share (h: Data X R S) (c: Carrier X C) (hx: x ∈ R) :
    (S x ∩ C).card ≤ 3 := by
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp (c.core h hx)
  have ml := c.lines _ hm
  have co := h.cov x (h.sub hx)
  have ms: m ∉ S x := by
    intro mm
    have t: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨m,mm,xm⟩
    rw [co.2.2] at t
    exact notMem_erase _ _ t
  let P := m \ (C.erase m).biUnion id
  have inc: P.erase x ⊆ (S x \ C).biUnion (fun t => m ∩ t) := by
    intro y hy
    obtain ⟨ne,yp⟩ := mem_erase.mp hy
    obtain ⟨ym,out⟩ := mem_sdiff.mp yp
    have ys: y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,ml.sub ym⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ys
    have nt: t ≠ m := fun e => ms (e ▸ ht)
    have no: t ∉ C := fun tc => out (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨nt,tc⟩,yt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,no⟩,mem_inter.mpr ⟨ym,yt⟩⟩
  have count := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    ml.overlap (co.2.1 _ (mem_sdiff.mp ht).1) fun e => ms (e.symm ▸ (mem_sdiff.mp ht).1))
  have sz: 5 ≤ P.card := c.priv h hm
  have lower: P.card ≤ (P.erase x).card + 1 := by
    by_cases xp: x ∈ P
    · rw [card_erase_of_mem xp]
      omega
    rw [erase_eq_of_notMem xp]
    omega
  rw [card_sdiff,inter_comm,co.1] at count
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial Module
open scoped Classical
variable {X l: F} {Z: F} {R W T: D} {S: Point → D}

theorem eleven_fourset (h: Data X Z S) (lines: ∀ t ∈ W, IsLine X t)
    (ls: l.card = 7) (us: (users X S l).card = 11)
    (tw: T ⊆ W) (lt: l ∈ T) (tc: T.card = 4)
    (eq: T.biUnion id = X \ users X S l) :
    ∀ m ∈ T.erase l, (m \ l).card = 6 ∧ (m \ (T.erase m).biUnion id) = m \ l := by
  have hl := lines l (tw lt)
  let Z := X \ (l ∪ users X S l)
  have c: Z.card = 18 := by
    have z := nonuser_card h.gc h.cov hl
    unfold Z; omega
  intro m hm
  obtain ⟨ne,mt⟩ := mem_erase.mp hm
  have upper: (m \ l).card ≤ 6 := by
    have inc: m \ l ⊆ Z ∩ m := by
      intro p hp
      obtain ⟨pm,pl⟩ := mem_sdiff.mp hp
      have pu: p ∈ T.biUnion id := mem_biUnion.mpr ⟨m,mt,pm⟩
      rw [eq] at pu
      obtain ⟨px,nu⟩ := mem_sdiff.mp pu
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩,pm⟩
    exact (card_le_card inc).trans (eleven_trace_cap h hl ls us m (lines m (tw mt)))
  let B := (T.erase l).erase m
  have bc: B.card = 2 := by
    unfold B
    rw [card_erase_of_mem hm,card_erase_of_mem lt,tc]
  have small (t) (ht: t ∈ B): (Z ∩ t).card ≤ 6 :=
    eleven_trace_cap h hl ls us t (lines t (tw (mem_of_mem_erase (mem_of_mem_erase ht))))
  have b := card_biUnion_le_card_mul B (fun t => Z ∩ t) 6 small
  let U := (T.erase m).biUnion id
  have inc: Z ⊆ (m \ U) ∪ B.biUnion (fun t => Z ∩ t) := by
    intro p hp
    obtain ⟨px,out⟩ := mem_sdiff.mp hp
    have pl: p ∉ l := fun hl => out (mem_union_left _ hl)
    by_cases pu: p ∈ U
    · obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pu
      have tl: t ≠ l := fun e => pl (e ▸ (show p ∈ t from pt))
      have tb: t ∈ B := mem_erase.mpr ⟨(mem_erase.mp ht).1,
        mem_erase.mpr ⟨tl,(mem_erase.mp ht).2⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,tb,mem_inter.mpr ⟨hp,pt⟩⟩)
    have pt: p ∈ T.biUnion id := by
      rw [eq]
      exact mem_sdiff.mpr ⟨px,fun hu => out (mem_union_right _ hu)⟩
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pt
    have tm: t = m := by
      by_contra n
      exact pu (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨n,ht⟩,pt⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨tm ▸ (show p ∈ t from pt),pu⟩)
  have low := (card_le_card inc).trans (card_union_le _ _)
  have sub: m \ U ⊆ m \ l := sdiff_subset_sdiff Subset.rfl
    (fun _ hp => mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,lt⟩,hp⟩)
  have middle := card_le_card sub
  have hi: (m \ l).card ≤ (m \ U).card := by omega
  exact ⟨by omega,eq_of_subset_of_card_le sub hi⟩

theorem eleven_carrier (h: Data X Z S) (car: Carrier X R)
    (lr: l ∈ R) (ls: l.card = 7) (us: (users X S l).card = 11) :
    ∃ q ∈ R, q ≠ l ∧ ((R.erase q).biUnion id = X \ users X S l) ∧
      (q \ (R.erase q).biUnion id).card = 5 ∧
      users (R.biUnion id) S l = q \ (R.erase q).biUnion id ∧
      ∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧
        m \ ((R.erase q).erase m).biUnion id = m \ l := by
  have hl := car.lines l lr
  have cap: Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  obtain ⟨P,d,van,_⟩ := eleven_cubic h.gc cap h.cov hl ls us
  have np: P ≠ 0 := fun e => by rw [e] at d; simp at d
  have rk: finrank ℝ (I (X \ (l ∪ users X S l)) 4) = 3 := by
    rcases seven_caps h.gc cap h.cov hl ls (by omega) with
      ⟨_,_,_,_,_,bad⟩ | ⟨_,_,good,_⟩ | ⟨bad,_⟩
    · omega
    · exact good
    · omega
  obtain ⟨u,hu⟩ := eqs_exist X
  have lines: ∀ t ∈ R.erase l, IsLine X t := fun t ht => car.lines t (mem_of_mem_erase ht)
  have fac: P ∣ lp u (R.erase l) := by
    apply saturated_dvd (d := 1) (n := 4) np (by omega) van rk
    · have s := partner_product (D := R.erase l) (u := u)
        (fun t ht => (hu t (lines t ht)).1)
      exact s.le.trans (by rw [card_erase_of_mem lr,car.five])
    intro p hp
    obtain ⟨px,no⟩ := mem_sdiff.mp hp
    have pa: p ∈ R.biUnion id := by
      by_contra na
      exact no (mem_union_right _ (mem_filter.mpr ⟨px,car.cover h p (mem_sdiff.mpr ⟨px,na⟩) lr⟩))
    obtain ⟨m,hm,pm⟩ := mem_biUnion.mp pa
    have ne: m ≠ l := fun e => no (mem_union_left _ (e ▸ (show p ∈ m from pm)))
    exact (hu.zero lines px).mpr (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ne,hm⟩,pm⟩)
  obtain ⟨G,gs,g,on,_⟩ := hu.split lines fac
  let T := insert l G
  have tr: T ⊆ R := insert_subset_iff.mpr ⟨lr,gs.trans (erase_subset ..)⟩
  have tc: T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (fun hl => notMem_erase _ _ (gs hl)),g,d]
  have lt: l ∈ T := mem_insert_self ..
  have hi := h.four T (fun t ht => car.lines t (tr ht)) tc.le
  have inc: X \ users X S l ⊆ T.biUnion id := by
    intro p hp
    obtain ⟨px,nu⟩ := mem_sdiff.mp hp
    unfold T
    rw [biUnion_insert,id_eq]
    by_cases pl: p ∈ l
    · exact mem_union_left _ pl
    exact mem_union_right _ ((on p px).mp (van p
      (mem_sdiff.mpr ⟨px,fun z => (mem_union.mp z).elim pl nu⟩)))
  have cnt: (X \ users X S l).card = 25 := by
    have incU: users X S l ⊆ X := filter_subset _ _
    rw [card_sdiff_of_subset incU,h.gc.1,us]
  have eq := eq_of_subset_of_card_le inc (hi.trans cnt.ge)
  have full: (T.biUnion id).card = 25 := eq ▸ cnt
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (R \ T).card = 1 by
    rw [card_sdiff_of_subset tr,car.five,tc])
  obtain ⟨qr,qt⟩ := mem_sdiff.mp (show q ∈ R \ T by rw [hq];simp)
  have te: T = R.erase q :=
    eq_of_subset_of_card_le (fun t ht =>
      mem_erase.mpr ⟨fun a => qt (a ▸ ht),tr ht⟩)
      (by rw [card_erase_of_mem qr,car.five,tc])
  refine ⟨q,qr,fun e => qt (e.symm ▸ lt),?_⟩
  rw [← te]
  have all: R.biUnion id = q ∪ T.biUnion id := by
    change R.biUnion id = id q ∪ T.biUnion id
    rw [te,← biUnion_insert,insert_erase qr]
  have pc: (q \ T.biUnion id).card = 5 := by
    have a := card_union_add_card_inter q (T.biUnion id)
    rw [← all, car.thirty] at a
    rw [card_sdiff,inter_comm]
    omega
  refine ⟨eq.symm,pc,?_,eleven_fourset h car.lines ls us tr lt tc eq.symm⟩
  ext p
  constructor
  · intro hp
    obtain ⟨pa,used⟩ := mem_filter.mp hp
    have pu: p ∈ users X S l := mem_filter.mpr ⟨car.sub pa,used⟩
    have out: p ∉ T.biUnion id := by
      rw [← eq]; exact fun z => (mem_sdiff.mp z).2 pu
    rw [all] at pa
    exact mem_sdiff.mpr ⟨(mem_union.mp pa).resolve_right out,out⟩
  intro hp
  obtain ⟨pq,out⟩ := mem_sdiff.mp hp
  have pa: p ∈ R.biUnion id := mem_biUnion.mpr ⟨q,qr,pq⟩
  have pu: p ∈ users X S l := by
    by_contra no
    exact out (inc (mem_sdiff.mpr ⟨car.sub pa,no⟩))
  exact mem_filter.mpr ⟨pa,(mem_filter.mp pu).2⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X l: F} {Z: F} {R W: D} {S: Point → D} {x: Point}

theorem witness_inside (h: Data X Z S) (car: Carrier X R)
 (hw: Witness X Z S l W) :
    X \ W.biUnion id ⊆ R.biUnion id := by
  intro y hy
  by_contra out
  have ys := (hw.maximal h).off_users h.gc h.cov (by rw [hw.2.1]; decide) |>.2 y hy
  have u := card_le_card (union_subset ys (car.cover h y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,out⟩)))
  obtain ⟨_,w,_,z,hz,ws⟩ := hw
  have i := card_le_card (inter_subset_inter ws (Subset.rfl: R ⊆ R))
  have e := card_union_add_card_inter W R
  have a := car.share h hz
  have b := (h.cov y (mem_sdiff.mp hy).1).1
  have c := car.five
  omega

theorem no_hot_carrier_witness (h: Data X Z S) (car: Carrier X R)

    (lr: l ∈ R) (ls: l.card = 7) (us: (users X S l).card = 11)
    (hw: Witness X Z S l W): False := by
  obtain ⟨q,qr,_,_,_,eq,_⟩ := eleven_carrier h car lr ls us
  have mw := hw.maximal h
  have inc: X ⊆ (insert q W).biUnion id := by
    rw [biUnion_insert,id_eq]
    intro y hy
    by_cases yw: y ∈ W.biUnion id
    · exact mem_union_right _ yw
    have miss := mem_sdiff.mpr ⟨hy,yw⟩
    have ya := witness_inside h car hw miss
    have used := (witness_triple h hw).2 miss
    have yu: y ∈ users (R.biUnion id) S l :=
      mem_filter.mpr ⟨ya,(mem_filter.mp used).2⟩
    rw [eq] at yu
    exact mem_union_left _ (mem_sdiff.mp yu).1
  have low := card_le_card inc
  rw [h.gc.1] at low
  have nq: q ∉ W := by
    intro qw
    rw [insert_eq_of_mem qw,hw.2.2.1] at low
    omega
  have sz: (insert q W).card = 7 := by rw [card_insert_of_notMem nq,hw.2.1]
  have cap := union_lines_capacity h.gc sz.le (by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact car.lines _ qr
    exact mw.1 _ ha)
  rw [sz] at cap
  change _ + 1 ≤ 36 at cap
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l: F} {C W: D} {S: Point → D} {x: Point}

theorem Carrier.users_inside (h: Data X R S) (c: Carrier X C) (hl: l ∈ C) :
    (users (C.biUnion id) S l).card + 6 ≤ (users X S l).card := by
  have inc: users (C.biUnion id) S l ∪ (X \ C.biUnion id) ⊆ users X S l := by
    refine union_subset ?_ (fun _ hy => mem_filter.mpr ⟨(mem_sdiff.mp hy).1,c.cover h _ hy hl⟩)
    exact fun _ hy => mem_filter.mpr ⟨c.sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have dis: Disjoint (users (C.biUnion id) S l) (X \ C.biUnion id) :=
    disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 (mem_filter.mp hy).1
  have sz := card_le_card inc
  rw [card_union_of_disjoint dis,c.out_count h] at sz
  exact sz

theorem Carrier.paid_split (h: Data X R S) (c: Carrier X C) (hl: l ∈ C) :
    (paid R S l).card + (users (C.biUnion id \ R) S l).card + 6 ≤ (users X S l).card := by
  have inc: paid R S l ∪ users (C.biUnion id \ R) S l ⊆ users (C.biUnion id) S l := by
    refine union_subset ?_ (fun _ hy =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩)
    exact fun _ hy => mem_filter.mpr ⟨c.core h (mem_filter.mp hy).1,active_sub (mem_filter.mp hy).2⟩
  have dis: Disjoint (paid R S l) (users (C.biUnion id \ R) S l) :=
    disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hy).1
  rw [← card_union_of_disjoint dis]
  exact (Nat.add_le_add (card_le_card inc) (Nat.le_refl 6)).trans (c.users_inside h hl)

theorem Carrier.six_regular (h: Data X R S) (c: Carrier X C) (hl: l ∈ C)
    (sz: l.card = 6) (hy: x ∈ paid R S l): ¬ Special (S x) := by
  intro sp
  have hw: Witness X R S l (active S x) := paid_witness hy sp
  obtain ⟨n,w⟩ := witness_triple h hw
  have inc: X \ (active S x).biUnion id ⊆ users (C.biUnion id) S l :=
    fun _ hz => mem_filter.mpr ⟨witness_inside h c hw hz,(mem_filter.mp (w hz)).2⟩
  have lo := card_le_card inc
  have hi := c.users_inside h hl
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  omega

theorem Carrier.five_cost (h: Data X R S) (c: Carrier X C) (hl: l ∈ C)
    (sz: l.card = 5): (∑ y ∈ paid R S l, charge X S y l) = 0 := by
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  have pay := c.paid_split h hl
  have e := card_eq_zero.mp (show (paid R S l).card = 0 by omega)
  rw [e,sum_empty]

theorem Carrier.six_cost (h: Data X R S) (c: Carrier X C) (hl: l ∈ C)
    (sz: l.card = 6): (∑ y ∈ paid R S l, charge X S y l) +
      2898 * (users (C.biUnion id \ R) S l).card ≤ 2898 := by
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  have pay := c.paid_split h hl
  have b := sum_le_sum (s := paid R S l) (fun y hy =>
    charge_ord (X := X) (l := l) (c.six_regular h hl sz hy))
  rw [sum_const,smul_eq_mul] at b
  omega

theorem Carrier.seven_hot (h: Data X R S) (c: Carrier X C) (hl: l ∈ C)
    (sz: l.card = 7) (us: (users X S l).card = 11) :
    (∑ y ∈ paid R S l, charge X S y l) + 2898 * (users (C.biUnion id \ R) S l).card ≤ 14490 := by
  have pay := c.paid_split h hl
  have reg (y) (hy: y ∈ paid R S l): ¬ Special (S y) :=
    fun sp => no_hot_carrier_witness h c hl sz us (paid_witness hy sp)
  have b := sum_le_sum (s := paid R S l) (fun y hy =>
    charge_ord (X := X) (l := l) (reg y hy))
  rw [sum_const,smul_eq_mul] at b
  omega

theorem Carrier.seven_cold (h: Data X R S) (c: Carrier X C) (hl: l ∈ C)
    (sz: l.card = 7) (us: (users X S l).card ≠ 11) :
    (∑ y ∈ paid R S l, charge X S y l) + 3593 * (users (C.biUnion id \ R) S l).card ≤ 10779 := by
  have pay := c.paid_split h hl
  have n := no_ten h (c.lines _ hl) sz
  have lim := h.lim l (c.lines _ hl)
  rw [if_pos sz] at lim
  have top (y) (_hy: y ∈ paid R S l): charge X S y l ≤ 3593 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum top
  rw [sum_const,smul_eq_mul] at b
  omega

noncomputable def price (X: F) (S: Point → D) (l: F): ℕ :=
  if l.card = 7 then (if (users X S l).card = 11 then 14490 else 10779)
  else if l.card = 6 then 2898 else 0

theorem Carrier.cost (h: Data X R S) (c: Carrier X C) (hl: l ∈ C) :
    (∑ y ∈ paid R S l, charge X S y l) + 2898 * (users (C.biUnion id \ R) S l).card ≤ price X S l := by
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a
  · have lim := h.lim l (c.lines _ hl)
    simp [a] at lim
    have pay := c.paid_split h hl
    have e := c.five_cost h hl a
    have n: (users (C.biUnion id \ R) S l).card = 0 := by omega
    rw [e,n]
    simp
  · simpa [price,a] using c.six_cost h hl a
  by_cases hot: (users X S l).card = 11
  · simpa [price,a,hot] using c.seven_hot h hl a hot
  have lim := c.seven_cold h hl a hot
  simp [price,a,hot]
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X B: F} {R: D} {S: Point → D}

namespace Secants

theorem pair_budget (six: B.card = 6) (L: D)
    (lines: ∀ l ∈ L, IsLine X l) :
    (∑ l ∈ L, (l ∩ B).card.choose 2) ≤ 15 := by
  let pairs := fun l: F => (l ∩ B).powersetCard 2
  have dis: Set.PairwiseDisjoint (↑L: Set F) pairs := by
    intro l hl m hm ne
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨ps,sz⟩ := mem_powersetCard.mp hp
    obtain ⟨qs,_⟩ := mem_powersetCard.mp hq
    have pm: p ⊆ l ∩ m :=
      subset_inter (ps.trans inter_subset_left) (qs.trans inter_subset_left)
    have b := (card_le_card pm).trans ((lines l hl).overlap (lines m hm) ne)
    omega
  have sub: L.biUnion pairs ⊆ B.powersetCard 2 := by
    intro p hp
    obtain ⟨l,_,pl⟩ := mem_biUnion.mp hp
    obtain ⟨s,sz⟩ := mem_powersetCard.mp pl
    exact mem_powersetCard.mpr ⟨s.trans inter_subset_right,sz⟩
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  simp only [pairs,card_powersetCard,six] at le
  exact le

theorem charge (six: B.card = 6) (L T: D)
    (lines: ∀ l ∈ L, IsLine X l)
    (sec: ∀ l ∈ T, IsLine X l ∧ 2 ≤ (l ∩ B).card)
    (dis: Disjoint L T) :
    (∑ l ∈ L, (l ∩ B).card.choose 2) + T.card ≤ 15 := by
  have all: ∀ l ∈ L ∪ T, IsLine X l := fun l hl =>
    (mem_union.mp hl).elim (lines l) fun e => (sec l e).1
  have cost := pair_budget six _ all
  rw [sum_union dis] at cost
  have pos (l) (hl: l ∈ T): 1 ≤ (l ∩ B).card.choose 2 :=
    Nat.choose_pos (sec l hl).2
  have le := sum_le_sum pos
  rw [sum_const,smul_eq_mul,mul_one] at le
  omega

theorem triple_users {l: F} (h: Data X Z S) (car: Carrier X R)

    (six: (X \ R.biUnion id).card = 6)
    (ll: IsLine X l) (sz: (l ∩ (X \ R.biUnion id)).card = 3) :
    (users (X \ R.biUnion id) S l).card = 3 := by
  let Y := X \ R.biUnion id
  have eq: users Y S l = Y \ l := by
    ext x
    simp only [users,mem_filter,mem_sdiff]
    refine and_congr_right fun hx => ?_
    have xy: x ∈ X := (mem_sdiff.mp hx).1
    obtain ⟨sc,sl,cov⟩ := h.cov x xy
    constructor
    · intro used xl
      have m: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨l,used,xl⟩
      rw [cov] at m
      exact notMem_erase _ _ m
    intro off
    by_contra missing
    have sub: l ∩ Y ⊆ (S x \ R).biUnion (fun t => l ∩ t) := by
      intro y hy
      obtain ⟨yl,yy⟩ := mem_inter.mp hy
      have ym: y ∈ (S x).biUnion id := by
        rw [cov]
        exact mem_erase.mpr ⟨fun e => off (e ▸ yl),(mem_sdiff.mp yy).1⟩
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ym
      have tr: t ∉ R := fun a => (mem_sdiff.mp yy).2 (mem_biUnion.mpr ⟨t,a,yt⟩)
      exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,tr⟩,mem_inter.mpr ⟨yl,yt⟩⟩
    have small (t) (ht: t ∈ S x \ R): (l ∩ t).card ≤ 1 := by
      have u := (mem_sdiff.mp ht).1
      exact ll.overlap (sl t u) fun e => missing (e.symm ▸ u)
    have cnt := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum small)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (car.cover h x hx),sc,car.five] at cnt
    change (l ∩ Y).card = 3 at sz
    omega
  change (users Y S l).card = 3
  rw [eq]
  have cnt := card_sdiff_add_card_inter Y l
  rw [inter_comm] at cnt
  change Y.card = 6 at six
  change (l ∩ Y).card = 3 at sz
  omega

theorem companion (h: Data X Z S) (car: Carrier X R)
    {l: F} (lr: l ∉ R) {x: Point} (hx: x ∈ users (X \ R.biUnion id) S l) :
    x ∈ (X \ R.biUnion id) \ l ∧
    ∃ m, IsLine X m ∧ x ∉ m ∧ (((X \ R.biUnion id) \ l).erase x) ⊆ m := by
  obtain ⟨xb,lx⟩ := mem_filter.mp hx
  obtain ⟨sc,sl,cov⟩ := h.cov x (mem_sdiff.mp xb).1
  have off (t) (ht: t ∈ S x): x ∉ t := by
    intro a
    have m: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨t,ht,a⟩
    rw [cov] at m
    exact notMem_erase _ _ m
  have le: insert l R ⊆ S x := insert_subset lx (car.cover h x xb)
  have one: (S x \ insert l R).card = 1 := by
    rw [card_sdiff_of_subset le,sc,card_insert_of_notMem lr,car.five]
  obtain ⟨m,e⟩ := card_eq_one.mp one
  have mx: m ∈ S x := (mem_sdiff.mp (show m ∈ S x \ insert l R by rw [e]; simp)).1
  refine ⟨mem_sdiff.mpr ⟨xb,off l lx⟩,m,sl m mx,off m mx,?_⟩
  intro y hy
  obtain ⟨ne,hb⟩ := mem_erase.mp hy
  obtain ⟨yy,yl⟩ := mem_sdiff.mp hb
  obtain ⟨yx,ya⟩ := mem_sdiff.mp yy
  have ym: y ∈ (S x).biUnion id := by rw [cov]; exact mem_erase.mpr ⟨ne,yx⟩
  obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ym
  have ts: t ∈ S x \ insert l R := by
    refine mem_sdiff.mpr ⟨ht,fun a => ?_⟩
    rcases mem_insert.mp a with eq | r
    · exact yl (eq ▸ (show y ∈ t from yt))
    exact ya (mem_biUnion.mpr ⟨t,r,yt⟩)
  rw [e,mem_singleton] at ts
  exact ts ▸ (show y ∈ t from yt)

theorem charge_user (h: Data X Z S) (car: Carrier X R)
    (six: (X \ R.biUnion id).card = 6)
    (cap: ∀ l, IsLine X l → (l ∩ (X \ R.biUnion id)).card ≤ 3)
    {l: F} (lr: l ∉ R) (ll: IsLine X l) :
    (users (X \ R.biUnion id) S l).card ≤ (l ∩ (X \ R.biUnion id)).card.choose 2 := by
  let Y := X \ R.biUnion id
  have c: (l ∩ Y).card ≤ 3 := cap l ll
  by_cases sz: (l ∩ Y).card = 3
  · rw [triple_users h car six ll sz,sz]
    decide
  have lower {x} (hx: x ∈ users Y S l): (Y \ l).card = 4 := by
    obtain ⟨xd,m,ml,_,sub⟩ := companion h car lr hx
    have cnt := card_sdiff_add_card_inter Y l
    rw [inter_comm] at cnt
    have ip: ((Y \ l).erase x) ⊆ m ∩ Y :=
      subset_inter sub ((erase_subset _ _).trans sdiff_subset)
    have a := (card_le_card ip).trans (cap m ml)
    rw [card_erase_of_mem xd] at a
    change Y.card = 6 at six
    change (Y \ l).card - 1 ≤ 3 at a
    omega
  rcases (users Y S l).eq_empty_or_nonempty with e | non
  · rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := non
  have ds := lower hz
  have two: (l ∩ Y).card = 2 := by
    have cnt := card_sdiff_add_card_inter Y l
    rw [inter_comm] at cnt
    change Y.card = 6 at six
    omega
  rw [two,Nat.choose_self]
  refine card_le_one.mpr ?_
  intro x hx y hy
  by_contra xy
  obtain ⟨xd,m,ml,_,subm⟩ := companion h car lr hx
  obtain ⟨yd,n,nl,yn,subn⟩ := companion h car lr hy
  have small: (((Y \ l).erase x).erase y) ⊆ m ∩ n := by
    refine subset_inter ((erase_subset _ _).trans subm) ?_
    intro w hw
    obtain ⟨wy,wx⟩ := mem_erase.mp hw
    exact subn (mem_erase.mpr ⟨wy,(mem_erase.mp wx).2⟩)
  have ym := mem_erase.mpr ⟨Ne.symm xy,yd⟩
  have ne: m ≠ n := fun e => yn (e ▸ subm ym)
  have b := (card_le_card small).trans (ml.overlap nl ne)
  rw [card_erase_of_mem ym,card_erase_of_mem xd,ds] at b
  omega

theorem twelve (h: Data X Z S) (car: Carrier X R)
    (six: (X \ R.biUnion id).card = 6)
    (cap: ∀ l, IsLine X l → (l ∩ (X \ R.biUnion id)).card ≤ 3) :
    let Y := X \ R.biUnion id
    let E := Y.biUnion fun x => S x \ R
    (∀ l ∈ E, IsLine X l) ∧
    (∀ l ∈ E, 0 < (users Y S l).card) ∧
    12 ≤ ∑ l ∈ E, (l ∩ Y).card.choose 2 := by
  intro Y E
  have facts (l) (hl: l ∈ E): IsLine X l ∧ l ∉ R ∧ 0 < (users Y S l).card := by
    obtain ⟨x,hx,tl⟩ := mem_biUnion.mp hl
    obtain ⟨lx,lr⟩ := mem_sdiff.mp tl
    exact ⟨(h.cov x (mem_sdiff.mp hx).1).2.1 l lx,lr,
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,lx⟩⟩⟩
  refine ⟨fun l hl => (facts l hl).1,fun l hl => (facts l hl).2.2,?_⟩
  have count: (∑ l ∈ E, (users Y S l).card) = 12 := by
    simp only [users,card_filter]
    rw [sum_comm]
    have eq (x) (hx: x ∈ Y): E.filter (fun l => l ∈ S x) = S x \ R := by
      ext l
      rw [mem_filter,mem_sdiff]
      exact ⟨fun a => ⟨a.2,(facts l a.1).2.1⟩,fun a =>
        ⟨mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr a⟩,a.1⟩⟩
    calc
      _ = ∑ _ ∈ Y, (2: ℕ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [← card_filter,eq x hx,card_sdiff_of_subset (car.cover h x hx),
          (h.cov x (mem_sdiff.mp hx).1).1,car.five]
      _ = 12 := by rw [sum_const,smul_eq_mul,six]
  rw [← count]
  exact sum_le_sum fun l hl => charge_user h car six cap (facts l hl).2.1 (facts l hl).1

theorem triples (h: Data X Z S) (car: Carrier X R) :
    let Y := X \ R.biUnion id
    let M := (traces X).filter fun l => (l ∩ Y).card = 3
    (∀ l, IsLine X l → (l ∩ Y).card ≤ 3) ∧
    9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 := by
  intro Y M
  have non (l) (hl: l ∈ R): l.Nonempty := by
    have a := (car.priv h hl).trans (card_le_card sdiff_subset)
    exact card_pos.mp (by omega)
  obtain ⟨_,cap,low,_⟩ :=
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual
      h.gc R car.five car.thirty car.lines non
  refine ⟨cap,?_⟩
  let T := Y.powerset.filter fun l => IsLine Y l ∧ l.card = 3
  have lower: 3 ≤ T.card := low.1
  have sub: T ⊆ M.image (fun l => l ∩ Y) := by
    intro l hl
    obtain ⟨_,⟨u,hu,eq⟩,size⟩ := mem_filter.mp hl
    have e: lineSet X u ∩ Y = l := by
      rw [eq]
      ext x
      simp only [lineSet,mem_inter,mem_filter]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨(mem_sdiff.mp a.1).1,a.2⟩,a.1⟩⟩
    exact mem_image.mpr ⟨lineSet X u,mem_filter.mpr
      ⟨trace_mem.mpr ⟨u,hu,rfl⟩,by rw [e,size]⟩,e⟩
  have le := lower.trans ((card_le_card sub).trans card_image_le)
  calc
    9 ≤ ∑ _ ∈ M, (3: ℕ) := by rw [sum_const,smul_eq_mul]; omega
    _ = _ := by
      refine sum_congr rfl fun l hl => ?_
      rw [(mem_filter.mp hl).2]
      decide
end Secants

theorem Carrier.cross_le (car: Carrier X R) {l: F} (hl: IsLine X l) (lr: l ∉ R) :
    (l ∩ R.biUnion id).card ≤ 5 := by
  have inc: l ∩ R.biUnion id ⊆ R.biUnion (fun t => l ∩ t) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨t,tr,xt⟩ := mem_biUnion.mp b
    exact mem_biUnion.mpr ⟨t,tr,mem_inter.mpr ⟨a,xt⟩⟩
  have le := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    hl.overlap (car.lines _ ht) fun e => lr (e.symm ▸ ht))
  simpa [car.five] using le

theorem Carrier.sec (car: Carrier X R) {l: F} (hl: IsLine X l) (lr: l ∉ R)
    (ls: l.card = 7): 2 ≤ (l ∩ (X \ R.biUnion id)).card := by
  have hi := car.cross_le hl lr
  have sz := card_sdiff_add_card_inter l (R.biUnion id)
  have inc: l \ R.biUnion id ⊆ l ∩ (X \ R.biUnion id) :=
    fun _ hx => mem_inter.mpr ⟨(mem_sdiff.mp hx).1,
      mem_sdiff.mpr ⟨hl.sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩⟩
  exact le_trans (by omega: 2 ≤ (l \ R.biUnion id).card) (card_le_card inc)

theorem secant_cost (h: Data X Z S) (car: Carrier X R)

    (T: D) (gd: ∀ l ∈ T, IsLine X l ∧ l ∉ R ∧ l.card = 7) :
    (T.filter fun l => (users (X \ R.biUnion id) S l).card ≤ 1).card ≤ 6 ∧
    (T.filter fun l => (users (X \ R.biUnion id) S l).card = 0).card ≤ 3 := by
  let Y := X \ R.biUnion id
  let M := (traces X).filter fun l => (l ∩ Y).card = 3
  let E := Y.biUnion fun x => S x \ R
  have six: Y.card = 6 := car.out_count h
  have good (l) (hl: l ∈ T): IsLine X l ∧ 2 ≤ (l ∩ Y).card :=
    ⟨(gd l hl).1,car.sec (gd l hl).1 (gd l hl).2.1 (gd l hl).2.2⟩
  obtain ⟨cap,trip⟩ := Secants.triples h car
  obtain ⟨lines,pos,mass⟩ := Secants.twelve h car six cap
  constructor
  · let P := T.filter fun l => (users Y S l).card ≤ 1
    have lin (l) (hl: l ∈ M): IsLine X l := trace_mem.mp (mem_filter.mp hl).1
    have dis: Disjoint M P := by
      refine disjoint_left.mpr fun l lm lp => ?_
      have a: (users Y S l).card = 3 :=
        Secants.triple_users h car six (lin l lm) (mem_filter.mp lm).2
      have b := (mem_filter.mp lp).2
      omega
    have cost := Secants.charge six M P lin (fun l hl => good l (mem_filter.mp hl).1) dis
    change 9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 at trip
    change P.card ≤ 6
    omega
  · let P := T.filter fun l => (users Y S l).card = 0
    have dis: Disjoint E P := by
      refine disjoint_left.mpr fun l le lp => ?_
      have a: 0 < (users Y S l).card := pos l le
      have b := (mem_filter.mp lp).2
      omega
    have cost := Secants.charge six E P lines (fun l hl => good l (mem_filter.mp hl).1) dis
    change 12 ≤ ∑ l ∈ E, (l ∩ Y).card.choose 2 at mass
    change P.card ≤ 3
    omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X: F} {R: D} {S: Point → D}

theorem three_sides (h: Data X Z S) (car: Carrier X R)
     :
    ∃ T: D, T.card = 3 ∧ ∀ l ∈ T,
      IsLine X l ∧ l ∉ R ∧ 3 ≤ l.card ∧ 3 ≤ (users (X \ R.biUnion id) S l).card := by
  let Y := X \ R.biUnion id
  let M := (traces X).filter fun l => (l ∩ Y).card = 3
  have six: Y.card = 6 := car.out_count h
  obtain ⟨_,trip⟩ := Secants.triples h car
  change 9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 at trip
  have val (l) (hl: l ∈ M): (l ∩ Y).card.choose 2 = 3 := by
    rw [(mem_filter.mp hl).2]
    decide
  rw [sum_congr rfl val,sum_const,smul_eq_mul] at trip
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
  refine ⟨T,tc,?_⟩
  intro l hl
  obtain ⟨lt,eq⟩ := mem_filter.mp (ts hl)
  have ll := trace_mem.mp lt
  have outside: l ∉ R := by
    intro lr
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (l ∩ Y).card by rw [eq]; decide)
    obtain ⟨xl,xy⟩ := mem_inter.mp hx
    exact (mem_sdiff.mp xy).2 (mem_biUnion.mpr ⟨l,lr,xl⟩)
  exact ⟨ll,outside,eq.ge.trans (card_le_card inter_subset_left),
    (Secants.triple_users h car six ll eq).ge⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l: F} {C W T: D} {S: Point → D}

theorem Carrier.outside (h: Data X R S) (c: Carrier X C) (hl: l ∈ C) :
    (users (X \ R) S l).card = (users (C.biUnion id \ R) S l).card + 6 := by
  have e: users (X \ R) S l = users (C.biUnion id \ R) S l ∪ (X \ C.biUnion id) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨px,out⟩ := mem_sdiff.mp a
      by_cases inside: x ∈ C.biUnion id
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside,out⟩,b⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨px,inside⟩)
    intro hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨v,w⟩ := mem_filter.mp a
      obtain ⟨p,q⟩ := mem_sdiff.mp v
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨c.sub p,q⟩,w⟩
    obtain ⟨p,q⟩ := mem_sdiff.mp a
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨p,fun hx => q (c.core h hx)⟩,c.cover h _ a hl⟩
  have dis: Disjoint (users (C.biUnion id \ R) S l) (X \ C.biUnion id) :=
    disjoint_left.mpr fun _ hy hz =>
      (mem_sdiff.mp hz).2 (mem_sdiff.mp (mem_filter.mp hy).1).1
  rw [e,card_union_of_disjoint dis,c.out_count h]

noncomputable def surplus (B: F) (S: Point → D) (l: F) := (users B S l).card - 6

def Peak (X: F) (S: Point → D) (l: F) := l.card = 7 ∧ (users X S l).card = 11

theorem Carrier.net (h: Data X R S) (c: Carrier X C) (hl: l ∈ C) :
    16902 + 39 * hit 7 l + 2898 * surplus (X \ R) S l + (∑ y ∈ paid R S l, charge X S y l) ≤
      990 * weight l + 4032 * hit 5 l + 3711 * (if Peak X S l then 1 else 0) := by
  have bound := c.cost h hl
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  rw [surplus,c.outside h hl,Nat.add_sub_cancel]
  have ar: 16902 + 39 * hit 7 l + price X S l ≤
      990 * weight l + 4032 * hit 5 l + 3711 * (if Peak X S l then 1 else 0) := by
    rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with a|a|a
    · simp [Peak,hit,price,weight,a]
    · simp [Peak,hit,price,weight,a]
    by_cases b: (users X S l).card = 11 <;> simp [Peak,hit,price,weight,a,b]
  omega

theorem side_units (h: Data X R S) (hl: IsLine X l)
    (sz: 3 ≤ l.card) (many: 3 ≤ (users (X \ R) S l).card) :
    (∑ x ∈ paid R S l, charge X S x l) + 660 * (users (X \ R) S l).card ≤ 990 * weight l := by
  have both := seven_paid_split (l := l) h
  have point (x) (_hx: x ∈ paid R S l): charge X S x l ≤ 3593 := by
    simp only [charge,ecost]
    split_ifs <;> omega
  have b := sum_le_sum point
  rw [sum_const,smul_eq_mul] at b
  have lim := h.lim l hl
  have cap := h.cap l hl
  by_cases ls: l.card = 7
  · have ne := no_ten h hl ls
    rw [if_pos ls] at lim
    have pr: weight l = 28 := by simp [weight,hit,ls]
    rw [pr]
    by_cases hot: (users X S l).card = 11
    · have c := eleven_paid_bound h ls hot
      omega
    omega
  generalize (∑ x ∈ paid R S l, charge X S x l) = z at b ⊢
  rcases (show l.card = 3 ∨ l.card = 4 ∨ l.card = 5 ∨ l.card = 6 by omega) with a|a|a|a <;>
    simp [weight,hit,a] at lim ⊢ <;> omega

def Carriers (X: F) (C: D) := ∀ l ∈ C, ∃ A, Carrier X A ∧ l ∈ A

def Sides (X R: F) (S: Point → D) (C T: D) :=
    ∀ l ∈ T, IsLine X l ∧ l ∉ C ∧ 3 ≤ l.card ∧ 3 ≤ (users (X \ R) S l).card

theorem aggregate (h: Data X R S) (car: Carriers X C) (side: Sides X R S C T) :
    18450 * R.card + (∑ x ∈ R, extra X S x) +
      16902 * C.card + 39 * (C.filter fun l => l.card = 7).card +
      2898 * (∑ l ∈ C, surplus (X \ R) S l) + 660 * (∑ l ∈ T, (users (X \ R) S l).card) ≤
      616770 + 4032 * (C.filter fun l => l.card = 5).card + 3711 * (C.filter (Peak X S)).card +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  have cap: XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget: (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs: C ⊆ XM.traces X := by
    intro l hl
    obtain ⟨_,a,b⟩ := car l hl
    exact XM.trace_mem.mpr (a.lines _ b)
  have ts: T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl: l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) +
        (if l ∈ C then 16902 + 39 * hit 7 l + 2898 * surplus (X \ R) S l else 0) +
        (if l ∈ T then 660 * (users (X \ R) S l).card else 0) ≤
        990 * weight l +
          (if l ∈ C then 4032 * hit 5 l + 3711 * (if Peak X S l then 1 else 0) else 0) +
          (if Outside C l then fee (X \ R) S l else 0) := by
    by_cases lt: l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_units h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc: l ∈ C
    · obtain ⟨_,a,b⟩ := car l lc
      rw [if_pos lc,if_pos lc]
      have := a.net h b
      omega
    simpa [lc,Outside] using external_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum, sum_const, smul_eq_mul, hits, mul_one] at bd
  have arith (a b d e f g i j k m n: ℕ)
      (q: a ≤ 623) (r: 18450 * b + d ≤ e)
      (s: e + (f * 16902 + 39 * g + 2898 * i) + 660 * j ≤ 990 * a + (4032 * k + 3711 * m) + n) :
      18450 * b + d + 16902 * f + 39 * g + 2898 * i + 660 * j ≤ 616770 + 4032 * k + 3711 * m + n := by omega
  exact arith _ _ _ _ _ _ _ _ _ _ _ budget (charging h) bd

variable {G: Finset D}

theorem carriers_of (m: ∀ A ∈ G, Carrier X A): Carriers X (G.biUnion id) := by
  intro l hl
  obtain ⟨A,ha,la⟩ := mem_biUnion.mp hl
  exact ⟨A,m A ha,la⟩

def Apart (X: F) (G: Finset D): Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (X \ A.biUnion id) (X \ B.biUnion id)

theorem side_total (h: Data X R S) (m: ∀ A ∈ G, Carrier X A) (dis: Apart X G) :
    ∃ T, Sides X R S (G.biUnion id) T ∧
      9 * G.card ≤ (∑ l ∈ G.biUnion id, surplus (X \ R) S l) + ∑ l ∈ T, (users (X \ R) S l).card := by
  choose! Y size good using fun A (ha: A ∈ G) => three_sides h (m A ha)
  let C := G.biUnion id
  let U := G.biUnion Y
  let T := U \ C
  let P := fun l => G.filter fun A => l ∈ Y A
  let B := fun A: D => X \ A.biUnion id
  have out (A) (ha: A ∈ G): B A ⊆ X \ R := by
    intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨p,fun r => q ((m A ha).core h r)⟩
  have inc (A) (ha: A ∈ G) (l): users (B A) S l ⊆ users (X \ R) S l :=
    fun _ hy => mem_filter.mpr ⟨out A ha (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have side: Sides X R S C T := by
    intro l hl
    obtain ⟨lu,lc⟩ := mem_sdiff.mp hl
    obtain ⟨A,ha,la⟩ := mem_biUnion.mp lu
    obtain ⟨p,_,q,b⟩ := good A ha l la
    exact ⟨p,lc,q,b.trans (card_le_card (inc A ha l))⟩
  refine ⟨T,side,?_⟩
  have each (l) (hl: l ∈ U ∪ C): 3 * (P l).card ≤
      (if l ∈ C then surplus (X \ R) S l else 0) +
      (if l ∈ T then (users (X \ R) S l).card else 0) := by
    let V := (P l).biUnion fun A => users (B A) S l
    have inside: V ⊆ users (X \ R) S l :=
      biUnion_subset.mpr fun A ha => inc A (mem_filter.mp ha).1 l
    have many: 3 * (P l).card ≤ V.card := by
      have d: Set.PairwiseDisjoint (P l: Set D) (fun A => users (B A) S l) := by
        intro A ha D' hd ne
        exact (dis A (mem_filter.mp ha).1 D' (mem_filter.mp hd).1 ne).mono
          (filter_subset _ _) (filter_subset _ _)
      unfold V
      rw [card_biUnion d]
      have count := sum_le_sum (s := P l) (fun A ha =>
        (good A (mem_filter.mp ha).1 l (mem_filter.mp ha).2).2.2.2)
      rw [sum_const,smul_eq_mul,mul_comm] at count
      exact count
    by_cases lc: l ∈ C
    · rw [if_pos lc]
      refine le_trans ?_ (Nat.le_add_right _ _)
      obtain ⟨D',hd,ld⟩ := mem_biUnion.mp lc
      have c := m D' hd
      have dv: Disjoint V (B D') := by
        rw [disjoint_left]
        intro x hx xd
        obtain ⟨A,ha,xa⟩ := mem_biUnion.mp hx
        obtain ⟨ag,la⟩ := mem_filter.mp ha
        have ne: A ≠ D' := by
          intro eq
          subst D'
          exact (good A ag l la).2.1 ld
        exact disjoint_left.mp (dis A ag D' hd ne) (mem_filter.mp xa).1 xd
      have vs: V ∪ B D' ⊆ users (X \ R) S l :=
        union_subset inside fun _ hx => mem_filter.mpr ⟨out D' hd hx,c.cover h _ hx ld⟩
      have z := card_le_card vs
      have six: (B D').card = 6 := c.out_count h
      rw [card_union_of_disjoint dv,six] at z
      unfold surplus
      omega
    have lt: l ∈ T := mem_sdiff.mpr ⟨(mem_union.mp hl).resolve_right lc,lc⟩
    rw [if_neg lc,if_pos lt,zero_add]
    exact many.trans (card_le_card inside)
  have total: (∑ l ∈ U ∪ C, (P l).card) = G.card * 3 := by
    simp only [P,card_filter]
    rw [sum_comm]
    have count (A) (ha: A ∈ G): (∑ l ∈ U ∪ C, if l ∈ Y A then 1 else 0) = 3 := by
      have sub: Y A ⊆ U ∪ C :=
        fun _ hx => mem_union_left _ (mem_biUnion.mpr ⟨A,ha,hx⟩)
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,size A ha]
    rw [sum_congr rfl count,sum_const,smul_eq_mul]
  have ct: C ⊆ U ∪ C := subset_union_right
  have tt: T ⊆ U ∪ C := sdiff_subset.trans subset_union_left
  have count := sum_le_sum each
  rw [← mul_sum,total,sum_add_distrib,← sum_filter,← sum_filter] at count
  simp only [filter_mem_eq_inter,inter_eq_right.mpr ct,inter_eq_right.mpr tt] at count
  exact le_trans (by omega: 9 * G.card ≤ 3 * (G.card * 3)) count

theorem total (h: Data X R S) (m: ∀ A ∈ G, Carrier X A) (dis: Apart X G) :
    let C := G.biUnion id
    18450 * R.card + (∑ x ∈ R, extra X S x) +
      16902 * C.card + 39 * (C.filter fun l => l.card = 7).card +
      2238 * (∑ l ∈ C, surplus (X \ R) S l) + 5940 * G.card ≤
      616770 + 4032 * (C.filter fun l => l.card = 5).card + 3711 * (C.filter (Peak X S)).card +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  obtain ⟨T,side,co⟩ := side_total h m dis
  have bd := aggregate h (carriers_of m) side
  intro C
  have arith (n r s k v u: ℕ) (a: n + 2898 * r + 660 * s ≤ v) (b: 9 * u ≤ r + s)
      (e: k = n): k + 2238 * r + 5940 * u ≤ v := by omega
  exact arith _ _ _ _ _ _ bd co rfl

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X R l: F} {C: D} {G: Finset D} {S: Point → D}
structure Blocks (X: F) (G: Finset D): Prop where
  car: ∀ A ∈ G, Carrier X A
  gc: ∀ A ∈ G, IsGC 2 (X \ A.biUnion id)
  apart: ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (X \ A.biUnion id) (X \ B.biUnion id)

noncomputable def emptyBlocks (X: F) (G: Finset D) (S: Point → D) (l: F) :=
  (G.filter fun A => (users (X \ A.biUnion id) S l).card = 0).card

theorem count_blocks (h: Data X R S) (bg: Blocks X G) (l: F) :
    G.card + (if l ∈ G.biUnion id then 5 else 0) ≤ emptyBlocks X G S l + (users (X \ R) S l).card := by
  let u (A: D) := users (X \ A.biUnion id) S l
  have dis: Set.PairwiseDisjoint (↑G: Set D) u := by
    intro A ha B hb ne
    exact (bg.apart _ ha _ hb ne).mono (filter_subset _ _) (filter_subset _ _)
  have sub: G.biUnion u ⊆ users (X \ R) S l := by
    intro p hp
    obtain ⟨A,ha,hu⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hs⟩ := mem_filter.mp hu
    obtain ⟨px,pa⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨px,fun pr => pa ((bg.car _ ha).core h pr)⟩,hs⟩
  have bd := card_le_card sub
  rw [card_biUnion dis] at bd
  have point (A: D) (ha: A ∈ G) :
      1 + (if l ∈ A then 5 else 0) ≤ (if (u A).card = 0 then 1 else 0) + (u A).card := by
    by_cases hl: l ∈ A
    · have eq: u A = X \ A.biUnion id :=
        filter_eq_self.mpr fun x hx => (bg.car _ ha).cover h x hx hl
      rw [eq,(bg.car _ ha).out_count h,if_pos hl]
      decide
    rw [if_neg hl]
    split <;> omega
  have b := sum_le_sum point
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at b
  have low: (if l ∈ G.biUnion id then 5 else 0) ≤ (G.filter fun A => l ∈ A).card * 5 := by
    split
    · next hl =>
        obtain ⟨A,ha,al⟩ := mem_biUnion.mp hl
        have := card_pos.mpr (show (G.filter fun A => l ∈ A).Nonempty from ⟨A,mem_filter.mpr ⟨ha,al⟩⟩)
        omega
    · exact Nat.zero_le _
  exact le_trans (Nat.add_le_add_left low _) (b.trans (Nat.add_le_add_left bd _))

theorem external_fee (h: Data X R S) (bg: Blocks X G) (many: 2 ≤ G.card)
    (l: F): G.card * fee (X \ R) S l ≤ 4617 * emptyBlocks X G S l := by
  have bd := count_blocks h bg l
  unfold fee
  split_ifs <;> omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l: F} {C: D} {G: Finset D} {S: Point → D}

theorem block_budget (h: Data X R S) (bg: Blocks X G) (T: D)
    (gd: ∀ l ∈ T, IsLine X l ∧ l.card = 7) :
    (∑ l ∈ T, emptyBlocks X G S l) ≤ G.card * 3 := by
  have one (A: D) (ha: A ∈ G) :
      (∑ l ∈ T, if (users (X \ A.biUnion id) S l).card = 0 then 1 else 0) ≤ 3 := by
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    have good (l) (hl: l ∈ T \ A): IsLine X l ∧ l ∉ A ∧ l.card = 7 :=
      ⟨(gd l (mem_sdiff.mp hl).1).1,(mem_sdiff.mp hl).2,(gd l (mem_sdiff.mp hl).1).2⟩
    apply le_trans _ (secant_cost h (bg.car _ ha) _ good).2
    apply card_le_card
    intro l hl
    obtain ⟨lt,e⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨lt,?_⟩,e⟩
    intro la
    have eq: users (X \ A.biUnion id) S l = X \ A.biUnion id :=
      filter_eq_self.mpr fun x hx => (bg.car _ ha).cover h x hx la
    rw [eq,(bg.car _ ha).out_count h] at e
    contradiction
  have b := sum_le_sum one
  rw [sum_const,smul_eq_mul,sum_comm] at b
  simpa only [emptyBlocks,← sum_filter,sum_const,smul_eq_mul,mul_one] using b

theorem common_fees (h: Data X R S) (bg: Blocks X G) (many: 2 ≤ G.card)
    (eq: C = G.biUnion id) :
    G.card * (∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l) +
      4617 * ((C.filter fun l => l.card = 7).card * (G.card - 1)) ≤
      13851 * G.card + 4617 * (∑ l ∈ C, ((users (X \ R) S l).card - 6)) := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis: Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl: l ∈ T ∪ U): IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  have ext := sum_le_sum (s:=T) (fun l _ => external_fee h bg many l)
  rw [← mul_sum,← mul_sum] at ext
  have point (l) (hl: l ∈ U): G.card - 1 ≤ emptyBlocks X G S l + ((users (X \ R) S l).card - 6) := by
    have lc := (mem_filter.mp hl).1
    have c := count_blocks h bg l
    rw [← eq,if_pos lc] at c
    omega
  have sub: U ⊆ C := filter_subset _ _
  have inc := sum_le_sum_of_subset (f := fun l => (users (X \ R) S l).card - 6) sub
  have car := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib] at car
  have arith (a b c d e f g: ℕ) (p: a + b ≤ c * 3)
      (q: d ≤ 4617 * a) (r: e ≤ b + f) (s: f ≤ g) :
      d + 4617 * e ≤ 13851 * c + 4617 * g := by omega
  exact arith _ _ _ _ _ _ _ bd ext car inc

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X Z l: F} {C D₁ D₂: D} {S: Point → D} {x: Point}

theorem Carrier.six_threes (h: Data X Z S) (c: Carrier X C)
    (hl: l ∈ C) (sz: l.card = 6) (hx: x ∈ Z) (lx: l ∈ S x) :
    ((S x).filter fun t => t.card = 3).card ≤ 1 := by
  let I := S x ∩ C
  let J := S x \ I
  let K := C \ I
  have li: l ∈ I := mem_inter.mpr ⟨lx,hl⟩
  have pos: 0 < I.card := card_pos.mpr ⟨l,li⟩
  have small: I.card ≤ 3 := c.share h hx
  have co := h.cov x (h.sub hx)
  have cs: I ⊆ C := inter_subset_right
  have ss: I ⊆ S x := inter_subset_left
  have jn: J.card = 7 - I.card := by unfold J; rw [card_sdiff_of_subset ss,co.1]
  have kn: K.card = 5 - I.card := by unfold K; rw [card_sdiff_of_subset cs,c.five]
  have top := card_biUnion_le_card_mul (I.erase l) id 7
    (fun t ht => h.cap _ (c.lines _ (cs (mem_of_mem_erase ht))))
  rw [card_erase_of_mem li] at top
  have first: (I.biUnion id).card ≤ 6 + (I.card - 1) * 7 := by
    have eq: l ∪ (I.erase l).biUnion id = I.biUnion id := by
      change id l ∪ _ = _
      rw [← biUnion_insert,insert_erase li]
    rw [← eq]
    exact (card_union_le ..).trans (Nat.add_le_add sz.le top)
  have inc: (C.biUnion id).erase x ⊆ (I.biUnion id) ∪ J.biUnion (fun t => t ∩ K.biUnion id) := by
    intro y hy
    obtain ⟨ne,yc⟩ := mem_erase.mp hy
    by_cases yi: y ∈ I.biUnion id
    · exact mem_union_left _ yi
    obtain ⟨m,mc,ym⟩ := mem_biUnion.mp yc
    have mk: m ∈ K := mem_sdiff.mpr ⟨mc,fun mi => yi (mem_biUnion.mpr ⟨m,mi,ym⟩)⟩
    have ys: y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,c.sub yc⟩
    obtain ⟨t,ts,yt⟩ := mem_biUnion.mp ys
    have tj: t ∈ J := mem_sdiff.mpr ⟨ts,fun ti => yi (mem_biUnion.mpr ⟨t,ti,yt⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨t,tj,mem_inter.mpr ⟨yt,mem_biUnion.mpr ⟨m,mk,ym⟩⟩⟩)
  have lower := (card_le_card inc).trans ((card_union_le ..).trans
    (Nat.add_le_add first card_biUnion_le))
  rw [card_erase_of_mem (c.core h hx),c.thirty] at lower
  have each (t) (ht: t ∈ J): (t ∩ K.biUnion id).card ≤ K.card := by
    obtain ⟨ts,ti⟩ := mem_sdiff.mp ht
    have a: t ∩ K.biUnion id ⊆ K.biUnion (fun m => t ∩ m) := by
      intro p hp
      obtain ⟨pt,pk⟩ := mem_inter.mp hp
      obtain ⟨m,mk,pm⟩ := mem_biUnion.mp pk
      exact mem_biUnion.mpr ⟨m,mk,mem_inter.mpr ⟨pt,pm⟩⟩
    have b := (card_le_card a).trans (card_biUnion_le_card_mul _ _ 1 fun m hm =>
      (co.2.1 t ts).overlap (c.lines _ (mem_sdiff.mp hm).1) (by
        intro eq
        subst m
        exact ti (mem_inter.mpr ⟨ts,(mem_sdiff.mp hm).1⟩)))
    simpa only [mul_one] using b
  have k := sum_le_sum each
  rw [sum_const,smul_eq_mul,jn,kn] at k
  have i1: I.card = 1 := by
    rcases (show I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega) with a|a|a
    · exact a
    · rw [a] at k
      omega
    · rw [a] at k
      omega
  have tally (t) (ht: t ∈ J) :
      (t ∩ K.biUnion id).card + (if t.card = 3 then 1 else 0) ≤ 4 := by
    have := each t ht
    have inc: (t ∩ K.biUnion id).card ≤ t.card := card_le_card inter_subset_left
    split <;> omega
  have n := sum_le_sum tally
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,jn,i1] at n
  have sub: ((S x).filter fun t => t.card = 3) ⊆ (J.filter fun t => t.card = 3) := by
    intro t ht
    obtain ⟨ts,t3⟩ := mem_filter.mp ht
    have ne: t ∉ I := by
      intro ti
      have e := card_le_one.mp i1.le t ti l li
      rw [e] at t3
      omega
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ts,ne⟩,t3⟩
  exact (card_le_card sub).trans (by omega)

theorem Carrier.six_tight (h: Data X Z S) (c: Carrier X C)
    (hl: l ∈ C) (sz: l.card = 6) :
    (∑ y ∈ paid Z S l, charge X S y l) + 2745 * (users (C.biUnion id \ Z) S l).card ≤ 2745 := by
  have lim := h.lim l (c.lines _ hl)
  simp [sz] at lim
  have pay := c.paid_split h hl
  have bound (y) (hy: y ∈ paid Z S l): charge X S y l ≤ 2745 := by
    obtain ⟨yz,ly⟩ := mem_filter.mp (paid_sub hy)
    have few := c.six_threes h hl sz yz ly
    simp [charge,c.six_regular h hl sz hy,sz,show ¬ 2 ≤ ((S y).filter fun t => t.card = 3).card by omega]
  have b := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at b
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l: F} {C D₁ D₂: D} {S: Point → D}

theorem Carrier.residual (h: Data X Z S) (c: Carrier X C): IsGC 2 (X \ C.biUnion id) :=
  (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual h.gc C c.five c.thirty c.lines
    (fun l hl => card_pos.mp (lt_of_lt_of_le (by decide: 0 < 5)
      ((c.priv h hl).trans (card_le_card sdiff_subset))))).1

theorem mixed_units {R: F} (h: Data X R S) {C T: D} (car: ∀ l ∈ C, IsLine X l)
    (side: Sides X R S C T) :
    18450 * R.card + (∑ x ∈ R, extra X S x) + 990 * (∑ l ∈ C, weight l) + 660 * (∑ l ∈ T, (users (X \ R) S l).card) ≤
      616770 + (∑ l ∈ C, ∑ x ∈ paid R S l, charge X S x l) +
        ∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l := by
  have cap: XM.Capped X 7 := fun u p => h.cap _ ⟨u,p,rfl⟩
  have geom := XM.incidence_budget_seven XMGascaArr.faceInequality h.gc cap
  have budget: (∑ l ∈ XM.traces X, weight l) ≤ 623 := by
    simp only [weight, sum_add_distrib, ← mul_sum, hits]
    exact geom
  have cs: C ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (car l hl)
  have ts: T ⊆ XM.traces X := fun l hl => XM.trace_mem.mpr (side l hl).1
  have cost (l) (hl: l ∈ XM.traces X) :
      (∑ x ∈ paid R S l, charge X S x l) + (if l ∈ C then 990 * weight l else 0) +
          (if l ∈ T then 660 * (users (X \ R) S l).card else 0) ≤
        990 * weight l + (if l ∈ C then ∑ x ∈ paid R S l, charge X S x l else 0) +
          (if Outside C l then fee (X \ R) S l else 0) := by
    by_cases lt: l ∈ T
    · obtain ⟨line,ext,sz,us⟩ := side l lt
      rw [if_pos lt,if_neg ext,if_neg ext]
      have := side_units h line sz us
      omega
    rw [if_neg lt,add_zero]
    by_cases lc: l ∈ C
    · rw [if_pos lc,if_pos lc]
      omega
    simpa [lc,Outside] using external_cost h (XM.trace_mem.mp hl)
  have bd := sum_le_sum cost
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr cs, inter_eq_right.mpr ts,
    ← mul_sum] at bd
  have arith (a b d e f i j k: ℕ)
      (q: a ≤ 623) (r: 18450 * b + d ≤ e)
      (s: e + 990 * f + 660 * i ≤ 990 * a + j + k) :
      18450 * b + d + 990 * f + 660 * i ≤ 616770 + j + k := by omega
  exact arith _ _ _ _ _ _ _ _ budget (charging h) bd

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical

variable {X Z l: F} {C D₁ D₂: D} {S: Point → D} {x: Point}

theorem shareA (h: Data X Z S) (c: Carrier X C) (hx: x ∈ C.biUnion id) :
    (S x ∩ C).card ≤ 3 := by
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp hx
  have ml := c.lines _ hm
  have co := h.cov x (c.sub hx)
  have ms: m ∉ S x := by
    intro mm
    have t: x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨m,mm,xm⟩
    rw [co.2.2] at t
    exact notMem_erase _ _ t
  let P := m \ (C.erase m).biUnion id
  have inc: P.erase x ⊆ (S x \ C).biUnion (fun t => m ∩ t) := by
    intro y hy
    obtain ⟨ne,yp⟩ := mem_erase.mp hy
    obtain ⟨ym,out⟩ := mem_sdiff.mp yp
    have ys: y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,ml.sub ym⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ys
    have nt: t ≠ m := fun e => ms (e ▸ ht)
    have no: t ∉ C := fun tc => out (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨nt,tc⟩,yt⟩)
    exact mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,no⟩,mem_inter.mpr ⟨ym,yt⟩⟩
  have count := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1 fun t ht =>
    ml.overlap (co.2.1 _ (mem_sdiff.mp ht).1) fun e => ms (e.symm ▸ (mem_sdiff.mp ht).1))
  have sz: 5 ≤ P.card := c.priv h hm
  have lower: P.card ≤ (P.erase x).card + 1 := by
    by_cases xp: x ∈ P
    · rw [card_erase_of_mem xp]
      omega
    rw [erase_eq_of_notMem xp]
    omega
  rw [card_sdiff,inter_comm,co.1] at count
  omega

theorem Carrier.six_alone (h: Data X Z S) (c: Carrier X C)
    (hl: l ∈ C) (sz: l.card = 6) (hx: x ∈ C.biUnion id) (lx: l ∈ S x) :
    (S x ∩ C).card = 1 := by
  let I := S x ∩ C
  let J := S x \ I
  let K := C \ I
  have li: l ∈ I := mem_inter.mpr ⟨lx,hl⟩
  have pos: 0 < I.card := card_pos.mpr ⟨l,li⟩
  have small: I.card ≤ 3 := (show (S x ∩ C).card ≤ 3 from by exact shareA h c hx)
  have co := h.cov x (c.sub hx)
  have cs: I ⊆ C := inter_subset_right
  have ss: I ⊆ S x := inter_subset_left
  have jn: J.card = 7 - I.card := by unfold J; rw [card_sdiff_of_subset ss,co.1]
  have kn: K.card = 5 - I.card := by unfold K; rw [card_sdiff_of_subset cs,c.five]
  have top := card_biUnion_le_card_mul (I.erase l) id 7
    (fun t ht => h.cap _ (c.lines _ (cs (mem_of_mem_erase ht))))
  rw [card_erase_of_mem li] at top
  have first: (I.biUnion id).card ≤ 6 + (I.card - 1) * 7 := by
    have eq: l ∪ (I.erase l).biUnion id = I.biUnion id := by
      change id l ∪ _ = _
      rw [← biUnion_insert,insert_erase li]
    rw [← eq]
    exact (card_union_le ..).trans (Nat.add_le_add sz.le top)
  have inc: (C.biUnion id).erase x ⊆ (I.biUnion id) ∪ J.biUnion (fun t => t ∩ K.biUnion id) := by
    intro y hy
    obtain ⟨ne,yc⟩ := mem_erase.mp hy
    by_cases yi: y ∈ I.biUnion id
    · exact mem_union_left _ yi
    obtain ⟨m,mc,ym⟩ := mem_biUnion.mp yc
    have mk: m ∈ K := mem_sdiff.mpr ⟨mc,fun mi => yi (mem_biUnion.mpr ⟨m,mi,ym⟩)⟩
    have ys: y ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,c.sub yc⟩
    obtain ⟨t,ts,yt⟩ := mem_biUnion.mp ys
    have tj: t ∈ J := mem_sdiff.mpr ⟨ts,fun ti => yi (mem_biUnion.mpr ⟨t,ti,yt⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨t,tj,mem_inter.mpr ⟨yt,mem_biUnion.mpr ⟨m,mk,ym⟩⟩⟩)
  have lower := (card_le_card inc).trans ((card_union_le ..).trans
    (Nat.add_le_add first card_biUnion_le))
  rw [card_erase_of_mem (hx),c.thirty] at lower
  have each (t) (ht: t ∈ J): (t ∩ K.biUnion id).card ≤ K.card := by
    obtain ⟨ts,ti⟩ := mem_sdiff.mp ht
    have a: t ∩ K.biUnion id ⊆ K.biUnion (fun m => t ∩ m) := by
      intro p hp
      obtain ⟨pt,pk⟩ := mem_inter.mp hp
      obtain ⟨m,mk,pm⟩ := mem_biUnion.mp pk
      exact mem_biUnion.mpr ⟨m,mk,mem_inter.mpr ⟨pt,pm⟩⟩
    have b := (card_le_card a).trans (card_biUnion_le_card_mul _ _ 1 fun m hm =>
      (co.2.1 t ts).overlap (c.lines _ (mem_sdiff.mp hm).1) (by
        intro eq
        subst m
        exact ti (mem_inter.mpr ⟨ts,(mem_sdiff.mp hm).1⟩)))
    simpa only [mul_one] using b
  have k := sum_le_sum each
  rw [sum_const,smul_eq_mul,jn,kn] at k
  have i1: I.card = 1 := by
    rcases (show I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega) with a|a|a
    · exact a
    · rw [a] at k
      omega
    · rw [a] at k
      omega
  exact i1

theorem Carrier.clip (h: Data X Z S) (c: Carrier X C)
    (hl: l ∈ C) (sz: l.card = 6) (hx: x ∈ C.biUnion id) (lx: l ∈ S x) :
    (C.filter fun m => m.card = 5).card ≤ 1 := by
  have one := c.six_alone h hl sz hx lx
  let T := (S x).erase l
  have co := h.cov x (c.sub hx)
  have tc: T.card = 6 := by unfold T; rw [card_erase_of_mem lx,co.1]
  have small (m) (hm: m ∈ C.erase l) :
      (m ∩ T.biUnion id).card + (if m.card = 5 then 1 else 0) ≤ 6 := by
    split
    · next e => have a: (m ∩ T.biUnion id).card ≤ m.card := card_le_card inter_subset_left
                omega
    · obtain ⟨ne,mc⟩ := mem_erase.mp hm
      have mt: m ∉ S x := fun ms => ne (card_le_one.mp one.le m
        (mem_inter.mpr ⟨ms,mc⟩) l (mem_inter.mpr ⟨lx,hl⟩))
      have i: m ∩ T.biUnion id ⊆ T.biUnion fun n => m ∩ n := by
        intro y hy
        obtain ⟨ym,yt⟩ := mem_inter.mp hy
        obtain ⟨n,hn,yn⟩ := mem_biUnion.mp yt
        exact mem_biUnion.mpr ⟨n,hn,mem_inter.mpr ⟨ym,yn⟩⟩
      have bd := (card_le_card i).trans (card_biUnion_le_card_mul _ _ 1 fun n hn =>
        (c.lines m mc).overlap (co.2.1 n (mem_of_mem_erase hn)) fun e => mt (e ▸ mem_of_mem_erase hn))
      rw [tc] at bd
      exact bd
  have lo: (C.biUnion id).erase x ⊆ l ∪ (C.erase l).biUnion (fun m => m ∩ T.biUnion id) := by
    intro p hp
    obtain ⟨ne,pc⟩ := mem_erase.mp hp
    by_cases pl: p ∈ l
    · exact mem_union_left _ pl
    obtain ⟨m,mc,pm⟩ := mem_biUnion.mp pc
    have ps: p ∈ (S x).biUnion id := by rw [co.2.2]; exact mem_erase.mpr ⟨ne,c.sub pc⟩
    obtain ⟨n,ns,pn⟩ := mem_biUnion.mp ps
    exact mem_union_right _ (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨fun e => pl (e ▸ pm),mc⟩,
      mem_inter.mpr ⟨pm,mem_biUnion.mpr ⟨n,mem_erase.mpr ⟨fun e => pl (e ▸ pn),ns⟩,pn⟩⟩⟩)
  have le := (card_le_card lo).trans ((card_union_le ..).trans
    (Nat.add_le_add (le_refl _) card_biUnion_le))
  rw [card_erase_of_mem hx,c.thirty,sz] at le
  have up := sum_le_sum small
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_erase_of_mem hl,c.five] at up
  have same: (C.erase l).filter (fun t => t.card = 5) = C.filter (fun t => t.card = 5) := by
    ext m
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun a => ⟨a.1.2,a.2⟩
    rintro ⟨mc,ms⟩
    exact ⟨⟨fun e => by rw [e] at ms; omega,mc⟩,ms⟩
  rw [same] at up
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l: F} {C: D} {S: Point → D}

noncomputable def toll (X Z: F) (S: Point → D) (l: F) :=
  1980 * weight l + (if l.card = 7 then 4617 else 0)
    - (2 * (∑ y ∈ paid Z S l, charge X S y l) +
      5937 * (if l.card = 7 then surplus (X \ Z) S l else 0))

theorem Carrier.toll_base (h: Data X Z S) (c: Carrier X C) (hl: l ∈ C) :
    (if l.card = 5 then 25740 else if l.card = 6 then
        (if (users Z S l).card = 0 ∨ 2 ≤ (C.filter fun m => m.card = 5).card then 39600 else 34110)
      else if Peak X S l then 30372 else if (users Z S l).card = 0 then 42246 else 38499)
      + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
        5937 * (if l.card = 7 then surplus (X \ Z) S l else 0))
      ≤ 1980 * weight l + (if l.card = 7 then 4617 else 0) := by
  have pay: paid Z S l ⊆ users Z S l := fun _ hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,active_sub (mem_filter.mp hp).2⟩
  have zero (e: (users Z S l).card = 0): (∑ y ∈ paid Z S l, charge X S y l) = 0 := by
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_card pay).trans e.le))
    rw [emp,sum_empty]
  have hi := h.cap _ (c.lines _ hl)
  have lo := (c.priv h hl).trans (card_le_card sdiff_subset)
  rcases (show l.card = 5 ∨ l.card = 6 ∨ l.card = 7 by omega) with sz|sz|sz
  · simp [sz,weight,hit,c.five_cost h hl sz]
  · simp only [sz,weight,hit]
    have six := c.six_tight h hl sz
    by_cases emp: (users Z S l).card = 0
    · rw [zero emp]
      split_ifs <;> omega
    have one: (C.filter fun m => m.card = 5).card ≤ 1 := by
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero emp)
      exact c.clip h hl sz (c.core h (mem_filter.mp hp).1) (mem_filter.mp hp).2
    split_ifs <;> omega
  · have out: surplus (X \ Z) S l = (users (C.biUnion id \ Z) S l).card := by
      rw [surplus,c.outside h hl,Nat.add_sub_cancel]
    rw [out]
    by_cases pk: (users X S l).card = 11
    · have hot := c.seven_hot h hl sz pk
      simp [sz,Peak,pk,weight,hit]
      omega
    have cold := c.seven_cold h hl sz pk
    simp [sz,Peak,pk,weight,hit]
    split
    · next e => have z := zero (card_eq_zero.mpr e)
                omega
    · omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X R l: F} {C: D} {G: Finset D} {S: Point → D}

theorem strict_fees (h: Data X R S) (bg: Blocks X G) (many: 2 ≤ G.card)
    (eq: C = G.biUnion id) :
    G.card * (∑ l ∈ (XM.traces X).filter (Outside C), fee (X \ R) S l) +
      4617 * ((C.filter fun l => l.card = 7).card * (G.card - 1)) ≤
      13851 * G.card + 4617 * (∑ l ∈ C.filter (fun l => l.card = 7), ((users (X \ R) S l).card - 6)) := by
  let T := (XM.traces X).filter (Outside C)
  let U := C.filter fun l => l.card = 7
  have dis: Disjoint T U := disjoint_left.mpr fun _ ht hu =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hu).1
  have gd (l) (hl: l ∈ T ∪ U): IsLine X l ∧ l.card = 7 := by
    rcases mem_union.mp hl with t | u
    · exact ⟨XM.trace_mem.mp (mem_filter.mp t).1,(mem_filter.mp t).2.2⟩
    obtain ⟨lc,ls⟩ := mem_filter.mp u
    rw [eq] at lc
    obtain ⟨A,ha,al⟩ := mem_biUnion.mp lc
    exact ⟨(bg.car _ ha).lines _ al,ls⟩
  have bd := block_budget h bg _ gd
  rw [sum_union dis] at bd
  have ext := sum_le_sum (s:=T) (fun l _ => external_fee h bg many l)
  rw [← mul_sum,← mul_sum] at ext
  have point (l) (hl: l ∈ U): G.card - 1 ≤ emptyBlocks X G S l + ((users (X \ R) S l).card - 6) := by
    have lc := (mem_filter.mp hl).1
    have c := count_blocks h bg l
    rw [← eq,if_pos lc] at c
    omega
  have car := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib] at car
  have arith (a b c d e f g: ℕ) (p: a + b ≤ c * 3)
      (q: d ≤ 4617 * a) (r: e ≤ b + f) (s: f ≤ g) :
      d + 4617 * e ≤ 13851 * c + 4617 * g := by omega
  exact arith _ _ _ _ _ _ _ bd ext car le_rfl

theorem strict_sides (h: Data X R S) (m: ∀ A ∈ G, Carrier X A) (dis: Apart X G) :
    ∃ T, Sides X R S (G.biUnion id) T ∧
      9 * G.card ≤ (∑ l ∈ G.biUnion id, (if l.card = 7 then surplus (X \ R) S l else 0)) + ∑ l ∈ T, (users (X \ R) S l).card := by
  choose! Y size good using fun A (ha: A ∈ G) => three_sides h (m A ha)
  let C := G.biUnion id
  let U := G.biUnion Y
  let T := U \ C
  let P := fun l => G.filter fun A => l ∈ Y A
  let B := fun A: D => X \ A.biUnion id
  have out (A) (ha: A ∈ G): B A ⊆ X \ R := by
    intro x hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨p,fun r => q ((m A ha).core h r)⟩
  have inc (A) (ha: A ∈ G) (l): users (B A) S l ⊆ users (X \ R) S l :=
    fun _ hy => mem_filter.mpr ⟨out A ha (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have side: Sides X R S C T := by
    intro l hl
    obtain ⟨lu,lc⟩ := mem_sdiff.mp hl
    obtain ⟨A,ha,la⟩ := mem_biUnion.mp lu
    obtain ⟨p,_,q,b⟩ := good A ha l la
    exact ⟨p,lc,q,b.trans (card_le_card (inc A ha l))⟩
  refine ⟨T,side,?_⟩
  have each (l) (hl: l ∈ U ∪ C): 3 * (P l).card ≤
      (if l ∈ C then (if l.card = 7 then surplus (X \ R) S l else 0) else 0) +
      (if l ∈ T then (users (X \ R) S l).card else 0) := by
    let V := (P l).biUnion fun A => users (B A) S l
    have inside: V ⊆ users (X \ R) S l :=
      biUnion_subset.mpr fun A ha => inc A (mem_filter.mp ha).1 l
    have many: 3 * (P l).card ≤ V.card := by
      have d: Set.PairwiseDisjoint (P l: Set D) (fun A => users (B A) S l) := by
        intro A ha D' hd ne
        exact (dis A (mem_filter.mp ha).1 D' (mem_filter.mp hd).1 ne).mono
          (filter_subset _ _) (filter_subset _ _)
      unfold V
      rw [card_biUnion d]
      have count := sum_le_sum (s := P l) (fun A ha =>
        (good A (mem_filter.mp ha).1 l (mem_filter.mp ha).2).2.2.2)
      rw [sum_const,smul_eq_mul,mul_comm] at count
      exact count
    by_cases lc: l ∈ C
    · rw [if_pos lc]
      refine le_trans ?_ (Nat.le_add_right _ _)
      obtain ⟨D',hd,ld⟩ := mem_biUnion.mp lc
      have c := m D' hd
      have dv: Disjoint V (B D') := by
        rw [disjoint_left]
        intro x hx xd
        obtain ⟨A,ha,xa⟩ := mem_biUnion.mp hx
        obtain ⟨ag,la⟩ := mem_filter.mp ha
        have ne: A ≠ D' := by
          intro eq
          subst D'
          exact (good A ag l la).2.1 ld
        exact disjoint_left.mp (dis A ag D' hd ne) (mem_filter.mp xa).1 xd
      have vs: V ∪ B D' ⊆ users (X \ R) S l :=
        union_subset inside fun _ hx => mem_filter.mpr ⟨out D' hd hx,c.cover h _ hx ld⟩
      have z := card_le_card vs
      have six: (B D').card = 6 := c.out_count h
      rw [card_union_of_disjoint dv,six] at z
      by_cases seven: l.card = 7
      · rw [if_pos seven]
        unfold surplus
        omega
      rw [if_neg seven]
      have cap := h.lim l (c.lines l ld)
      have sz := h.cap _ (c.lines l ld)
      have sub: users (X \ R) S l ⊆ users X S l := fun _ hp =>
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      have b := card_le_card sub
      split_ifs at cap <;> omega
    have lt: l ∈ T := mem_sdiff.mpr ⟨(mem_union.mp hl).resolve_right lc,lc⟩
    rw [if_neg lc,if_pos lt,zero_add]
    exact many.trans (card_le_card inside)
  have total: (∑ l ∈ U ∪ C, (P l).card) = G.card * 3 := by
    simp only [P,card_filter]
    rw [sum_comm]
    have count (A) (ha: A ∈ G): (∑ l ∈ U ∪ C, if l ∈ Y A then 1 else 0) = 3 := by
      have sub: Y A ⊆ U ∪ C :=
        fun _ hx => mem_union_left _ (mem_biUnion.mpr ⟨A,ha,hx⟩)
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,size A ha]
    rw [sum_congr rfl count,sum_const,smul_eq_mul]
  have ct: C ⊆ U ∪ C := subset_union_right
  have tt: T ⊆ U ∪ C := sdiff_subset.trans subset_union_left
  have count := sum_le_sum each
  rw [← mul_sum,total,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at count
  simp only [filter_mem_eq_inter,inter_eq_right.mpr ct,inter_eq_right.mpr tt] at count
  rw [← sum_filter]
  exact le_trans (by omega: 9 * G.card ≤ 3 * (G.card * 3)) count

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l: F} {C D₁ D₂: D} {S: Point → D}

theorem Carrier.toll_exact (h: Data X Z S) (c: Carrier X C) (hl: l ∈ C) :
    toll X Z S l + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
      5937 * (if l.card = 7 then surplus (X \ Z) S l else 0)) =
      1980 * weight l + (if l.card = 7 then 4617 else 0) :=
  Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (c.toll_base h hl))

theorem Carrier.no_peak_bill (h: Data X Z S) (c: Carrier X C)
    (a: F) (ha: a ∈ C) (none: ∀ x ∈ Z, a ∉ S x)
    (n: ∀ l ∈ C, l.card ≠ 5 ∧ ¬ Peak X S l) :
    176040 ≤ ∑ l ∈ C, toll X Z S l := by
  have bound (l: F) (hl: l ∈ C): 34110 + (if l = a then 5490 else 0) ≤ toll X Z S l := by
    have z (e: l = a): (users Z S l).card = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun x hx => e.symm ▸ none x hx
    have b := c.toll_base h hl
    rw [← c.toll_exact h hl] at b
    have d := Nat.le_of_add_le_add_right b
    rw [if_neg (n l hl).1,if_neg (n l hl).2] at d
    by_cases e: l = a
    · have small := z e
      rw [if_pos e]
      split_ifs at d <;> omega
    rw [if_neg e]
    split_ifs at d <;> omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,c.five,sum_ite_eq' _ a,if_pos ha] at total
  exact total

theorem two_tolls (h: Data X Z S) (z: Z.card = 24) (d: Carrier X D₁) (e: Carrier X D₂)
    (sep: Disjoint D₁ D₂) (apart: Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id)) :
    (∑ l ∈ D₁, toll X Z S l) + (∑ l ∈ D₂, toll X Z S l) ≤ 351882 := by
  let G: Finset D := {D₁,D₂}
  have ne: D₁ ≠ D₂ := by
    intro a
    subst D₂
    rw [disjoint_self] at apart
    have := d.out_count h
    rw [apart] at this
    contradiction
  have n: G.card = 2 := by simp [G,ne]
  have bg: Blocks X G := by
    constructor
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d,e]
    · intro A ha
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [d.residual h,e.residual h]
    · intro A ha B hb ab
      simp only [G,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact apart | exact apart.symm
  have eq: D₁ ∪ D₂ = G.biUnion id := by simp [G]
  obtain ⟨T,ts,lo⟩ := strict_sides h bg.car bg.apart
  rw [← eq] at ts
  rw [← eq,n] at lo
  have f := strict_fees h bg n.ge eq
  rw [n,show 2 - 1 = (1: ℕ) by decide,mul_one,sum_filter,sum_filter,← sum_filter] at f
  have lines (l) (hl: l ∈ D₁ ∪ D₂): IsLine X l := (mem_union.mp hl).elim (d.lines _) (e.lines _)
  have c := mixed_units h lines ts
  rw [z] at c
  have per (l) (hl: l ∈ D₁ ∪ D₂) :
      toll X Z S l + (2 * (∑ y ∈ paid Z S l, charge X S y l) +
        5937 * (if l.card = 7 then surplus (X \ Z) S l else 0)) =
        1980 * weight l + (if l.card = 7 then 4617 else 0) :=
    (mem_union.mp hl).elim (d.toll_exact h) (e.toll_exact h)
  have t := sum_congr rfl per
  simp only [sum_add_distrib,← mul_sum] at t
  have hits: (∑ l ∈ D₁ ∪ D₂, if l.card = 7 then 4617 else 0) =
      ((D₁ ∪ D₂).filter fun l => l.card = 7).card * 4617 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
  rw [hits] at t
  rw [← sum_union sep]
  have ar (a b c d e f g k: ℕ)
      (p: 18450 * 24 + a + 990 * b + 660 * c ≤ 616770 + d + e)
      (q: 2 * e + 4617 * f ≤ 13851 * 2 + 4617 * g)
      (r: 9 * 2 ≤ g + c)
      (s: k + (2 * d + 5937 * g) = 1980 * b + f * 4617): k ≤ 351882 := by omega
  exact ar _ _ _ _ _ _ _ _ c f lo t

theorem five_or_peak (h: Data X Z S) (z: Z.card = 24) (d: Carrier X D₁) (e: Carrier X D₂)
    (sep: Disjoint D₁ D₂) (apart: Disjoint (X \ D₁.biUnion id) (X \ D₂.biUnion id))
    (a b: F) (ha: a ∈ D₁) (hb: b ∈ D₂)
    (none: ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) :
    ∃ l ∈ D₁ ∪ D₂, l.card = 5 ∨ Peak X S l := by
  by_contra! bad
  have p := d.no_peak_bill h a ha (fun x hx => (none x hx).1) (fun l hl => bad l (mem_union_left _ hl))
  have q := e.no_peak_bill h b hb (fun x hx => (none x hx).2) (fun l hl => bad l (mem_union_right _ hl))
  have := (Nat.add_le_add p q).trans (two_tolls h z d e sep apart)
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b: F} {R C T: D} {S: Point → D}

theorem idle_meets (h: Data X Z S) (car: Carrier X R)
    (al: IsLine X a) (out: a ∉ R) (ca: (a ∩ (X \ R.biUnion id)).card = 2)
    (zero: (users (X \ R.biUnion id) S a).card = 0)
    (bl: IsLine X b) (cb: (b ∩ (X \ R.biUnion id)).card = 3) :
    ∃ y ∈ X \ R.biUnion id, y ∈ a ∧ y ∈ b := by
  let Y := X \ R.biUnion id
  by_contra! bad
  have dis: Disjoint (a ∩ Y) (b ∩ Y) :=
    disjoint_left.mpr fun y ha hb => bad y (mem_inter.mp ha).2
      (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have br: b ∉ R := by
    intro hb
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (b ∩ Y).card from by rw [show (b ∩ Y).card = 3 from cb]; decide)
    exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_biUnion.mpr ⟨b,hb,(mem_inter.mp hx).1⟩)
  have ne: a ≠ b := fun e => by rw [e] at ca; omega
  let P := insert a (insert b R)
  have pc: P.card = 7 := by
    unfold P
    rw [card_insert_of_notMem (by simp [ne,out]),card_insert_of_notMem br,car.five]
  have eq: P.biUnion id = R.biUnion id ∪ ((a ∩ Y) ∪ (b ∩ Y)) := by
    simp only [P,biUnion_insert,id_eq]
    ext y
    have asub: y ∈ a → y ∈ X := fun e => al.sub e
    have bsub: y ∈ b → y ∈ X := fun e => bl.sub e
    simp only [Y,mem_union,mem_inter,mem_sdiff]
    tauto
  have dis': Disjoint (R.biUnion id) ((a ∩ Y) ∪ (b ∩ Y)) := by
    refine disjoint_left.mpr fun y yr hu => ?_
    rcases mem_union.mp hu with hy|hy <;> exact (mem_sdiff.mp (mem_inter.mp hy).2).2 yr
  have m: MaxUnion X P := by
    constructor
    · intro l hl
      simp only [P,mem_insert] at hl
      rcases hl with rfl|rfl|e
      · exact al
      · exact bl
      exact car.lines _ e
    rw [eq,card_union_of_disjoint dis',card_union_of_disjoint dis,pc,car.thirty]
    change 30 + ((a ∩ (X \ R.biUnion id)).card + (b ∩ (X \ R.biUnion id)).card) + _ = _
    rw [ca,cb]
    decide
  obtain ⟨count,use⟩ := m.off_users h.gc h.cov pc.le
  rw [pc] at count
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (X \ P.biUnion id).card by rw [count]; decide)
  have sub: R.biUnion id ⊆ P.biUnion id := by rw [eq]; exact subset_union_left
  have inY: y ∈ Y := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun e => (mem_sdiff.mp hy).2 (sub e)⟩
  have pos := card_pos.mpr (show (users (X \ R.biUnion id) S a).Nonempty from
    ⟨y,mem_filter.mpr ⟨inY,use y hy (mem_insert_self ..)⟩⟩)
  omega

theorem pair_apart (yc: Y.card = 6)
    (al: IsLine X a) (ca: (a ∩ Y).card = 2)
    (bl: IsLine X b) (cb: (b ∩ Y).card = 2) (ab: a ≠ b)
    (tc: 3 ≤ T.card) (sides: ∀ l ∈ T, IsLine X l ∧ (l ∩ Y).card = 3 ∧
      (∃ y ∈ Y, y ∈ a ∧ y ∈ l) ∧ (∃ y ∈ Y, y ∈ b ∧ y ∈ l)) :
    Disjoint (a ∩ Y) (b ∩ Y) := by
  apply disjoint_left.mpr
  intro y ha hb
  obtain ⟨ya,yy⟩ := mem_inter.mp ha
  have yb := (mem_inter.mp hb).1
  let N := (a ∩ Y) ∪ (b ∩ Y)
  have ns: N ⊆ Y := union_subset inter_subset_right inter_subset_right
  have yn: y ∈ N := mem_union_left _ ha
  have nc: N.card = 3 := by
    have pos: 0 < ((a ∩ Y) ∩ (b ∩ Y)).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨ha,hb⟩⟩
    have inc: (a ∩ Y) ∩ (b ∩ Y) ⊆ a ∩ b :=
      subset_inter (inter_subset_left.trans inter_subset_left)
        (inter_subset_right.trans inter_subset_left)
    have hi := (card_le_card inc).trans (al.overlap bl ab)
    have eq := card_union_add_card_inter (a ∩ Y) (b ∩ Y)
    unfold N
    omega
  have large (l) (hl: l ∈ T) (yl: y ∈ l): 2 ≤ ((l ∩ Y) \ N).card := by
    obtain ⟨ll,lc,_⟩ := sides l hl
    have la: l ≠ a := fun e => by rw [e] at lc; omega
    have lb: l ≠ b := fun e => by rw [e] at lc; omega
    have ss: (l ∩ Y) ∩ N ⊆ {y} := by
      intro x hx
      obtain ⟨xm,xn⟩ := mem_inter.mp hx
      apply mem_singleton.mpr
      rcases mem_union.mp xn with xa|xb
      · exact card_le_one.mp (ll.overlap al la) x
          (mem_inter.mpr ⟨(mem_inter.mp xm).1,(mem_inter.mp xa).1⟩) y (mem_inter.mpr ⟨yl,ya⟩)
      exact card_le_one.mp (ll.overlap bl lb) x
        (mem_inter.mpr ⟨(mem_inter.mp xm).1,(mem_inter.mp xb).1⟩) y (mem_inter.mpr ⟨yl,yb⟩)
    have hi := card_le_card ss
    rw [card_singleton] at hi
    have := card_sdiff_add_card_inter (l ∩ Y) N
    omega
  have few: (T.filter fun l => y ∈ l).card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    obtain ⟨lt,yl⟩ := mem_filter.mp hl
    obtain ⟨mt,ym⟩ := mem_filter.mp hm
    by_contra ne
    have dis: Disjoint ((l ∩ Y) \ N) ((m ∩ Y) \ N) := by
      apply disjoint_left.mpr
      intro z zl zm
      have overlap := (sides l lt).1.overlap (sides m mt).1 ne
      have e := card_le_one.mp overlap z (mem_inter.mpr
        ⟨(mem_inter.mp (mem_sdiff.mp zl).1).1,(mem_inter.mp (mem_sdiff.mp zm).1).1⟩)
        y (mem_inter.mpr ⟨yl,ym⟩)
      exact (mem_sdiff.mp zl).2 (e.symm ▸ yn)
    have inc: ((l ∩ Y) \ N) ∪ ((m ∩ Y) \ N) ⊆ Y \ N := union_subset
      (sdiff_subset_sdiff inter_subset_right Subset.rfl)
      (sdiff_subset_sdiff inter_subset_right Subset.rfl)
    have hi := card_le_card inc
    rw [card_union_of_disjoint dis,card_sdiff_of_subset ns,yc,nc] at hi
    have h1 := large l lt yl
    have h2 := large m mt ym
    omega
  have outside (l) (hl: l ∈ T) (no: y ∉ l): N.erase y ⊆ l := by
    obtain ⟨_,_,⟨u,uy,ua,ul⟩,⟨v,vy,vb,vl⟩⟩ := sides l hl
    have aa: (a ∩ Y).erase y ⊆ l := by
      have eq: (a ∩ Y).erase y = {u} := Eq.symm (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨fun e => no (e ▸ ul),mem_inter.mpr ⟨ua,uy⟩⟩))
        (by rw [card_erase_of_mem ha,ca,card_singleton]))
      rw [eq]; exact singleton_subset_iff.mpr ul
    have bb: (b ∩ Y).erase y ⊆ l := by
      have eq: (b ∩ Y).erase y = {v} := Eq.symm (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨fun e => no (e ▸ vl),mem_inter.mpr ⟨vb,vy⟩⟩))
        (by rw [card_erase_of_mem hb,cb,card_singleton]))
      rw [eq]; exact singleton_subset_iff.mpr vl
    intro z hz
    obtain ⟨ne,zz⟩ := mem_erase.mp hz
    rcases mem_union.mp zz with xa|xb
    · exact aa (mem_erase.mpr ⟨ne,xa⟩)
    exact bb (mem_erase.mpr ⟨ne,xb⟩)
  have also: (T.filter fun l => y ∉ l).card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    obtain ⟨lt,nl⟩ := mem_filter.mp hl
    obtain ⟨mt,nm⟩ := mem_filter.mp hm
    by_contra ne
    have hi := (card_le_card (subset_inter (outside l lt nl) (outside m mt nm))).trans
      ((sides l lt).1.overlap (sides m mt).1 ne)
    rw [card_erase_of_mem yn,nc] at hi
    omega
  have cnt := card_filter_add_card_filter_not (s := T) (fun l => y ∈ l)
  have arith (d e: ℕ) (f: d ≤ 1) (g: e ≤ 1) (eq: d + e = T.card): False := by omega
  exact arith _ _ few also cnt

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b: F} {R C T: D} {S: Point → D}

theorem idle_two (h: Data X Z S) (car: Carrier X R)
    (al: IsLine X a) (ar: a ∉ R) (az: a.card = 7)
    (au: (users (X \ R.biUnion id) S a).card = 0) :
    (a ∩ (X \ R.biUnion id)).card = 2 := by
  have lo := car.sec al ar az
  have hi := (Secants.triples h car).1 a al
  by_contra bad
  have too := Secants.triple_users h car (car.out_count h) al (by omega)
  omega

theorem idle_apart (h: Data X Z S) (car: Carrier X R)
    (al: IsLine X a) (ar: a ∉ R) (az: a.card = 7)
    (au: (users (X \ R.biUnion id) S a).card = 0)
    (bl: IsLine X b) (br: b ∉ R) (bz: b.card = 7)
    (bu: (users (X \ R.biUnion id) S b).card = 0)
    (ab: a ≠ b) :
    Disjoint (a ∩ (X \ R.biUnion id)) (b ∩ (X \ R.biUnion id)) := by
  let Y := X \ R.biUnion id
  let M := (traces X).filter fun l => (l ∩ Y).card = 3
  obtain ⟨_,trip⟩ := Secants.triples h car
  change 9 ≤ ∑ l ∈ M, (l ∩ Y).card.choose 2 at trip
  have val (l) (hl: l ∈ M): (l ∩ Y).card.choose 2 = 3 := by
    rw [(mem_filter.mp hl).2]
    decide
  rw [sum_congr rfl val,sum_const,smul_eq_mul] at trip
  have ca := idle_two h car al ar az au
  have cb := idle_two h car bl br bz bu
  refine pair_apart (car.out_count h) al ca bl cb ab (show 3 ≤ M.card by omega) ?_
  intro l hl
  obtain ⟨lt,eq⟩ := mem_filter.mp hl
  have ll := trace_mem.mp lt
  exact ⟨ll,eq,idle_meets h car al ar ca au ll eq,idle_meets h car bl br cb bu ll eq⟩

theorem cross_once (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (large: 24 ≤ Z.card)
    {l m n: F} (lr: l ∈ R) (mr: m ∈ R) (nr: n ∈ R)
    (lm: l ≠ m) (ln: l ≠ n) (mn: m ≠ n)
    (pm: ∃ x ∈ l ∩ m, x ∈ C.biUnion id)
    (pn: ∃ x ∈ l ∩ n, x ∈ C.biUnion id): False := by
  let V := C.biUnion id
  let U := (R.erase m).erase n
  have uc: U.card = 3 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨mn.symm,nr⟩),card_erase_of_mem mr,car.five]
  have lu: l ∈ U := mem_erase.mpr ⟨ln,mem_erase.mpr ⟨lm,lr⟩⟩
  have cap (t) (tr: t ∈ R): (t ∩ V).card ≤ 5 :=
    other.cross_le (car.lines _ tr) (disjoint_left.mp dif tr)
  have rem (t) (tr: t ∈ R) (pt: ∃ x ∈ l ∩ t, x ∈ V): ((t ∩ V) \ l).card ≤ 4 := by
    obtain ⟨x,hx,xv⟩ := pt
    have pos := card_pos.mpr (show ((t ∩ V) ∩ l).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx).2,xv⟩,(mem_inter.mp hx).1⟩⟩)
    have hi := cap t tr
    have eq := card_sdiff_add_card_inter (t ∩ V) l
    omega
  let A := U.biUnion fun t => t ∩ V
  have bound: A.card ≤ 15 := by
    have hi := card_biUnion_le_card_mul U (fun t => t ∩ V) 5
      (fun t ht => cap t (mem_of_mem_erase (mem_of_mem_erase ht)))
    rw [uc] at hi
    exact hi
  have sub: Z ⊆ A ∪ (((m ∩ V) \ l) ∪ ((n ∩ V) \ l)) := by
    intro x hx
    have xv: x ∈ V := other.core h hx
    by_cases xl: x ∈ l
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,lu,mem_inter.mpr ⟨xl,xv⟩⟩)
    obtain ⟨t,tr,xt⟩ := mem_biUnion.mp (car.core h hx)
    by_cases tm: t = m
    · subst t
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xt,xv⟩,xl⟩))
    by_cases tn: t = n
    · subst t
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xt,xv⟩,xl⟩))
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨t,mem_erase.mpr ⟨tn,mem_erase.mpr ⟨tm,tr⟩⟩,mem_inter.mpr ⟨xt,xv⟩⟩)
  have hi := (card_le_card sub).trans (card_union_le _ _)
  have hi' := card_union_le ((m ∩ V) \ l) ((n ∩ V) \ l)
  have p := rem m mr pm
  have q := rem n nr pn
  omega

theorem idle_peak_le_two (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (large: 24 ≤ Z.card) (ts: T ⊆ R)
    (peak: ∀ l ∈ T, l.card = 7 ∧ (users X S l).card = 11 ∧
      (users (X \ C.biUnion id) S l).card = 0): T.card ≤ 2 := by
  have touches (l m n) (lt: l ∈ T) (mt: m ∈ T) (nt: n ∈ T)
      (lm: l ≠ m) (ln: l ≠ n) (mn: m ≠ n) :
      ¬ Disjoint l m ∨ ¬ Disjoint l n := by
    obtain ⟨ls,us,_⟩ := peak l lt
    obtain ⟨q,_,_,_,_,_,rest⟩ := eleven_carrier h car (ts lt) ls us
    have meet (k) (kt: k ∈ T) (lk: l ≠ k) (kq: k ≠ q): ¬ Disjoint l k := by
      intro d
      have c := (rest k (mem_erase.mpr ⟨lk.symm,mem_erase.mpr ⟨kq,ts kt⟩⟩)).1
      rw [sdiff_eq_self_of_disjoint d.symm,(peak k kt).1] at c
      contradiction
    by_cases e: m = q
    · exact Or.inr (meet n nt ln (fun e' => mn (e.trans e'.symm)))
    exact Or.inl (meet m mt lm e)
  have within (l m) (lt: l ∈ T) (mt: m ∈ T) (lm: l ≠ m) (d: ¬ Disjoint l m) :
      ∃ x ∈ l ∩ m, x ∈ C.biUnion id := by
    obtain ⟨x,xl,xm⟩ := not_disjoint_iff.mp d
    refine ⟨x,mem_inter.mpr ⟨xl,xm⟩,?_⟩
    by_contra no
    have lo := car.lines l (ts lt)
    have mo := car.lines m (ts mt)
    obtain ⟨ls,_,lu⟩ := peak l lt
    obtain ⟨ms,_,mu⟩ := peak m mt
    have dis := idle_apart h other lo (disjoint_left.mp dif (ts lt)) ls lu
      mo (disjoint_left.mp dif (ts mt)) ms mu lm
    have xy: x ∈ X \ C.biUnion id := mem_sdiff.mpr ⟨lo.sub xl,no⟩
    exact disjoint_left.mp dis (mem_inter.mpr ⟨xl,xy⟩) (mem_inter.mpr ⟨xm,xy⟩)
  have isolated (l m n) (lt: l ∈ T) (mt: m ∈ T) (nt: n ∈ T)
      (lm: l ≠ m) (ln: l ≠ n) (mn: m ≠ n) (d: ¬ Disjoint l m): False := by
    rcases touches n l m nt lt mt ln.symm mn.symm lm with nl|nm
    · exact cross_once h car other dif large (ts lt) (ts mt) (ts nt) lm ln mn
        (within l m lt mt lm d) (within l n lt nt ln (fun e => nl e.symm))
    exact cross_once h car other dif large (ts mt) (ts lt) (ts nt) lm.symm mn ln
      (within m l mt lt lm.symm (fun e => d e.symm)) (within m n mt nt mn (fun e => nm e.symm))
  by_contra! many
  obtain ⟨U,ut,uc⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  obtain ⟨l,m,n,lm,ln,mn,rfl⟩ := card_eq_three.mp uc
  have lt: l ∈ T := ut (by simp)
  have mt: m ∈ T := ut (by simp)
  have nt: n ∈ T := ut (by simp)
  exact (touches l m n lt mt nt lm ln mn).elim
    (isolated l m n lt mt nt lm ln mn) (isolated l n m lt nt mt ln lm mn.symm)

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b: F} {R C T: D} {S: Point → D}

variable {l m q r: F} {x: Point}
theorem eleven_forbids_partner (h: Data X Z S) (ls: l.card = 7)
    (us: (users X S l).card = 11) (ne: l ≠ m)
    (co: ∀ x ∈ users X S l, m ∈ S x): False := by
  let B: D := {l,m}
  have common (x) (hx: x ∈ users X S l): B ⊆ S x :=
    insert_subset_iff.mpr ⟨(mem_filter.mp hx).2,singleton_subset_iff.mpr (co x hx)⟩
  have cnt: B.card = 2 := card_pair ne
  obtain ⟨V,_,_,sz,_,n⟩ := excess_union h.gc h.cov (by omega) (by omega)
    (show l ∈ B from mem_insert_self ..) (by omega) common (by omega) (by rw [ls,us];decide)
  have t: V.card = 2 ∨ V.card = 3 := by omega
  rcases t with e | e <;> rw [e,us] at n <;> revert n <;> decide

theorem eleven_distinct (h: Data X Z S) (_hl: IsLine X l) (ls: l.card = 7)
    (us: (users X S l).card = 11) (_hm: IsLine X m) (_ms: m.card = 7)
    (_vs: (users X S m).card = 11) (ne: l ≠ m)
    (eq: X \ users X S l = X \ users X S m): False := by
  apply eleven_forbids_partner h ls us ne
  intro x hx
  by_contra bad
  have out: x ∈ X \ users X S m :=
    mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun p => bad (mem_filter.mp p).2⟩
  rw [← eq] at out
  exact (mem_sdiff.mp out).2 hx

theorem six_alone (h: Data X Z S) (car: Carrier X R) (hx: x ∈ R.biUnion id)
    (lr: l ∈ R) (ls: l.card = 6) (lx: l ∈ S x): S x ∩ R = {l} := by
  obtain ⟨sz,lines,cov⟩ := h.cov x (car.sub hx)
  have flat (a: F) (ha: a ∈ R) (b: F) (hb: b ∈ R) (d: F) (hd: d ∈ R)
      (asize: a.card = 7) (bsize: b.card = 7) (dsize: d.card = 7)
      (ab: Disjoint a b) (ad: Disjoint a d) (bd: Disjoint b d): False := by
    have ne (p q: F) (pos: p.card = 7) (dis: Disjoint p q): p ≠ q := by
      rintro rfl
      rw [disjoint_iff_inter_eq_empty,inter_self] at dis
      rw [dis,card_empty] at pos
      omega
    have tt: ({a,b,d}: D).card = 3 := card_eq_three.mpr
      ⟨a,b,d,ne a b asize ab,ne a d asize ad,ne b d bsize bd,rfl⟩
    have lim := h.three _ (fun m hm => car.lines _ ((insert_subset_iff.mpr
      ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hd⟩⟩: ({a,b,d}: D) ⊆ R) hm)) tt
    rw [biUnion_insert,biUnion_insert,singleton_biUnion,id_eq,id_eq,id_eq,
      card_union_of_disjoint (disjoint_union_right.mpr ⟨ab,ad⟩),
      card_union_of_disjoint bd] at lim
    omega
  obtain ⟨le,ub⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.restriction
    car.five car.thirty hx sz cov (fun m hm => h.cap _ (car.lines m hm))
    (fun T ts tc => h.four T (fun t ht => car.lines t (ts ht)) tc) flat
    (fun r hr t ht ne => (car.lines r hr).overlap (lines t ht) ne) car.sub
  have mem: l ∈ S x ∩ R := mem_inter.mpr ⟨lx,lr⟩
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr mem)
  rw [card_singleton]
  by_contra! many
  have big := ub (by omega)
  have sm: ((S x ∩ R).erase l).card = 1 := by rw [card_erase_of_mem mem]; omega
  have cap := (card_biUnion_le (s := (S x ∩ R).erase l) (t := id)).trans
    (sum_le_sum fun t ht => h.cap t (lines t (mem_inter.mp (mem_erase.mp ht).2).1))
  rw [sum_const,smul_eq_mul,sm] at cap
  have join := card_union_le (id l) (((S x ∩ R).erase l).biUnion id)
  rw [← biUnion_insert,insert_erase mem,id_eq] at join
  omega

theorem six_seven_hit (h: Data X Z S) (car: Carrier X R) (hx: x ∈ R.biUnion id)
    (lr: l ∈ R) (ls: l.card = 6) (lx: l ∈ S x) {m: F} (mr: m ∈ R)
    (ms: m.card = 7) (dis: Disjoint l m): x ∈ m := by
  by_contra off
  obtain ⟨sz,lines,cov⟩ := h.cov x (car.sub hx)
  have out: m ∉ S x := by
    intro mx
    have mem: m ∈ S x ∩ R := mem_inter.mpr ⟨mx,mr⟩
    rw [six_alone h car hx lr ls lx,mem_singleton] at mem
    rw [mem] at ms
    omega
  have inc: m ⊆ ((S x).erase l).biUnion fun t => m ∩ t := by
    intro y hy
    have mem: y ∈ (S x).biUnion id := by
      rw [cov]
      exact mem_erase.mpr ⟨fun e => off (e ▸ hy),(car.lines m mr).sub hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp mem
    have ne: t ≠ l := fun e => disjoint_left.mp dis (e ▸ yt) hy
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,mem_inter.mpr ⟨hy,yt⟩⟩
  have cap := (card_le_card inc).trans (card_biUnion_le_card_mul _ _ 1
    fun t ht => (car.lines m mr).overlap (lines t (mem_erase.mp ht).2)
      (fun e => out (e.symm ▸ (mem_erase.mp ht).2)))
  rw [card_erase_of_mem lx,sz] at cap
  omega

structure Pin (X: F) (R: D) (S: Point → D) (l q: F): Prop where
  lr: l ∈ R
  ls: l.card = 7
  us: (users X S l).card = 11
  qr: q ∈ R
  ql: q ≠ l
  complement: (R.erase q).biUnion id = X \ users X S l
  privateSize: (q \ (R.erase q).biUnion id).card = 5
  privateEq: users (R.biUnion id) S l = q \ (R.erase q).biUnion id
  other: ∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧
    m \ ((R.erase q).erase m).biUnion id = m \ l

theorem pin_exists (h: Data X Z S) (car: Carrier X R)
    (lr: l ∈ R) (ls: l.card = 7) (us: (users X S l).card = 11) :
    ∃ q, Pin X R S l q := by
  obtain ⟨q,qr,ql,e,p,u,o⟩ := eleven_carrier h car lr ls us
  exact ⟨q,lr,ls,us,qr,ql,e,p,u,o⟩

theorem pin_distinct (h: Data X Z S) (car: Carrier X R)
    (p: Pin X R S l q) (w: Pin X R S m r) (ne: l ≠ m): q ≠ r := by
  rintro rfl
  exact eleven_distinct h (car.lines _ p.lr) p.ls p.us (car.lines _ w.lr) w.ls w.us
    ne (p.complement.symm.trans w.complement)

theorem Pin.drop (p: Pin X R S l q) (mr: m ∈ R) (ml: m ≠ l) (mq: m ≠ q) :
    (m \ l).card = 6 := (p.other m (mem_erase.mpr ⟨ml,mem_erase.mpr ⟨mq,mr⟩⟩)).1

theorem Pin.meet (p: Pin X R S l q) (mr: m ∈ R) (ml: m ≠ l) (mq: m ≠ q)
    (ms: m.card = 7): ¬ Disjoint l m := by
  intro d
  have hi := p.drop mr ml mq
  rw [sdiff_eq_self_of_disjoint d.symm,ms] at hi
  contradiction

theorem Pin.apart (p: Pin X R S l q) (mr: m ∈ R) (mq: m ≠ q)
    (ms: m.card = 6): Disjoint l m := by
  have ml: m ≠ l := fun e => by rw [e,p.ls] at ms; contradiction
  have eq := eq_of_subset_of_card_le (sdiff_subset: m \ l ⊆ m)
    (ms.trans (p.drop mr ml mq).symm).le
  exact disjoint_left.mpr fun _ xl xm => (mem_sdiff.mp (show _ ∈ m \ l by rw [eq];exact xm)).2 xl

theorem Pin.only (p: Pin X R S l q) {t: F} (mr: m ∈ R) (tr: t ∈ R)
    (ml: m ≠ l) (mq: m ≠ q) (tq: t ≠ q) (tm: t ≠ m)
    (xm: x ∈ m) (xt: x ∈ t): x ∈ l := by
  by_contra no
  have w := mem_sdiff.mpr ⟨xm,no⟩
  rw [← (p.other m (mem_erase.mpr ⟨ml,mem_erase.mpr ⟨mq,mr⟩⟩)).2] at w
  exact (mem_sdiff.mp w).2 (mem_biUnion.mpr
    ⟨t,mem_erase.mpr ⟨tm,mem_erase.mpr ⟨tq,tr⟩⟩,xt⟩)

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {Z X Y a b: F} {R C T: D} {S: Point → D}

variable {l m q r t u: F} {x: Point}

theorem Pin.commons (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (p: Pin X R S l q) (idle: (users (X \ C.biUnion id) S l).card = 0) :
    q ∩ C.biUnion id = q \ (R.erase q).biUnion id := by
  symm
  refine eq_of_subset_of_card_le ?_ ((other.cross_le (car.lines _ p.qr)
    (disjoint_left.mp dif p.qr)).trans p.privateSize.ge)
  intro y hy
  have yq := (mem_sdiff.mp hy).1
  refine mem_inter.mpr ⟨yq,?_⟩
  by_contra no
  have user: y ∈ users (R.biUnion id) S l := by rw [p.privateEq];exact hy
  have ys: y ∈ users (X \ C.biUnion id) S l := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨(car.lines _ p.qr).sub yq,no⟩,(mem_filter.mp user).2⟩
  rw [card_eq_zero.mp idle] at ys
  exact notMem_empty _ ys

theorem Pin.away (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (p: Pin X R S l q) (idle: (users (X \ C.biUnion id) S l).card = 0)
    (mr: m ∈ R) (qm: q ≠ m) (xq: x ∈ q) (xm: x ∈ m): x ∉ C.biUnion id := by
  intro xc
  have hx: x ∈ q ∩ C.biUnion id := mem_inter.mpr ⟨xq,xc⟩
  rw [Pin.commons car other dif p idle] at hx
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨qm.symm,mr⟩,xm⟩)

theorem two_peak_size (h: Data X Z S) (car: Carrier X R)
    (p: Pin X R S l q) (w: Pin X R S m r) (lm: l ≠ m)
    (tr: t ∈ R): t.card = 6 ∨ t.card = 7 := by
  have ub := h.cap _ (car.lines _ tr)
  have small (n v) (g: Pin X R S n v) (nt: t ≠ v): 6 ≤ t.card := by
    by_cases eq: t = n
    · rw [eq,g.ls];decide
    exact (g.drop tr eq nt).ge.trans (card_le_card sdiff_subset)
  have lb: 6 ≤ t.card := by
    by_cases a: t = q
    · exact small m r w (fun b => pin_distinct h car p w lm (a.symm.trans b))
    exact small l q p a
  omega

theorem idle_intersection (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C)
    (p: Pin X R S l q) (w: Pin X R S m r) (lm: l ≠ m)
    (lu: (users (X \ C.biUnion id) S l).card = 0)
    (mu: (users (X \ C.biUnion id) S m).card = 0)
    (xl: x ∈ l) (xm: x ∈ m): x ∈ C.biUnion id ∧ m ≠ q ∧ l ≠ r := by
  have xc: x ∈ C.biUnion id := by
    by_contra no
    have no' := idle_apart h other (car.lines _ p.lr) (disjoint_left.mp dif p.lr) p.ls lu
      (car.lines _ w.lr) (disjoint_left.mp dif w.lr) w.ls mu lm
    have xy := mem_sdiff.mpr ⟨(car.lines _ p.lr).sub xl,no⟩
    exact disjoint_left.mp no' (mem_inter.mpr ⟨xl,xy⟩) (mem_inter.mpr ⟨xm,xy⟩)
  exact ⟨xc,fun e => Pin.away car other dif p lu p.lr p.ql (e ▸ xm) xl xc,
    fun e => Pin.away car other dif w mu w.lr w.ql (e ▸ xl) xm xc⟩

theorem six_idle_apart (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C)
    (p: Pin X R S l q) (w: Pin X R S m r) (lm: l ≠ m)
    (lu: (users (X \ C.biUnion id) S l).card = 0)
    (mu: (users (X \ C.biUnion id) S m).card = 0)
    (tr: t ∈ R) (tc: t.card = 6): Disjoint l t := by
  by_cases tq: t = q
  · subst t
    have mq: m ≠ q := fun e => by rw [← e,w.ls] at tc; contradiction
    have qr := pin_distinct h car p w lm
    have touch := p.meet w.lr lm.symm mq w.ls
    obtain ⟨y,yl,ym⟩ := not_disjoint_iff.mp touch
    obtain ⟨_,_,lr⟩ := idle_intersection h car other dif p w lm lu mu yl ym
    apply disjoint_left.mpr
    intro z zl zq
    exact disjoint_left.mp (w.apart p.qr qr tc)
      (w.only tr p.lr mq.symm qr lr p.ql.symm zq zl) zq
  exact p.apart tr tq tc

theorem idle_third (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (large: 24 ≤ Z.card)
    (p: Pin X R S l q) (w: Pin X R S m r) (lm: l ≠ m)
    (lu: (users (X \ C.biUnion id) S l).card = 0)
    (mu: (users (X \ C.biUnion id) S m).card = 0)
    (tr: t ∈ R) (tc: t.card = 7) (tl: t ≠ l) (tm: t ≠ m) :
    0 < (users (X \ C.biUnion id) S t).card := by
  by_contra! zero
  have tu := Nat.eq_zero_of_le_zero zero
  have bad (a b u v) (pa: Pin X R S a u) (pb: Pin X R S b v) (ab: a ≠ b)
      (au: (users (X \ C.biUnion id) S a).card = 0)
      (bu: (users (X \ C.biUnion id) S b).card = 0)
      (ta: t ≠ a) (tb: t ≠ b) (ne: t ≠ u): False := by
    obtain ⟨x,xa,xt⟩ := not_disjoint_iff.mp (pa.meet tr ta ne tc)
    have xc: x ∈ C.biUnion id := by
      by_contra no
      have dis := idle_apart h other (car.lines _ pa.lr) (disjoint_left.mp dif pa.lr) pa.ls au
        (car.lines _ tr) (disjoint_left.mp dif tr) tc tu ta.symm
      have xy := mem_sdiff.mpr ⟨(car.lines _ pa.lr).sub xa,no⟩
      exact disjoint_left.mp dis (mem_inter.mpr ⟨xa,xy⟩) (mem_inter.mpr ⟨xt,xy⟩)
    have av: a ≠ v := by
      intro e
      exact Pin.away car other dif pb bu tr (e ▸ ta.symm) (e ▸ xa) xt xc
    obtain ⟨y,yb,ya⟩ := not_disjoint_iff.mp (pb.meet pa.lr ab av pa.ls)
    have yc := (idle_intersection h car other dif pa pb ab au bu ya yb).1
    exact cross_once h car other dif large pa.lr pb.lr tr ab ta.symm tb.symm
      ⟨y,mem_inter.mpr ⟨ya,yb⟩,yc⟩ ⟨x,mem_inter.mpr ⟨xa,xt⟩,xc⟩
  by_cases tq: t = q
  · exact bad m l r q w p lm.symm mu lu tm tl
      (fun e => pin_distinct h car p w lm (tq.symm.trans e))
  exact bad l m q r p w lm lu mu tl tm tq

theorem idle_sixes_unused (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C)
    (p: Pin X R S l q) (w: Pin X R S m r) (lm: l ≠ m)
    (lu: (users (X \ C.biUnion id) S l).card = 0)
    (mu: (users (X \ C.biUnion id) S m).card = 0)
    (tr: t ∈ R) (tc: t.card = 6) (ur: u ∈ R) (uc: u.card = 6) (tu: t ≠ u)
    (ut: 0 < (users (R.biUnion id) S t).card)
    (uu: 0 < (users (R.biUnion id) S u).card): False := by
  have both (s) (sr: s ∈ R) (sc: s.card = 6) (z) (hz: z ∈ users (R.biUnion id) S s) :
      z ∈ l ∩ m := by
    obtain ⟨zy,zs⟩ := mem_filter.mp hz
    exact mem_inter.mpr
      ⟨six_seven_hit h car zy sr sc zs p.lr p.ls
        (six_idle_apart h car other dif p w lm lu mu sr sc).symm,
       six_seven_hit h car zy sr sc zs w.lr w.ls
        (six_idle_apart h car other dif w p lm.symm mu lu sr sc).symm⟩
  obtain ⟨x,hx⟩ := card_pos.mp ut
  obtain ⟨y,hy⟩ := card_pos.mp uu
  have xy := card_le_one.mp ((car.lines _ p.lr).overlap (car.lines _ w.lr) lm) x
    (both t tr tc x hx) y (both u ur uc y hy)
  subst y
  obtain ⟨xa,xt⟩ := mem_filter.mp hx
  have use: u ∈ S x ∩ R := mem_inter.mpr ⟨(mem_filter.mp hy).2,ur⟩
  rw [six_alone h car xa tr tc xt,mem_singleton] at use
  exact tu use.symm

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Y Z l q a b: F} {C R T: D} {S: Point → D}

theorem strip_lines (sub: Y ⊆ X) (lines: ∀ m ∈ T, IsLine X m) {d: ℕ}
    (dep: ∀ x ∈ Y, ¬ CanSep (d + T.card) Y x) :
    ∀ x ∈ Y \ T.biUnion id, ¬ CanSep d (Y \ T.biUnion id) x := by
  induction T using Finset.induction_on generalizing Y with
  | empty => simpa using dep
  | @insert m T mt ih =>
    rw [card_insert_of_notMem mt,← Nat.add_assoc] at dep
    have rest := dep_remove_line sub (lines _ (mem_insert_self ..)) dep
    have st: Y \ m ⊆ X := sdiff_subset.trans sub
    have good (t) (ht: t ∈ T): IsLine X t := lines _ (mem_insert_of_mem ht)
    have eq: Y \ (m ∪ T.biUnion id) = (Y \ m) \ T.biUnion id := by
      ext x
      simp only [mem_sdiff,mem_union]
      tauto
    rw [biUnion_insert,id_eq,eq]
    exact ih st good rest

theorem dependent_curve {d: ℕ} (dep: ∀ x ∈ Y, ¬ CanSep d Y x)
    (small: Y.card ≤ (d+2)*(d+1)/2) :
    ∃ f: Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ Y, valAt p f = 0 := by
  rcases lt_or_eq_of_le small with s | s
  · exact small_vanishing _ _ s
  have pos: 0 < Y.card := by
    have := Nat.mul_le_mul (by omega: 2 ≤ d+2) (by omega: 1 ≤ d+1)
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨f,nz,fd,van⟩ := small_vanishing d (Y.erase x) (by rw [card_erase_of_mem hx];omega)
  refine ⟨f,nz,fd,?_⟩
  intro p hp
  by_cases e: p = x
  · subst p
    by_contra ne
    exact dep x hx ⟨f,fd,ne,fun z hz n => van z (mem_erase.mpr ⟨n,hz⟩)⟩
  exact van p (mem_erase.mpr ⟨e,hp⟩)

theorem Pin.nodes (h: Data X Z S) (p: Pin X R S l q) :
    let Y := X \ (l ∪ users X S l)
    (∀ y ∈ Y, ¬ CanSep 6 Y y) ∧ Y.card = 18 ∧ Y ⊆ ((R.erase q).erase l).biUnion id := by
  have ne: (X.filter fun x => ({l}: D) ⊆ S x).Nonempty := by
    rw [← card_pos]
    simp only [singleton_subset_iff]
    change 0 < (users X S l).card
    rw [p.us]
    decide
  obtain ⟨dep,n⟩ := residual_dep_count h.gc h.cov (d:=6)
    (show ({l}: D).card + 6 = 7 by simp) ne
  simp only [singleton_biUnion,id_eq,singleton_subset_iff] at dep n
  change  l.card + (users X S l).card + (X \ (l ∪ users X S l)).card = 36 at n
  rw [p.ls,p.us] at n
  refine ⟨dep,by omega,?_⟩
  intro x hx
  obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
  have c: x ∈ (R.erase q).biUnion id := by
    rw [p.complement]
    exact mem_sdiff.mpr ⟨hx,fun hu => nx (mem_union_right _ hu)⟩
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp c
  have ml: m ≠ l := by rintro rfl; exact nx (mem_union_left _ xm)
  exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ml,hm⟩,xm⟩

theorem Pin.three (h: Data X Z S) (c: Carrier X R) (p: Pin X R S l q)
    {m: F} (ml: IsLine X m) (mr: m ∉ R) :
    ((X \ (l ∪ users X S l)) ∩ m).card ≤ 3 := by
  have sub := (p.nodes h).2.2
  let K := (R.erase q).erase l
  have k: K.card = 3 := by
    unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨p.ql.symm,p.lr⟩),card_erase_of_mem p.qr,c.five]
  have b := card_biUnion_le_card_mul K (fun t => t ∩ m) 1 fun t ht =>
    let tr := mem_of_mem_erase (mem_of_mem_erase ht)
    (c.lines _ tr).overlap ml (fun e => mr (e ▸ tr))
  rw [k,mul_one] at b
  refine (card_le_card ?_).trans b
  intro x hx
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (sub (mem_inter.mp hx).1)
  exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xt,(mem_inter.mp hx).2⟩⟩

theorem cross_gap (other: Carrier X C) (al: IsLine X a)
    (ac: a ∉ C) (bc: b ∈ C) (gap: Disjoint a b) :
    (a ∩ C.biUnion id).card ≤ 4 := by
  have k := card_biUnion_le_card_mul (C.erase b) (fun t => a ∩ t) 1 fun t ht =>
    al.overlap (other.lines _ (mem_of_mem_erase ht)) (fun e => ac (e.symm ▸ mem_of_mem_erase ht))
  rw [card_erase_of_mem bc,other.five] at k
  refine (card_le_card ?_).trans k
  intro x hx
  obtain ⟨xa,xc⟩ := mem_inter.mp hx
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xc
  have ne: t ≠ b := by rintro rfl; exact disjoint_left.mp gap xa xt
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨ne,ht⟩,mem_inter.mpr ⟨xa,xt⟩⟩

theorem Pin.gap_pin (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id)) (many: 24 ≤ Z.card)
    (p: Pin X R S l q) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) :
    (users (X \ C.biUnion id) S l).card = (if q = a then 1 else 0) := by
  let B := (R.erase q).biUnion id
  let P := q \ B
  let D := C.biUnion id
  have num: P.card = 5 := p.privateSize
  have pp: P = users (R.biUnion id) S l := p.privateEq.symm
  have out: P \ D = users (X \ D) S l := by
    rw [pp]
    ext x
    constructor
    · intro hx
      obtain ⟨hu,no⟩ := mem_sdiff.mp hx
      obtain ⟨xr,s⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨car.sub xr,no⟩,s⟩
    intro hx
    obtain ⟨xo,s⟩ := mem_filter.mp hx
    obtain ⟨xx,no⟩ := mem_sdiff.mp xo
    have xr: x ∈ R.biUnion id := by
      by_contra bad
      exact disjoint_left.mp apart (mem_sdiff.mpr ⟨xx,bad⟩) xo
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨xr,s⟩,no⟩
  have inc: Z ⊆ (B ∩ D) ∪ (P ∩ D) := by
    intro x hx
    have xd := other.core h hx
    by_cases xb: x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨xb,xd⟩)
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (car.core h hx)
    have tq: t = q := by
      by_contra bad
      exact xb (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨bad,ht⟩,xt⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨tq ▸ (show x ∈ t from xt),xb⟩,xd⟩)
  have sum := (many.trans (card_le_card inc)).trans (card_union_le ..)
  have proj: B ∩ D ⊆ (R.erase q).biUnion (fun m => m ∩ D) := by
    intro x hx
    obtain ⟨xb,xd⟩ := mem_inter.mp hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xb
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xt,xd⟩⟩
  have count := (card_le_card proj).trans card_biUnion_le
  have gap4: (a ∩ D).card ≤ 4 :=
    cross_gap other (car.lines _ ar) (disjoint_left.mp dif ar) bc gap
  have charge (m) (hm: m ∈ R.erase q) :
      (m ∩ D).card + (if m = a then 1 else 0) ≤ 5 := by
    by_cases e: m = a
    · subst m
      rw [if_pos rfl]
      omega
    rw [if_neg e,add_zero]
    exact other.cross_le (car.lines _ (mem_of_mem_erase hm))
      (disjoint_left.mp dif (mem_of_mem_erase hm))
  have agg := sum_le_sum charge
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem p.qr,car.five,
    sum_ite_eq' _ a] at agg
  have hi: (P ∩ D).card ≤ (q ∩ D).card :=
    card_le_card (inter_subset_inter sdiff_subset Subset.rfl)
  change (users (X \ D) S l).card = _
  rw [← out,card_sdiff,inter_comm]
  by_cases e: q = a
  · subst q
    rw [if_pos rfl]
    split_ifs at agg <;> omega
  rw [if_neg e]
  rw [if_pos (mem_erase.mpr ⟨Ne.symm e,ar⟩)] at agg
  omega

theorem Pin.single_paid (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    {m t: F} (p: Pin X R S l q) (s: Pin X R S m t)
    (pu: 0 < (users (X \ C.biUnion id) S l).card)
    (su: 0 < (users (X \ C.biUnion id) S m).card): l = m := by
  rw [p.gap_pin h car other dif apart many ar bc gap] at pu
  rw [s.gap_pin h car other dif apart many ar bc gap] at su
  by_contra ne
  have dq := pin_distinct h car p s ne
  have qa: q = a := by by_contra n; rw [if_neg n] at pu; omega
  have ta: t = a := by by_contra n; rw [if_neg n] at su; omega
  exact dq (qa.trans ta.symm)

theorem Pin.gap_cut (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (p: Pin X R S l q) (idle: (users (X \ C.biUnion id) S l).card = 0)
    (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) :
    ((X \ (l ∪ users X S l)) ∩ b).card ≤ 2 := by
  have bound := cross_gap other (car.lines _ ar) (disjoint_left.mp dif ar) bc gap
  have aq: a ≠ q := by
    intro e
    subst q
    rw [p.commons car other dif idle,p.privateSize] at bound
    contradiction
  have al: a ≠ l := by
    intro e
    subst l
    have two := idle_two h other (car.lines _ ar) (disjoint_left.mp dif ar) p.ls idle
    have eq: a ∩ (X \ C.biUnion id) = a \ C.biUnion id := by
      ext y
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,(car.lines _ ar).sub v.1,v.2⟩⟩
    rw [eq,card_sdiff,inter_comm] at two
    have := p.ls
    omega
  let K := ((R.erase q).erase l).erase a
  have k: K.card = 2 := by
    unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨al,mem_erase.mpr ⟨aq,ar⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨p.ql.symm,p.lr⟩),card_erase_of_mem p.qr,car.five]
  have g (m) (hm: m ∈ K): m ∈ R :=
    mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hm))
  have d := card_biUnion_le_card_mul K (fun t => t ∩ b) 1 fun t ht =>
    (car.lines _ (g t ht)).overlap (other.lines _ bc)
      (fun e => disjoint_left.mp dif (g t ht) (e.symm ▸ bc))
  rw [k,mul_one] at d
  refine (card_le_card ?_).trans d
  intro x hx
  obtain ⟨xy,xb⟩ := mem_inter.mp hx
  obtain ⟨m,hm,xm⟩ := mem_biUnion.mp ((p.nodes h).2.2 xy)
  have ne: m ≠ a := by rintro rfl; exact disjoint_left.mp gap xm xb
  exact mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ne,hm⟩,mem_inter.mpr ⟨xm,xb⟩⟩

theorem Pin.conic (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (p: Pin X R S l q) (idle: (users (X \ C.biUnion id) S l).card = 0)
    (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) :
    let Y := X \ (l ∪ users X S l)
    let B := (X \ C.biUnion id) \ l
    let L := Y ∩ b
    B.card = 4 ∧ L.card = 2 ∧ (B ∪ L).card = 6 ∧
      (∀ x ∈ B ∪ L, ¬ CanSep 2 (B ∪ L) x) ∧
      ∃ f: Curve, f ≠ 0 ∧ f.totalDegree ≤ 2 ∧ ∀ x ∈ B ∪ L, valAt x f = 0 := by
  let Y := X \ (l ∪ users X S l)
  let B := (X \ C.biUnion id) \ l
  let L := Y ∩ b
  let T := C.erase b
  let V := Y \ T.biUnion id
  obtain ⟨dep,num,_⟩ := p.nodes h
  have tc: T.card = 4 := by unfold T;rw [card_erase_of_mem bc,other.five]
  have lines (m) (hm: m ∈ T): IsLine X m := other.lines _ (mem_of_mem_erase hm)
  have cut: ∀ x ∈ V, ¬ CanSep 2 V x :=
    strip_lines (show Y ⊆ X from sdiff_subset) lines (by rw [tc]; exact dep)
  have bc4: B.card = 4 := by
    unfold B
    rw [card_sdiff,other.out_count h,idle_two h other (car.lines _ p.lr)
      (disjoint_left.mp dif p.lr) p.ls idle]
  have lc2: L.card ≤ 2 := p.gap_cut h car other dif idle ar bc gap
  have inside: V ⊆ B ∪ L := by
    intro x hx
    obtain ⟨xy,out⟩ := mem_sdiff.mp hx
    by_cases xc: x ∈ C.biUnion id
    · obtain ⟨m,hm,xm⟩ := mem_biUnion.mp xc
      have mb: m = b := by
        by_contra ne
        exact out (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ne,hm⟩,xm⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨xy,mb ▸ (show x ∈ m from xm)⟩)
    obtain ⟨xx,off⟩ := mem_sdiff.mp xy
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xx,xc⟩,fun e => off (mem_union_left _ e)⟩)
  have low: 6 ≤ V.card := by
    have cover: Y ∩ T.biUnion id ⊆ T.biUnion (fun t => Y ∩ t) := by
      intro x hx
      obtain ⟨xy,xt⟩ := mem_inter.mp hx
      obtain ⟨t,ht,xm⟩ := mem_biUnion.mp xt
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xy,xm⟩⟩
    have count := (card_le_card cover).trans (card_biUnion_le_card_mul T _ 3 fun t ht =>
      p.three h car (lines t ht) (disjoint_left.mp dif.symm (mem_of_mem_erase ht)))
    change Y.card = 18 at num
    rw [tc] at count
    unfold V
    rw [card_sdiff,inter_comm]
    omega
  have lt := card_le_card inside
  have hi := card_union_le B L
  have eq := eq_of_subset_of_card_le inside (by omega)
  rw [eq] at cut
  have lc: L.card = 2 := by omega
  have ub: (B ∪ L).card = 6 := by omega
  have cur := dependent_curve cut (by rw [ub])
  exact ⟨bc4,lc,ub,cut,cur⟩

theorem dep_triple (sub: Y ⊆ X) (num: Y.card = 3) (dep: ∀ x ∈ Y, ¬ CanSep 1 Y x) :
    ∃ m, IsLine X m ∧ Y ⊆ m := by
  have non := card_pos.mp (show 0 < Y.card by omega)
  have few: ∀ E ⊆ Y, (∀ y ∈ E, CanSep 1 E y) → E.card ≤ 2*1 := by
    intro E sub sep
    by_contra! big
    have eq := eq_of_subset_of_card_le sub (by omega)
    subst E
    obtain ⟨x,hx⟩ := non
    exact dep x hx (sep x hx)
  obtain ⟨u,p,on,_⟩ := collinear_of_dependent non dep few
  exact ⟨lineSet X u,⟨u,p,rfl⟩,fun y hy => mem_filter.mpr ⟨sub hy,on y hy⟩⟩

theorem conic_split {m: F} (sub: Y ⊆ X) (six: Y.card = 6)
    (dep: ∀ x ∈ Y, ¬ CanSep 2 Y x) (line: IsLine X m) (three: (Y ∩ m).card = 3) :
    ∃ t, IsLine X t ∧ Y \ m ⊆ t :=
  dep_triple (sdiff_subset.trans sub) (by rw [card_sdiff,six,inter_comm,three])
    (dep_remove_line sub line dep)

theorem Pin.exterior_three (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (p: Pin X R S l a) (bc: b ∈ C) (gap: Disjoint a b) :
    let Y := (X \ (l ∪ users X S l)) \ C.biUnion id
    Y.card = 3 ∧ ∃ m, IsLine X m ∧ Y ⊆ m := by
  let Y := X \ (l ∪ users X S l)
  let B := X \ C.biUnion id
  let U := users B S l
  have one := p.gap_pin h car other dif apart many p.qr bc gap
  rw [if_pos rfl] at one
  have ln := car.lines _ p.lr
  have lo := other.sec ln (disjoint_left.mp dif p.lr) p.ls
  have hi := (Secants.triples h other).1 l ln
  have pair: (l ∩ B).card = 2 := by
    unfold B
    by_contra ne
    have := Secants.triple_users h other (other.out_count h) ln (by omega)
    omega
  have dis: Disjoint (l ∩ B) U := by
    refine disjoint_left.mpr ?_
    intro y hy hu
    obtain ⟨yl,yb⟩ := mem_inter.mp hy
    have used := (mem_filter.mp hu).2
    have ys: y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨l,used,yl⟩
    rw [(h.cov y (mem_sdiff.mp yb).1).2.2] at ys
    exact notMem_erase _ _ ys
  have sub: (l ∩ B) ∪ U ⊆ B := union_subset inter_subset_right (filter_subset ..)
  have eq: Y \ C.biUnion id = B \ ((l ∩ B) ∪ U) := by
    ext x
    simp only [Y,B,U,users,mem_sdiff,mem_union,mem_filter,mem_inter]
    tauto
  have size: (Y \ C.biUnion id).card = 3 := by
    rw [eq,card_sdiff_of_subset sub,card_union_of_disjoint dis,pair]
    change (X \ C.biUnion id).card - (2 + (users (X \ C.biUnion id) S l).card) = 3
    rw [other.out_count h,one]
  have cut: ∀ x ∈ Y \ C.biUnion id, ¬ CanSep 1 (Y \ C.biUnion id) x :=
    strip_lines (show Y ⊆ X from sdiff_subset) other.lines (by rw [other.five]; exact (p.nodes h).1)
  exact ⟨size,dep_triple (sdiff_subset.trans (show Y ⊆ X from sdiff_subset)) size cut⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Y Z l m q r t u a b: F} {C R: D} {S: Point → D}

theorem gap_private (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) (qr: q ∈ R) :
    let J := q ∩ C.biUnion id
    J.card = (if q = a then 4 else 5) ∧ J ⊆ q \ (R.erase q).biUnion id := by
  let B := (R.erase q).biUnion id
  let P := q \ B
  let D := C.biUnion id
  have inc: Z ⊆ (B ∩ D) ∪ (P ∩ D) := by
    intro x hx
    have xd := other.core h hx
    by_cases xb: x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨xb,xd⟩)
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp (car.core h hx)
    have tq: t = q := by
      by_contra bad
      exact xb (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨bad,ht⟩,xt⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨tq ▸ (show x ∈ t from xt),xb⟩,xd⟩)
  have sum := (many.trans (card_le_card inc)).trans (card_union_le ..)
  have proj: B ∩ D ⊆ (R.erase q).biUnion (fun m => m ∩ D) := by
    intro x hx
    obtain ⟨xb,xd⟩ := mem_inter.mp hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xb
    exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xt,xd⟩⟩
  have count := (card_le_card proj).trans card_biUnion_le
  have gap4: (a ∩ D).card ≤ 4 :=
    cross_gap other (car.lines _ ar) (disjoint_left.mp dif ar) bc gap
  have charge (m) (hm: m ∈ R.erase q) :
      (m ∩ D).card + (if m = a then 1 else 0) ≤ 5 := by
    by_cases e: m = a
    · subst m
      rw [if_pos rfl]
      omega
    rw [if_neg e,add_zero]
    exact other.cross_le (car.lines _ (mem_of_mem_erase hm))
      (disjoint_left.mp dif (mem_of_mem_erase hm))
  have agg := sum_le_sum charge
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem qr,car.five,
    sum_ite_eq' _ a] at agg
  have hi: (q ∩ D).card ≤ (if q = a then 4 else 5) := by
    split
    · next e => exact e.symm ▸ gap4
    exact other.cross_le (car.lines _ qr) (disjoint_left.mp dif qr)
  have ub: P ∩ D ⊆ q ∩ D := inter_subset_inter sdiff_subset Subset.rfl
  have lo: (if q = a then 4 else 5) ≤ (P ∩ D).card := by
    by_cases e: q = a
    · rw [if_pos e]; split_ifs at agg <;> omega
    rw [if_neg e]
    rw [if_pos (mem_erase.mpr ⟨Ne.symm e,ar⟩)] at agg
    omega
  have eq := eq_of_subset_of_card_le ub (hi.trans lo)
  exact ⟨le_antisymm hi (lo.trans (card_le_card ub)),(show q ∩ D ⊆ P ∩ D by rw [eq]).trans inter_subset_left⟩

theorem gap_apart (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) (qr: q ∈ R) (ur: u ∈ R)
    (ne: q ≠ u) {x: Point} (xq: x ∈ q) (xu: x ∈ u): x ∈ X \ C.biUnion id := by
  refine mem_sdiff.mpr ⟨(car.lines _ qr).sub xq,?_⟩
  intro xc
  have v := (gap_private h car other dif many ar bc gap qr).2 (mem_inter.mpr ⟨xq,xc⟩)
  exact (mem_sdiff.mp v).2 (mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨ne.symm,ur⟩,xu⟩)

theorem gap_external (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) (qr: q ∈ R) :
    (q ∩ (X \ C.biUnion id)).card = q.card - (if q = a then 4 else 5) := by
  have eq: q ∩ (X \ C.biUnion id) = q \ C.biUnion id := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,(car.lines _ qr).sub v.1,v.2⟩⟩
  rw [eq,card_sdiff,inter_comm,(gap_private h car other dif many ar bc gap qr).1]

theorem no_third_gap (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id)) (many: 24 ≤ Z.card)
    (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (p: Pin X R S l q) (s: Pin X R S m r) (w: Pin X R S t a)
    (lm: l ≠ m) (lt: l ≠ t) (mt: m ≠ t)
    (il: (users (X \ C.biUnion id) S l).card = 0)
    (im: (users (X \ C.biUnion id) S m).card = 0): False := by
  let B := X \ C.biUnion id
  let Y := (X \ (t ∪ users X S t)) \ C.biUnion id
  have sep {i j: F} (ir: i ∈ R) (jr: j ∈ R) (ij: i ≠ j) {z: Point} (zi: z ∈ i) (zj: z ∈ j): z ∈ B :=
    gap_apart h car other dif many ar bc gap ir jr ij zi zj
  have d: Disjoint l m := by
    refine disjoint_left.mpr ?_
    intro x xl xm
    have inC := (idle_intersection h car other dif p s lm il im xl xm).1
    exact (mem_sdiff.mp (sep p.lr s.lr lm xl xm)).2 inC
  have qm: q = m := by
    by_contra ne
    exact p.meet s.lr lm.symm (Ne.symm ne) s.ls d
  have rl: r = l := by
    by_contra ne
    exact s.meet p.lr lm (Ne.symm ne) p.ls d.symm
  subst q
  subst r
  have dis (u) (ur: u ∈ R) (ul: u ≠ l) (um: u ≠ m) (ut: u ≠ t): Disjoint u t :=
    disjoint_left.mpr fun _ xu xt => disjoint_left.mp d
      (p.only ur w.lr ul um mt.symm ut.symm xu xt)
      (s.only ur w.lr um ul lt.symm ut.symm xu xt)
  have aa: a ≠ l := by
    rintro e
    have z := gap_external h car other dif many ar bc gap p.lr
    rw [if_pos e.symm,p.ls,idle_two h other (car.lines _ p.lr) (disjoint_left.mp dif p.lr) p.ls il] at z
    contradiction
  have ab: a ≠ m := by
    rintro e
    have z := gap_external h car other dif many ar bc gap s.lr
    rw [if_pos e.symm,s.ls,idle_two h other (car.lines _ s.lr) (disjoint_left.mp dif s.lr) s.ls im] at z
    contradiction
  obtain ⟨n,k,kn,ks⟩ := w.exterior_three h car other dif apart many bc gap
  change Y.card = 3 at n
  change Y ⊆ k at ks
  have yn: Y ⊆ k ∩ B := fun _ hy =>
    mem_inter.mpr ⟨ks hy,mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hy).1).1,(mem_sdiff.mp hy).2⟩⟩
  have nc: (k ∩ B).card = 3 := le_antisymm ((Secants.triples h other).1 k kn)
    (n.ge.trans (card_le_card yn))
  have ey := eq_of_subset_of_card_le yn (nc.le.trans n.ge)
  have lc := idle_two h other (car.lines _ p.lr) (disjoint_left.mp dif p.lr) p.ls il
  obtain ⟨x,xb,xl,xk⟩ := idle_meets h other (car.lines _ p.lr) (disjoint_left.mp dif p.lr) lc il kn nc
  have xy: x ∈ Y := by rw [ey]; exact mem_inter.mpr ⟨xk,xb⟩
  have cov: x ∈ (R.erase l).biUnion id := by
    by_contra no
    have priv := mem_sdiff.mpr ⟨xl,no⟩
    rw [← s.privateEq] at priv
    have use: x ∈ users B S m := mem_filter.mpr ⟨xb,(mem_filter.mp priv).2⟩
    exact notMem_empty _ (card_eq_zero.mp im ▸ use)
  obtain ⟨u,hu,xu⟩ := mem_biUnion.mp cov
  obtain ⟨ul,ur⟩ := mem_erase.mp hu
  have um: u ≠ m := by rintro rfl; exact disjoint_left.mp d xl xu
  have ut: u ≠ t := by
    intro e
    exact (mem_sdiff.mp (mem_sdiff.mp xy).1).2 (mem_union_left _ (e ▸ (show x ∈ u from xu)))
  have us: u.card = 7 := by
    have sz := p.drop ur ul um
    have high := h.cap _ (car.lines _ ur)
    rw [card_sdiff] at sz
    have pos: 0 < (l ∩ u).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨xl,xu⟩⟩
    omega
  obtain ⟨y,ym,yu⟩ := not_disjoint_iff.mp (s.meet ur um ul us)
  have yb := sep s.lr ur um.symm ym yu
  have yt: y ∉ t := disjoint_left.mp (dis u ur ul um ut) yu
  have uns: y ∉ users X S t := by
    intro use
    have actual: y ∈ users (R.biUnion id) S t :=
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨m,s.lr,ym⟩,(mem_filter.mp use).2⟩
    rw [w.privateEq] at actual
    exact (mem_sdiff.mp actual).2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ab.symm,s.lr⟩,ym⟩)
  have yk := ks (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp yb).1,fun e =>
    (mem_union.mp e).elim yt uns⟩,(mem_sdiff.mp yb).2⟩)
  have uk: u = k := by
    by_contra ne
    have eq := card_le_one.mp ((car.lines _ ur).overlap kn ne) x (mem_inter.mpr ⟨xu,xk⟩)
      y (mem_inter.mpr ⟨yu,yk⟩)
    exact disjoint_left.mp d xl (eq.symm ▸ ym)
  have ua: u = a := by
    have v := gap_external h car other dif many ar bc gap ur
    rw [← uk] at nc
    change (u ∩ B).card = _ at v
    rw [nc,us] at v
    by_contra ne
    rw [if_neg ne] at v
    contradiction
  have paid := w.gap_pin h car other dif apart many ar bc gap
  rw [if_pos rfl] at paid
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (users (X \ C.biUnion id) S t).card by omega)
  obtain ⟨zb,zu⟩ := mem_filter.mp hz
  have zr: z ∈ R.biUnion id := by
    by_contra out
    exact disjoint_left.mp apart (mem_sdiff.mpr ⟨(mem_sdiff.mp zb).1,out⟩) zb
  have priv: z ∈ users (R.biUnion id) S t := mem_filter.mpr ⟨zr,zu⟩
  rw [w.privateEq] at priv
  have zk: z ∈ k := by rw [← uk,ua];exact (mem_sdiff.mp priv).1
  have zy: z ∈ Y := by rw [ey]; exact mem_inter.mpr ⟨zk,zb⟩
  exact (mem_sdiff.mp (mem_sdiff.mp zy).1).2 (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp zb).1,zu⟩))

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z a b: F} {C R: D} {S: Point → D}

theorem peaks_at_most_two (h: Data X Z S) (car: Carrier X R) (other: Carrier X C) (dif: Disjoint R C)
    (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id)) (many: 24 ≤ Z.card)
    (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b) :
    (R.filter (Peak X S)).card ≤ 2 := by
  let T := R.filter (Peak X S)
  have sub: T ⊆ R := filter_subset ..
  have pin (u) (hu: u ∈ T): ∃ v, Pin X R S u v :=
    pin_exists h car (sub hu) (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
  by_cases all: ∀ u ∈ T, (users (X \ C.biUnion id) S u).card = 0
  · exact idle_peak_le_two h car other dif many sub (fun u hu =>
      ⟨(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2,all u hu⟩)
  obtain ⟨t,nt⟩ := not_forall.mp all
  obtain ⟨ht,paid⟩ := not_forall.mp nt
  obtain ⟨v,w⟩ := pin t ht
  have va: v = a := by
    by_contra ne
    rw [w.gap_pin h car other dif apart many ar bc gap,if_neg ne] at paid
    omega
  subst v
  have zero (u) (hu: u ∈ T.erase t): (users (X \ C.biUnion id) S u).card = 0 := by
    obtain ⟨ut,hu⟩ := mem_erase.mp hu
    obtain ⟨s,p⟩ := pin u hu
    by_contra bad
    exact ut (p.single_paid h car other dif apart many ar bc gap w (by omega) (by omega))
  by_contra! bad
  change 2 < T.card at bad
  have large: 2 ≤ (T.erase t).card := by rw [card_erase_of_mem ht];omega
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (T.erase t).card by omega)
  obtain ⟨m,hm,ne⟩ := exists_mem_ne large l
  obtain ⟨q,p⟩ := pin l (mem_of_mem_erase hl)
  obtain ⟨r,s⟩ := pin m (mem_of_mem_erase hm)
  exact no_third_gap h car other dif apart many ar bc gap p s w ne.symm
    (mem_erase.mp hl).1 (mem_erase.mp hm).1 (zero l hl) (zero m hm)

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l m q r a b: F} {C R: D} {S: Point → D}

theorem Carrier.idle_bill (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (p: Pin X R S l q) (w: Pin X R S m r) (lm: l ≠ m)
    (il: (users (X \ C.biUnion id) S l).card = 0)
    (im: (users (X \ C.biUnion id) S m).card = 0) :
    176241 ≤ ∑ t ∈ R, toll X Z S t := by
  have cap := peaks_at_most_two h car other dif apart many ar bc gap
  have emp (t) (tr: t ∈ R) (tc: t.card = 6): (users Z S t).card = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x xz ts
    have xr := car.core h xz
    have xl := six_seven_hit h car xr tr tc ts p.lr p.ls
      (six_idle_apart h car other dif p w lm il im tr tc).symm
    have xm := six_seven_hit h car xr tr tc ts w.lr w.ls
      (six_idle_apart h car other dif w p lm.symm im il tr tc).symm
    exact (mem_sdiff.mp (gap_apart h car other dif many ar bc gap p.lr w.lr lm xl xm)).2
      (other.core h xz)
  have bound (t) (tr: t ∈ R) :
      38499 ≤ toll X Z S t + 8127 * (if Peak X S t then 1 else 0) := by
    have k := car.toll_base h tr
    rw [← car.toll_exact h tr] at k
    have b := Nat.le_of_add_le_add_right k
    have sz := two_peak_size h car p w lm tr
    rcases sz with s|s
    · have := emp _ tr s
      split_ifs at b ⊢ <;> omega
    split_ifs at b ⊢ <;> omega
  have total := sum_le_sum bound
  rw [sum_const,smul_eq_mul,car.five,sum_add_distrib,← mul_sum,← card_filter] at total
  have arith (p q: ℕ) (a: 5 * 38499 ≤ p + 8127 * q) (b: q ≤ 2): 176241 ≤ p := by omega
  exact arith _ _ total cap

def Critical (X: F) (S: Point → D) (R C: D) :=
  ∃ l ∈ R, l.card = 5 ∨ (Peak X S l ∧
    ((users (X \ C.biUnion id) S l).card = 1 ∨ ∀ m ∈ R, Peak X S m → l = m))

theorem Carrier.not_critical (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (none: ∀ x ∈ Z, a ∉ S x) (bad: ¬ Critical X S R C) :
    176040 ≤ ∑ t ∈ R, toll X Z S t := by
  by_cases pe: ∃ l ∈ R, Peak X S l
  · have idle (l q) (p: Pin X R S l q): (users (X \ C.biUnion id) S l).card = 0 := by
      have no: (users (X \ C.biUnion id) S l).card ≠ 1 :=
        fun e => bad ⟨l,p.lr,.inr ⟨⟨p.ls,p.us⟩,.inl e⟩⟩
      have := p.gap_pin h car other dif apart many ar bc gap
      split_ifs at this <;> omega
    obtain ⟨l,lr,lp⟩ := pe
    have no: ¬ ∀ m ∈ R, Peak X S m → l = m :=
      fun e => bad ⟨l,lr,.inr ⟨lp,.inr e⟩⟩
    push Not at no
    obtain ⟨m,mr,mp,ne⟩ := no
    obtain ⟨q,p⟩ := pin_exists h car lr lp.1 lp.2
    obtain ⟨r,w⟩ := pin_exists h car mr mp.1 mp.2
    exact le_trans (by decide: 176040 ≤ 176241)
      (car.idle_bill h other dif apart many ar bc gap p w ne (idle _ _ p) (idle _ _ w))
  exact car.no_peak_bill h a ar none (fun l lr =>
    ⟨fun e => bad ⟨l,lr,.inl e⟩,fun pk => pe ⟨l,lr,pk⟩⟩)

theorem critical_side (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: Z.card = 24) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (none: ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) :
    Critical X S R C ∨ Critical X S C R := by
  by_contra! bad
  have f := car.not_critical h other dif apart many.ge ar bc gap (fun x hx => (none x hx).1) bad.1
  have g := other.not_critical h car dif.symm apart.symm many.ge bc ar gap.symm
    (fun x hx => (none x hx).2) bad.2
  have := (Nat.add_le_add f g).trans (two_tolls h many car other dif apart)
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l m q r a b: F} {C R: D} {S: Point → D}

def RigidSixes (Z: F) (S: Point → D) (R: D) (a l: F): Prop :=
  ∀ t ∈ R, t ≠ a → t ≠ l → t.card = 6 ∧ 0 < (users Z S t).card

theorem Carrier.single_bill (h: Data X Z S) (car: Carrier X R)
    (ar: a ∈ R) (lr: l ∈ R)
    (none: ∀ x ∈ Z, a ∉ S x) (nf: ∀ t ∈ R, t.card ≠ 5)
    (alone: ∀ m ∈ R, Peak X S m → l = m)
    (ne: a ≠ l) (loose: ¬ RigidSixes Z S R a l) :
    176691 ≤ ∑ t ∈ R, toll X Z S t := by
  unfold RigidSixes at loose
  push Not at loose
  obtain ⟨m,mr,ma,ml,bad⟩ := loose
  have b (t) (tr: t ∈ R) :
      34110 + (if t = a then 5490 else 0) + (if t = m then 4389 else 0) ≤
      toll X Z S t + (if t = l then 3738 else 0) := by
    have ex := car.toll_base h tr
    rw [← car.toll_exact h tr] at ex
    have z := Nat.le_of_add_le_add_right ex
    rw [if_neg (nf _ tr)] at z
    by_cases e: t = l
    · subst t
      rw [if_neg ne.symm,if_neg ml.symm,if_pos rfl]
      split_ifs at z <;> omega
    rw [if_neg e]
    rw [if_neg (show ¬ Peak X S t from fun p => e (alone t tr p).symm)] at z
    by_cases f: t = a
    · subst t
      rw [if_pos rfl,if_neg ma.symm]
      have small: (users Z S a).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr none)
      split_ifs at z <;> omega
    rw [if_neg f]
    by_cases g: t = m
    · subst t
      rw [if_pos rfl]
      by_cases six: m.card = 6
      · have empty := bad six
        split_ifs at z <;> omega
      split_ifs at z <;> omega
    rw [if_neg g]
    split_ifs at z <;> omega
  have payment := sum_le_sum b
  simp only [sum_add_distrib,sum_const,smul_eq_mul,car.five,sum_ite_eq',if_pos ar,if_pos mr,if_pos lr] at payment
  omega

def Selected (X Z: F) (S: Point → D) (R C: D) (a: F) :=
  ∃ l ∈ R, l.card = 5 ∨ (Peak X S l ∧
    ((users (X \ C.biUnion id) S l).card = 1 ∨ RigidSixes Z S R a l))

theorem Carrier.not_selected (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (none: ∀ x ∈ Z, a ∉ S x) (bad: ¬ Selected X Z S R C a) :
    176040 ≤ ∑ t ∈ R, toll X Z S t := by
  by_cases pe: ∃ l ∈ R, Peak X S l
  · have idle (l q) (p: Pin X R S l q): (users (X \ C.biUnion id) S l).card = 0 := by
      have no: (users (X \ C.biUnion id) S l).card ≠ 1 :=
        fun e => bad ⟨l,p.lr,.inr ⟨⟨p.ls,p.us⟩,.inl e⟩⟩
      have := p.gap_pin h car other dif apart many ar bc gap
      split_ifs at this <;> omega
    obtain ⟨l,lr,lp⟩ := pe
    by_cases no: ∀ m ∈ R, Peak X S m → l = m
    · have nf: ∀ t ∈ R, t.card ≠ 5 := fun t tr sz => bad ⟨t,tr,.inl sz⟩
      have ne: a ≠ l := by
        intro e
        subst l
        obtain ⟨q,p⟩ := pin_exists h car lr lp.1 lp.2
        have count := idle_two h other (car.lines _ ar) (disjoint_left.mp dif ar) lp.1 (idle _ _ p)
        rw [gap_external h car other dif many ar bc gap ar,if_pos rfl,lp.1] at count
        contradiction
      have loose: ¬ RigidSixes Z S R a l := fun e => bad ⟨l,lr,.inr ⟨lp,.inr e⟩⟩
      exact le_trans (by decide: 176040 ≤ 176691) (car.single_bill h ar lr none nf no ne loose)
    push Not at no
    obtain ⟨m,mr,mp,ne⟩ := no
    obtain ⟨q,p⟩ := pin_exists h car lr lp.1 lp.2
    obtain ⟨r,w⟩ := pin_exists h car mr mp.1 mp.2
    exact le_trans (by decide: 176040 ≤ 176241)
      (car.idle_bill h other dif apart many ar bc gap p w ne (idle _ _ p) (idle _ _ w))
  exact car.no_peak_bill h a ar none (fun l lr =>
    ⟨fun e => bad ⟨l,lr,.inl e⟩,fun pk => pe ⟨l,lr,pk⟩⟩)

theorem selected_side (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: Z.card = 24) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (none: ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) :
    Selected X Z S R C a ∨ Selected X Z S C R b := by
  by_contra! bad
  have f := car.not_selected h other dif apart many.ge ar bc gap (fun x hx => (none x hx).1) bad.1
  have g := other.not_selected h car dif.symm apart.symm many.ge bc ar gap.symm
    (fun x hx => (none x hx).2) bad.2
  have := (Nat.add_le_add f g).trans (two_tolls h many car other dif apart)
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z l q a b: F} {C R: D} {S: Point → D}

theorem gap_not_seven (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (p: Pin X R S l q) (idle: (users (X \ C.biUnion id) S l).card = 0)
    (rigid: RigidSixes Z S R a l): a.card ≠ 7 := by
  intro az
  have aq: a ≠ q := by
    intro e
    rw [p.gap_pin h car other dif apart many ar bc gap,if_pos e.symm] at idle
    contradiction
  have al: a ≠ l := by
    intro e
    subst l
    have z := gap_external h car other dif many ar bc gap ar
    rw [if_pos rfl,az,idle_two h other (car.lines _ ar) (disjoint_left.mp dif ar) az idle] at z
    contradiction
  let T := ((R.erase l).erase q).erase a
  have sz: T.card = 2 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨aq,mem_erase.mpr ⟨al,ar⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨p.ql,p.qr⟩),card_erase_of_mem p.lr,car.five]
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨ta,ht⟩ := mem_erase.mp ht
  obtain ⟨tq,ht⟩ := mem_erase.mp ht
  obtain ⟨tl,tr⟩ := mem_erase.mp ht
  obtain ⟨ts,active⟩ := rigid t tr ta tl
  have dl := p.apart tr tq ts
  have da: Disjoint t a := disjoint_left.mpr fun _ xt xa =>
    disjoint_left.mp dl (p.only tr ar tl tq aq ta.symm xt xa) xt
  obtain ⟨x,hx⟩ := card_pos.mp active
  obtain ⟨xz,xt⟩ := mem_filter.mp hx
  have xr := car.core h xz
  have xl := six_seven_hit h car xr tr ts xt p.lr p.ls dl.symm
  have xa := six_seven_hit h car xr tr ts xt ar az da
  exact (mem_sdiff.mp (gap_apart h car other dif many ar bc gap ar p.lr al xa xl)).2 (other.core h xz)

def FinalProfile (X Z: F) (S: Point → D) (R C: D) (a: F) :=
    (∃ t ∈ R, t.card = 5) ∨
    (∃ t, Pin X R S t a ∧ (users (X \ C.biUnion id) S t).card = 1) ∨
    (∃ t u, Pin X R S t u ∧ (users (X \ C.biUnion id) S t).card = 0 ∧
      (∀ m ∈ R, m ≠ t → m.card = 6) ∧ RigidSixes Z S R a t)

theorem focus (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (sel: Selected X Z S R C a): FinalProfile X Z S R C a := by
  unfold FinalProfile
  by_cases five: ∃ t ∈ R, t.card = 5
  · exact .inl five
  obtain ⟨t,tr,sz|⟨pk,act⟩⟩ := sel
  · exact (five ⟨t,tr,sz⟩).elim
  obtain ⟨u,p⟩ := pin_exists h car tr pk.1 pk.2
  have cnt := p.gap_pin h car other dif apart many ar bc gap
  right
  by_cases ua: u = a
  · subst u
    rw [if_pos rfl] at cnt
    exact .inl ⟨t,p,cnt⟩
  rw [if_neg ua] at cnt
  have rigid := act.resolve_left (by omega)
  refine .inr ⟨t,u,p,cnt,?_,rigid⟩
  intro m mr mt
  by_cases ma: m = a
  · subst m
    have upper := h.cap _ (car.lines _ ar)
    have lower := (car.priv h ar).trans (card_le_card sdiff_subset)
    have nf: a.card ≠ 5 := fun e => five ⟨a,ar,e⟩
    have ns := gap_not_seven h car other dif apart many ar bc gap p cnt rigid
    omega
  exact (rigid m mr ma mt).1

theorem three_profiles (h: Data X Z S) (car: Carrier X R) (other: Carrier X C)
    (dif: Disjoint R C) (apart: Disjoint (X \ R.biUnion id) (X \ C.biUnion id))
    (many: Z.card = 24) (ar: a ∈ R) (bc: b ∈ C) (gap: Disjoint a b)
    (none: ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) :
    FinalProfile X Z S R C a ∨ FinalProfile X Z S C R b :=
  (selected_side h car other dif apart many ar bc gap none).imp
    (focus h car other dif apart many.ge ar bc gap)
    (focus h other car dif.symm apart.symm many.ge bc ar gap.symm)

end OMA.S_g_gasca_maeztu_7.ClusterCharge
end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

noncomputable def privateRow (R: D) (q: F) := q \ (R.erase q).biUnion id

theorem private_part (_car: Carrier X R) (qr: q ∈ R) :
    R.biUnion id = (R.erase q).biUnion id ∪ privateRow R q := by
  have e: R.biUnion id = q ∪ (R.erase q).biUnion id := by
    change _ = id q ∪ _
    rw [← biUnion_insert,insert_erase qr]
  rw [e]
  ext p
  simp only [privateRow,mem_union,mem_sdiff]
  tauto

theorem private_sub (qr: q ∈ R): privateRow R q ⊆ R.biUnion id :=
  fun _ p => mem_biUnion.mpr ⟨_,qr,(mem_sdiff.mp p).1⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge

end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {w: Point} {T: D} {P Q: Curve}

theorem extend_line {e: Equation} (pr: proper e) (L: F) :
    ∃ y: Point, y ∉ L ∧ through e y := by
  rcases pr with a | b
  · obtain ⟨v,hv⟩ := (L.image Prod.snd).exists_notMem
    refine ⟨((-(e.2.1*v+e.2.2))/e.1,v),fun p => hv (mem_image.mpr ⟨_,p,rfl⟩),?_⟩
    unfold through
    dsimp
    field_simp
    ring
  obtain ⟨v,hv⟩ := (L.image Prod.fst).exists_notMem
  refine ⟨(v,(-(e.1*v+e.2.2))/e.2.1),fun p => hv (mem_image.mpr ⟨_,p,rfl⟩),?_⟩
  unfold through
  dsimp
  field_simp
  ring

theorem canon_residue (hu: Eqs X u) (nl: IsLine X q)
    (dp: P.totalDegree ≤ q.card) (dq: Q.totalDegree ≤ q.card)
    (vp: ∀ z ∈ q, valAt z P = 0) (vq: ∀ z ∈ q, valAt z Q = 0)
    (np: ¬form (u q) ∣ P) :
    ∃ c: ℝ, form (u q) ∣ Q - C c * P := by
  have pr := (hu q nl).1
  obtain ⟨y,yn,on⟩ := extend_line pr q
  have allon (z) (hz: z ∈ insert y q): through (u q) z := by
    rcases mem_insert.mp hz with rfl | zz
    · exact on
    exact (form_through ..).mp ((hu.mem nl (nl.sub zz)).mpr zz)
  have size: q.card < (insert y q).card := by rw [card_insert_of_notMem yn];omega
  have n: valAt y P ≠ 0 := by
    intro bad
    apply np
    refine line_dvd_zeros pr dp size allon ?_
    intro z hz
    rcases mem_insert.mp hz with rfl | zz
    · exact bad
    exact vp _ zz
  refine ⟨valAt y Q / valAt y P,line_dvd_zeros pr
    ((totalDegree_sub ..).trans (max_le dq ((totalDegree_mul ..).trans (by simpa using dp))))
      size allon ?_⟩
  intro z hz
  rw [map_sub,map_mul,show valAt z (C (valAt y Q / valAt y P)) = valAt y Q / valAt y P by simp [valAt]]
  rcases mem_insert.mp hz with rfl | zz
  · rw [div_mul_cancel₀ _ n,sub_self]
  rw [vq _ zz,vp _ zz,mul_zero,sub_self]

theorem spare_root (hu: Eqs X u) (nl: IsLine X q) (ml: IsLine X m) (tl: IsLine X l)
    (dp: P.totalDegree ≤ q.card) (dq: Q.totalDegree ≤ q.card)
    (vp: ∀ z ∈ q, valAt z P = 0) (vq: ∀ z ∈ q, valAt z Q = 0)
    (np: ¬form (u q) ∣ P) (nq: ¬form (u q) ∣ Q)
    {a b: ℝ} (nb: b ≠ 0)
    (rel: form (u q) ∣ C a * (form (u m) * P) + C b * (form (u l) * Q))
    (xt: x ∈ l) (xm: x ∈ m) (xn: x ∉ q): l = m := by
  obtain ⟨c,hc⟩ := canon_residue hu nl dp dq vp vq np
  have nc: c ≠ 0 := by
    intro z
    rw [z,map_zero,zero_mul,sub_zero] at hc
    exact nq hc
  have dv: form (u q) ∣ (C a * form (u m) + C b * C c * form (u l)) * P := by
    convert dvd_sub rel (dvd_mul_of_dvd_right hc (C b * form (u l))) using 1
    ring
  let G := C a * form (u m) + C b * C c * form (u l)
  have pr := (hu q nl).1
  obtain ⟨V,hV⟩ := ((form_prime pr).dvd_mul.mp dv).resolve_right np
  change G = _ at hV
  have gx: valAt x G = 0 := by
    unfold G
    rw [map_add,map_mul,map_mul, (hu.mem ml (ml.sub xm)).mpr xm, (hu.mem tl (tl.sub xt)).mpr xt,
      mul_zero,mul_zero,add_zero]
  have gx': valAt x V = 0 := by
    rw [hV,map_mul,mul_eq_zero] at gx
    exact gx.resolve_left (mt (hu.mem nl (ml.sub xm)).mp xn)
  have vg: V = 0 := by
    by_contra vn
    have d: G.totalDegree ≤ 1 := by
      unfold G
      refine (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans ?_)
        ((totalDegree_mul ..).trans ?_))
      · simp [form_deg (hu m ml).1]
      rw [← map_mul]
      rw [totalDegree_C,form_deg (hu l tl).1]
    rw [hV,totalDegree_mul_of_isDomain (form_ne_zero pr) vn,form_deg pr] at d
    have e := totalDegree_eq_zero_iff_eq_C (p:=V) |>.mp (by omega)
    rw [e] at gx' vn
    exact vn (by rw [show coeff 0 V = 0 by simpa [valAt] using gx',map_zero])
  rw [vg,mul_zero] at hV
  have dl: form (u m) ∣ C b * C c * form (u l) :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_refl (form (u m))) (C a))).mp
      (show form (u m) ∣ G by rw [hV];exact dvd_zero _)
  have prime := form_prime (hu m ml).1
  have unit: IsUnit (C b * C c: Curve) :=
    ((isUnit_iff_ne_zero.mpr nb).map C).mul ((isUnit_iff_ne_zero.mpr nc).map C)
  have f := (prime.dvd_mul.mp dl).resolve_left fun z => prime.not_isUnit (isUnit_of_dvd_unit z unit)
  have i: m ∈ ({l}: D) := hu.dvd (fun t ht => (mem_singleton.mp ht).symm ▸ tl)
    ml (by simpa [lp] using f)
  exact (mem_singleton.mp i).symm

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {w: Point}

theorem triple_cubic (h: Data X Z S) (car: Carrier X R) (qr: q ∈ R)
    (six: (privateRow R q).card = 6) (qx: x ∈ privateRow R q) (qy: y ∈ privateRow R q)
    (qw: w ∈ privateRow R q) (xy: x ≠ y) (wx: w ≠ x) (wy: w ≠ y) (hu: Eqs X u) :
    ∃ P: Curve, ∃ a b c: ℝ, c ≠ 0 ∧
      lp u (R.erase q) * P =
        C a * lp u (S x) + C b * lp u (S y) + C c * lp u (S w) := by
  let K := (((privateRow R q).erase x).erase y).erase w
  have num: K.card = 3 := by
    unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,qw⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨xy.symm,qy⟩),card_erase_of_mem qx,six]
  have bound := card_union_le (X \ R.biUnion id) K
  rw [car.out_count h,num] at bound
  obtain ⟨P,ne,deg,van⟩ := small_vanishing 3 ((X \ R.biUnion id) ∪ K) (by omega)
  have on (p) (hp: p ∈ privateRow R q) (a: p ≠ x) (b: p ≠ y) (c: p ≠ w): valAt p P = 0 :=
    van p (mem_union_right _ (mem_erase.mpr ⟨c,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hp⟩⟩⟩))
  have off (p) (hp: p ∈ X \ R.biUnion id): valAt p P = 0 := van p (mem_union_left _ hp)
  let G := lp u (R.erase q) * P
  have trs (t) (ht: t ∈ R.erase q) := car.lines t (mem_of_mem_erase ht)
  have gd: G.totalDegree ≤ 7 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [show (lp u (R.erase q)).totalDegree = _ from partner_product
      (fun t ht => (hu t (trs t ht)).1),card_erase_of_mem qr,car.five]
    omega
  have zv (p) (hp: p ∈ X) (a: p ≠ x) (b: p ≠ y) (c: p ≠ w): valAt p G = 0 := by
    rw [show G = _ * P from rfl,map_mul,mul_eq_zero,hu.zero trs hp]
    by_cases pr: p ∈ R.biUnion id
    · rw [private_part car qr] at pr
      exact (mem_union.mp pr).imp_right fun e => on p e a b c
    exact .inr (off p (mem_sdiff.mpr ⟨hp,pr⟩))
  have xx := car.sub (private_sub qr qx)
  have yy := car.sub (private_sub qr qy)
  have ww := car.sub (private_sub qr qw)
  have pw: valAt w P ≠ 0 := by
    intro z
    let L := ((privateRow R q).erase x).erase y
    have four: L.card = 4 := by
      unfold L
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,qy⟩),card_erase_of_mem qx,six]
    have sq: L ⊆ privateRow R q := (erase_subset _ _).trans (erase_subset _ _)
    have dvd: form (u q) ∣ P := by
      apply line_dvd_zeros (hu q (car.lines _ qr)).1 deg (R:=L) (by omega)
      · intro p hp
        exact (form_through ..).mp ((hu.mem (car.lines _ qr)
          (car.sub (private_sub qr (sq hp)))).mpr (mem_sdiff.mp (sq hp)).1)
      intro p hp
      by_cases e: p = w
      · exact e.symm ▸ z
      exact on _ (sq hp) (mem_erase.mp (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1 e
    obtain ⟨Q,hQ⟩ := dvd
    have nq: Q ≠ 0 := fun e => ne (by rw [hQ,e,mul_zero])
    have pr := (hu q (car.lines _ qr)).1
    rw [hQ,totalDegree_mul_of_isDomain (form_ne_zero pr) nq,form_deg pr] at deg
    apply nq
    apply vanishing_zero (car.residual h) Q (by omega)
    intro p hp
    have v := off _ hp
    rw [hQ,map_mul,mul_eq_zero,hu.mem (car.lines _ qr) (mem_sdiff.mp hp).1] at v
    exact v.resolve_left (fun qp => (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨_,qr,qp⟩))
  obtain ⟨dx,hx⟩ := cover_product h.cov hu xx
  obtain ⟨dy,hy⟩ := cover_product h.cov hu yy
  have vx := mt (hx x xx).mp (not_ne_iff.mpr rfl)
  have vy := mt (hy y yy).mp (not_ne_iff.mpr rfl)
  let a := valAt x G / valAt x (lp u (S x))
  let b := valAt y G / valAt y (lp u (S y))
  obtain ⟨dw,hw⟩ := cover_product h.cov hu ww
  have vw := mt (hw w ww).mp (not_ne_iff.mpr rfl)
  let c := valAt w G / valAt w (lp u (S w))
  have gw: valAt w G ≠ 0 := by
    unfold G;rw [ne_eq,map_mul,mul_eq_zero,hu.zero trs ww]
    exact not_or.mpr ⟨(mem_sdiff.mp qw).2,pw⟩
  refine ⟨P,a,b,c,div_ne_zero gw vw,?_⟩
  rw [← sub_eq_zero]
  apply vanishing_zero h.gc
  · refine (totalDegree_sub _ _).trans (max_le gd ((totalDegree_add _ _).trans
      (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)))
        ((totalDegree_mul _ _).trans ?_))))
    · simpa using dx
    · simpa using dy
    simpa using dw
  intro p hp
  change valAt p (G - _) = _
  rw [map_sub,sub_eq_zero,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    show valAt p (C a) = a by simp [valAt],show valAt p (C b) = b by simp [valAt],
    show valAt p (C c) = c by simp [valAt]]
  rw [← map_mul (valAt p)]
  change valAt p G = _
  by_cases ex: p = x
  · subst p
    rw [(hy x xx).mpr xy,(hw x xx).mpr wx.symm,mul_zero,mul_zero,add_zero,add_zero]
    exact (div_mul_cancel₀ _ vx).symm
  rw [(hx p hp).mpr ex,mul_zero,zero_add]
  by_cases ey: p = y
  · subst p
    rw [(hw y yy).mpr wy.symm,mul_zero,add_zero]
    exact (div_mul_cancel₀ _ vy).symm
  rw [(hy p hp).mpr ey,mul_zero,zero_add]
  by_cases ew: p = w
  · subst p; exact (div_mul_cancel₀ _ vw).symm
  rw [(hw p hp).mpr ew,mul_zero,zv p hp ex ey ew]

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {w: Point} {n: F}

theorem spare_six (h: Data X Z S) (ww: w ∈ X)
    (nl: IsLine X n) (ns: n.card = 6) (wn: w ∉ n) :
    ∃ t ∈ S w, n ⊆ ((S w).erase t).biUnion id := by
  have choose_line (z: Point) (zn: z ∈ n): ∃ t ∈ S w, z ∈ t := by
    have c: z ∈ (S w).biUnion id := by
      rw [(h.cov _ ww).2.2]
      exact mem_erase.mpr ⟨fun e => wn (e ▸ zn),nl.sub zn⟩
    exact mem_biUnion.mp c
  choose! f fs cover using choose_line
  have small := card_image_le (s:=n) (f:=f)
  have d: ¬ S w ⊆ n.image f := fun inc => by
    have bound := card_le_card inc
    rw [(h.cov _ ww).1] at bound
    omega
  obtain ⟨t,tw,tn⟩ := not_subset.mp d
  refine ⟨t,tw,?_⟩
  intro z zn
  exact mem_biUnion.mpr ⟨f z,mem_erase.mpr
    ⟨fun e => tn (mem_image.mpr ⟨z,zn,e⟩),fs z zn⟩,cover z zn⟩

theorem erase_norm (h: Data X Z S) (hu: Eqs X u) (ww: w ∈ X)
    (nl: IsLine X n) (ns: n.card = 6) (nw: n ∉ S w)
    (lw: l ∈ S w) (hit: n ⊆ ((S w).erase l).biUnion id) :
    let P := lp u ((S w).erase l)
    P.totalDegree ≤ n.card ∧ (∀ z ∈ n, valAt z P = 0) ∧ ¬ form (u n) ∣ P := by
  have lines: ∀ t ∈ (S w).erase l, IsLine X t := fun t ht =>
    (h.cov w ww).2.1 t (mem_of_mem_erase ht)
  refine ⟨?_,fun z zn => (hu.zero lines (nl.sub zn)).mpr (hit zn),?_⟩
  · have d := partner_product (D:=(S w).erase l) (u:=u) (fun t ht => (hu _ (lines _ ht)).1)
    exact d.le.trans (by rw [card_erase_of_mem lw,(h.cov _ ww).1,ns])
  exact fun d => nw (mem_of_mem_erase (hu.dvd lines nl d))

theorem triangle_avoid (h: Data X Z S) (car: Carrier X R) (qr: q ∈ R)
    (six: (privateRow R q).card = 6) (qx: x ∈ privateRow R q) (qy: y ∈ privateRow R q)
    (qw: w ∈ privateRow R q) (xy: x ≠ y) (wx: w ≠ x) (wy: w ≠ y)
    (mr: m ∈ R) (nr: n ∈ R) (nq: n ≠ q)
    (ns: n.card = 6) (mn: Disjoint m n) (mx: m ∈ S x) (ny: n ∈ S y)
    (nx: n ∉ S x) (nw: n ∉ S w) (mw: m ∉ S w) :
    ∃ t ∈ S w, Disjoint t m ∧ Disjoint t n := by
  have xx := car.sub (private_sub qr qx)
  have ww := car.sub (private_sub qr qw)
  have off (z: Point) (hz: z ∈ privateRow R q): z ∉ n :=
    fun zn => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨n,mem_erase.mpr ⟨nq,nr⟩,zn⟩)
  have hit: n ⊆ ((S x).erase m).biUnion id := by
    intro z zn
    have yes: z ∈ (S x).biUnion id := by
      rw [(h.cov _ xx).2.2]
      exact mem_erase.mpr ⟨fun e => off _ qx (e ▸ zn),(car.lines _ nr).sub zn⟩
    obtain ⟨t,tx,zt⟩ := mem_biUnion.mp yes
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => disjoint_left.mp mn (e ▸ (show z ∈ t from zt)) zn,tx⟩,zt⟩
  obtain ⟨t,tw,cov⟩ := spare_six h ww (car.lines _ nr) ns (off _ qw)
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨P,a,b,c,nc,eq⟩ := triple_cubic h car qr six qx qy qw xy wx wy hu
  have dy: form (u n) ∣ C b * lp u (S y) :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ ny) _
  have dv: form (u n) ∣ C a * lp u (S x) + C c * lp u (S w) := by
    have d: form (u n) ∣ lp u (R.erase q) * P :=
      dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_erase.mpr ⟨nq,nr⟩)) _
    rw [eq,add_right_comm] at d
    exact (dvd_add_left dy).mp d
  obtain ⟨dx,vx,px⟩ := erase_norm h hu xx (car.lines _ nr) ns nx mx hit
  obtain ⟨dw,vw,pw⟩ := erase_norm h hu ww (car.lines _ nr) ns nw tw cov
  have rel: form (u n) ∣ C a * (form (u m) * lp u ((S x).erase m)) +
      C c * (form (u t) * lp u ((S w).erase t)) := by
    unfold lp at *
    rw [mul_prod_erase _ (fun k => form (u k)) mx,mul_prod_erase _ (fun k => form (u k)) tw]
    exact dv
  have tl := (h.cov _ ww).2.1 _ tw
  have disp: Disjoint t m := by
    apply disjoint_left.mpr
    intro p pt pm
    have eq := spare_root hu (car.lines _ nr) (car.lines _ mr) tl dx dw vx vw px pw nc rel pt pm
      (disjoint_left.mp mn pm)
    exact False.elim (mw (eq ▸ tw))
  have none: Disjoint t n := by
    refine disjoint_left.mpr ?_
    intro z zt zn
    have pr := (hu n (car.lines _ nr)).1
    obtain ⟨r,hr⟩ := canon_residue hu (car.lines _ nr) dx dw vx vw px
    have inv: a ≠ 0 := by
      intro e
      rw [e,map_zero,zero_mul,zero_add] at dv
      have z := (form_prime pr).dvd_mul.mp dv
      have unit: IsUnit (C c: Curve) := (isUnit_iff_ne_zero.mpr nc).map C
      exact nw (hu.dvd (h.cov _ ww).2.1 (car.lines _ nr)
        (z.resolve_left fun dd => (form_prime pr).not_isUnit (isUnit_of_dvd_unit dd unit)))
    have div: form (u n) ∣ (C a * form (u m) + C c * C r * form (u t)) * lp u ((S x).erase m) := by
      convert dvd_sub rel (dvd_mul_of_dvd_right hr (C c * form (u t))) using 1
      ring
    obtain ⟨V,hV⟩ := ((form_prime pr).dvd_mul.mp div).resolve_right px
    have zX := tl.sub zt
    have zero := congrArg (valAt z) hV
    simp only [map_add,map_mul,(hu.mem tl zX).mpr zt,
      (hu.mem (car.lines _ nr) zX).mpr zn,mul_zero,zero_mul,add_zero,show valAt z (C a) = a by simp [valAt]] at zero
    exact disjoint_left.mp mn ((hu.mem (car.lines _ mr) zX).mp ((mul_eq_zero.mp zero).resolve_left inv)) zn
  exact ⟨t,tw,disp,none⟩

end OMA.S_g_gasca_maeztu_7.ClusterCharge

end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {n a b: F} {T: D} {P Q: Curve}

theorem no_six_four_sub (h: Data X Z S) (hu: Eqs X u) (tc: T.card = 4)
    (lines: ∀ t ∈ T, IsLine X t) {Y: F} (ys: Y ⊆ T.biUnion id) (yc: Y.card = 24)
    (deg: P.totalDegree ≤ 6) (van: ∀ p ∈ Y, valAt p P = 0)
    (mt: m ∈ T) (nt: n ∈ T) (ne: m ≠ n)
    (np: ¬form (u m) ∣ P) (nq: ¬form (u n) ∣ P): False := by
  let G := lp u T
  have dg: G.totalDegree = 4 :=
    (partner_product (D:=T) (u:=u) (fun t ht => (hu _ (lines _ ht)).1)).trans tc
  have ng: G ≠ 0 := fun z => by rw [z] at dg;simp at dg
  let L: DSpace 3 × DSpace 1 →ₗ[ℝ] Curve :=
    (mulBy G 3).comp (LinearMap.fst ..) - (mulBy P 1).comp (LinearMap.snd ..)
  have sub: T.biUnion id ⊆ X := biUnion_subset.mpr fun t ht => (lines t ht).sub
  have d (w: DSpace 3 × DSpace 1): (L w).totalDegree ≤ 7 := by
    change (G * w.1.val - P * w.2.val).totalDegree ≤ 7
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add dg.le (deg_mem w.1)))
      ((totalDegree_mul _ _).trans (Nat.add_le_add deg (deg_mem w.2))))
  have z (w: DSpace 3 × DSpace 1) (p: Point) (hp: p ∈ X) (bad: p ∉ X \ Y) :
      valAt p (L w) = 0 := by
    have on: p ∈ Y := Classical.byContradiction fun b => bad (mem_sdiff.mpr ⟨hp,b⟩)
    change valAt p (lp u T * w.1.val - P * w.2.val) = 0
    rw [map_sub,map_mul,map_mul,(hu.zero lines hp).mpr (ys on),van _ on,zero_mul,zero_mul,sub_zero]
  obtain ⟨w,nw,eq⟩ := (family_range h.gc L d z).1 (by
    rw [card_sdiff_of_subset (ys.trans sub),h.gc.1,yc,Module.finrank_prod,dim_space,dim_space];decide)
  change G * w.1.val - P * w.2.val = 0 at eq
  rw [sub_eq_zero] at eq
  have nz: w.2.val ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at eq
    exact nw (Prod.ext (Subtype.ext ((mul_eq_zero.mp eq).resolve_left ng)) (Subtype.ext zero))
  have dv (t) (ht: t ∈ T) (nn: ¬form (u t) ∣ P): form (u t) ∣ w.2.val := by
    refine ((form_prime (hu _ (lines _ ht)).1).dvd_mul.mp ?_).resolve_left nn
    rw [←eq]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ ht) _
  obtain ⟨V,hV⟩ := dv m mt np
  have ns := dv n nt nq
  rw [hV] at ns
  have dn: form (u n) ∣ V := ((form_prime (hu _ (lines _ nt)).1).dvd_mul.mp ns).resolve_left
    (fun e => ne (hu.same (lines _ nt) (lines _ mt) e).symm)
  have nv: V ≠ 0 := fun e => nz (by rw [hV,e,mul_zero])
  have dV := deg_mem w.2
  have pr := (hu _ (lines _ mt)).1
  rw [hV,totalDegree_mul_of_isDomain (form_ne_zero pr) nv,form_deg pr] at dV
  have e := totalDegree_eq_zero_iff_eq_C (p:=V) |>.mp (by omega)
  have c: coeff 0 V ≠ 0 := fun bad => nv (by rw [e,bad,map_zero])
  have unit: IsUnit V := by rw [e]; exact (isUnit_iff_ne_zero.mpr c).map C
  exact (form_prime (hu _ (lines _ nt)).1).not_isUnit (isUnit_of_dvd_unit dn unit)

theorem divide_through (hu: Eqs X u) (nl: IsLine X n)
    {d: ℕ} (deg: P.totalDegree ≤ d+1)
    (dv: form (u n) ∣ P): ∃ V: Curve, P = form (u n) * V ∧ V.totalDegree ≤ d := by
  obtain ⟨V,hV⟩ := dv
  refine ⟨V,hV,?_⟩
  by_cases nz: V = 0
  · simp [nz]
  have pr := (hu _ nl).1
  rw [hV,totalDegree_mul_of_isDomain (form_ne_zero pr) nz,form_deg pr] at deg
  omega

theorem third_line (hu: Eqs X u)
    (nl: IsLine X n) (al: IsLine X a) (bl: IsLine X b)
    (ns: n.card = 6) (asix: a.card = 6)
    (na: Disjoint n a) (nb: Disjoint n b) (ab: Disjoint a b)
    (dp: P.totalDegree ≤ 6) (dq: Q.totalDegree ≤ 6)
    (vp: ∀ z ∈ n ∪ a ∪ b, valAt z P = 0)
    (vq: ∀ z ∈ n ∪ a, valAt z Q = 0) (np: ¬form (u n) ∣ P)
    (half: 5 ≤ (b.filter fun z => valAt z Q = 0).card) :
    ∀ z ∈ b, valAt z Q = 0 := by
  obtain ⟨c,hc⟩ := canon_residue hu nl (P:=P) (Q:=Q) (ns.symm ▸ dp) (ns.symm ▸ dq)
    (fun _ zn => vp _ (mem_union_left _ (mem_union_left _ zn)))
    (fun _ zn => vq _ (mem_union_left _ zn)) np
  let F' := Q - C c * P
  have d: F'.totalDegree ≤ 6 := (totalDegree_sub ..).trans
    (max_le dq ((totalDegree_mul ..).trans (by simpa using dp)))
  obtain ⟨G,hG,dG⟩ := divide_through hu nl (d:=5) d hc
  have ga: form (u a) ∣ G := by
    apply line_dvd_zeros (hu _ al).1 dG (R:=a) (by omega)
      (fun p pa => (form_through ..).mp ((hu.mem al (al.sub pa)).mpr pa))
    intro z za
    have zero := congrArg (valAt z) hG
    unfold F' at zero
    rw [map_sub,map_mul,map_mul,vp _ (mem_union_left _ (mem_union_right _ za)),
      vq _ (mem_union_right _ za),mul_zero,sub_zero] at zero
    exact (mul_eq_zero.mp zero.symm).resolve_left (mt (hu.mem nl (al.sub za)).mp (disjoint_left.mp na.symm za))
  obtain ⟨H,hH,dH⟩ := divide_through hu al (d:=4) dG ga
  have gb: form (u b) ∣ H := by
    apply line_dvd_zeros (hu _ bl).1 dH half
      (fun p hp => (form_through ..).mp ((hu.mem bl (bl.sub (mem_filter.mp hp).1)).mpr (mem_filter.mp hp).1))
    intro z hz
    obtain ⟨zb,zq⟩ := mem_filter.mp hz
    have zero := congrArg (valAt z) hG
    unfold F' at zero
    rw [hH,map_sub,map_mul,map_mul,map_mul,vp _ (mem_union_right _ zb),zq,mul_zero,sub_zero] at zero
    have aux := (mul_eq_zero.mp zero.symm).resolve_left (mt (hu.mem nl (bl.sub zb)).mp (disjoint_left.mp nb.symm zb))
    exact (mul_eq_zero.mp aux).resolve_left (mt (hu.mem al (bl.sub zb)).mp (disjoint_left.mp ab.symm zb))
  obtain ⟨V,hV⟩ := gb
  intro z zb
  have zero := congrArg (valAt z) hG
  unfold F' at zero
  simp only [hH,hV,map_sub,map_mul,(hu.mem bl (bl.sub zb)).mpr zb,vp _ (mem_union_right _ zb),
    zero_mul,mul_zero,sub_zero] at zero
  exact zero

structure Bar (R: D) (p m: F): Prop where
  mem: m ∈ R
  diff: m ≠ p
  size: m.card = 6

structure Driven (R: D) (S: Point → D) (p m: F) (x: Point) : Prop extends Bar R p m where
  mark: x ∈ privateRow R p
  used: m ∈ S x

variable {p: F} {v w: Point}

theorem Driven.one (h: Data X Z S) (car: Carrier X R) (pr: p ∈ R)
    (d: Driven R S p m x) (bar: Bar R p n) (ne: n ≠ m): n ∉ S x := by
  intro nx
  have i: n ∈ S x ∩ R := mem_inter.mpr ⟨nx,bar.mem⟩
  rw [six_alone h car (private_sub pr d.mark) d.mem d.size d.used,mem_singleton] at i
  exact ne i

theorem Bar.notin (b: Bar R p m) (hw: w ∈ privateRow R p): w ∉ m :=
  fun wm => (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨b.diff,b.mem⟩,wm⟩)

theorem Bar.few (h: Data X Z S) (car: Carrier X R) (b: Bar R p m) :
    (users (R.biUnion id) S m).card ≤ 1 := by
  have hi := car.users_inside h b.mem
  have lim := h.lim m (car.lines _ b.mem)
  simp [b.size] at lim
  omega

theorem Bar.different (b: Bar R p m) (d: Disjoint m n): m ≠ n := by
  intro e
  subst n
  have t := b.size
  rw [show m = ∅ from disjoint_self.mp d,card_empty] at t
  contradiction

theorem Bar.unique_missing (h: Data X Z S) (car: Carrier X R) (b: Bar R p m)
    (ww: w ∈ X) (wm: w ∉ m) (tw: l ∈ S w) (sw: q ∈ S w) (mw: m ∉ S w)
    (dl: Disjoint l m) (dq: Disjoint q m): l = q := by
  by_contra ne
  let U := ((S w).erase l).erase q
  have inc: m ⊆ U.biUnion fun t => m ∩ t := by
    intro z zm
    have hit: z ∈ (S w).biUnion id := by
      rw [(h.cov w ww).2.2]
      exact mem_erase.mpr ⟨fun e => wm (e ▸ zm),(car.lines _ b.mem).sub zm⟩
    obtain ⟨t,ht,zt⟩ := mem_biUnion.mp hit
    have d (r) (hd: Disjoint r m): t ≠ r := fun e =>
      disjoint_left.mp hd (e ▸ (show z ∈ t from zt)) zm
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨d _ dq,mem_erase.mpr ⟨d _ dl,ht⟩⟩,mem_inter.mpr ⟨zm,zt⟩⟩
  have small := (card_le_card inc).trans (card_biUnion_le_card_mul U _ 1 (fun t ht =>
    let ts := mem_of_mem_erase (mem_of_mem_erase ht)
    (car.lines _ b.mem).overlap ((h.cov w ww).2.1 _ ts) (fun e => mw (e.symm ▸ ts))))
  unfold U at small
  rw [b.size,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,sw⟩),card_erase_of_mem tw,
    (h.cov w ww).1] at small
  omega

theorem Bar.erase_hit (h: Data X Z S) (car: Carrier X R) (b: Bar R p m)
    (ww: w ∈ X) (wm: w ∉ m) (dl: Disjoint l m) :
    m ⊆ ((S w).erase l).biUnion id := by
  intro z zm
  have hit: z ∈ (S w).biUnion id := by
    rw [(h.cov w ww).2.2]
    exact mem_erase.mpr ⟨fun e => wm (e ▸ zm),(car.lines _ b.mem).sub zm⟩
  obtain ⟨t,ht,zt⟩ := mem_biUnion.mp hit
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e =>
    disjoint_left.mp dl (e ▸ (show z ∈ t from zt)) zm,ht⟩,zt⟩

theorem Driven.avoids (h: Data X Z S) (car: Carrier X R) (pr: p ∈ R)
    (priv: (privateRow R p).card = 6) (dm: Driven R S p m x)
    (dn: Driven R S p n y) (mn: Disjoint m n)
    (zw: w ∈ privateRow R p) (mw: m ∉ S w) (nw: n ∉ S w) :
    ∃ t ∈ S w, Disjoint t m ∧ Disjoint t n := by
  have nx := dm.one h car pr dn.toBar (dm.toBar.different mn).symm
  exact triangle_avoid h car pr priv dm.mark dn.mark zw
    (by rintro rfl;exact nx dn.used) (by rintro rfl;exact mw dm.used)
    (by rintro rfl;exact nw dn.used) dm.mem dn.mem dn.diff dn.size mn dm.used dn.used nx nw mw

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {n a b p: F} {v w: Point}

theorem Bar.find_free (h: Data X Z S) (car: Carrier X R) (pr: p ∈ R)
    (priv: (privateRow R p).card = 6) (bm: Bar R p m) (bn: Bar R p n) (ba: Bar R p a) (bb: Bar R p b) :
    ∃ w ∈ privateRow R p, m ∉ S w ∧ n ∉ S w ∧ a ∉ S w ∧ b ∉ S w := by
  let U := R.biUnion id
  have bound := card_union_le (users U S m) (users U S n)
  have cap := card_union_le (users U S m ∪ users U S n) (users U S a)
  have lm: (users U S m).card ≤ 1 := bm.few h car
  have ln: (users U S n).card ≤ 1 := bn.few h car
  have la: (users U S a).card ≤ 1 := ba.few h car
  have lb: (users U S b).card ≤ 1 := bb.few h car
  have cap2 := card_union_le (users U S m ∪ users U S n ∪ users U S a) (users U S b)
  have d: ¬privateRow R p ⊆ users U S m ∪ users U S n ∪ users U S a ∪ users U S b :=
    fun inc => by have := card_le_card inc;omega
  obtain ⟨w,wp,out⟩ := not_subset.mp d
  have wu := private_sub pr wp
  refine ⟨w,wp,?_,?_,?_,?_⟩
  · exact fun mw => out (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨wu,mw⟩))))
  · exact fun nw => out (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨wu,nw⟩))))
  · exact fun aw => out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨wu,aw⟩)))
  exact fun bw => out (mem_union_right _ (mem_filter.mpr ⟨wu,bw⟩))

theorem Bar.half (h: Data X Z S) (car: Carrier X R) (hu: Eqs X u)
    (bb: Bar R p b) (ww: w ∈ X) (wb: w ∉ b) (tb: l ≠ b) :
    5 ≤ (b.filter fun z => valAt z (lp u ((S w).erase l)) = 0).card := by
  have lines: ∀ t ∈ (S w).erase l, IsLine X t := fun t ht => (h.cov _ ww).2.1 _ (mem_of_mem_erase ht)
  by_cases lw: l ∈ S w
  · have sub: b \ l ⊆ b.filter fun z => valAt z (lp u ((S w).erase l)) = 0 := by
      intro z hz
      obtain ⟨zb,zl⟩ := mem_sdiff.mp hz
      have zx := (car.lines _ bb.mem).sub zb
      have hit: z ∈ (S w).biUnion id := by
        rw [(h.cov _ ww).2.2]
        exact mem_erase.mpr ⟨fun e => wb (e ▸ zb),zx⟩
      obtain ⟨t,ht,zt⟩ := mem_biUnion.mp hit
      exact mem_filter.mpr ⟨zb,(hu.zero lines zx).mpr (mem_biUnion.mpr ⟨t,mem_erase.mpr
        ⟨fun e => zl (e ▸ (show z ∈ t from zt)),ht⟩,zt⟩)⟩
    have cap := ((h.cov _ ww).2.1 _ lw).overlap (car.lines _ bb.mem) tb
    exact le_trans (by rw [card_sdiff,bb.size];omega) (card_le_card sub)
  have sub: b ⊆ b.filter fun z => valAt z (lp u ((S w).erase l)) = 0 := by
    intro z zb
    have zx := (car.lines _ bb.mem).sub zb
    refine mem_filter.mpr ⟨zb,(hu.zero lines zx).mpr ?_⟩
    rw [erase_eq_of_notMem lw,(h.cov _ ww).2.2]
    exact mem_erase.mpr ⟨fun e => wb (e ▸ zb),zx⟩
  exact le_trans (by rw [bb.size];decide) (card_le_card sub)

theorem no_three_driven (h: Data X Z S) (car: Carrier X R) (pr: p ∈ R)
    (priv: (privateRow R p).card = 6)
    (dm: Driven R S p m x) (dn: Driven R S p n y) (da: Driven R S p a v) (bb: Bar R p b)
    (mn: Disjoint m n) (ma: Disjoint m a) (mb: Disjoint m b)
    (na: Disjoint n a) (nb: Disjoint n b) (ab: Disjoint a b): False := by
  obtain ⟨w,wp,mw,nw,aw,bw⟩ := Bar.find_free h car pr priv dm.toBar dn.toBar da.toBar bb
  obtain ⟨t,tw,tm,tn⟩ := dm.avoids h car pr priv dn mn wp mw nw
  obtain ⟨r,rw,rm,ra⟩ := dm.avoids h car pr priv da ma wp mw aw
  have ww := car.sub (private_sub pr wp)
  have xx := car.sub (private_sub pr dm.mark)
  have eq := dm.toBar.unique_missing h car ww (dm.toBar.notin wp) tw rw mw tm rm
  subst r
  obtain ⟨u,hu⟩ := eqs_exist X
  have W := h.cov _ ww
  have nx := dm.one h car pr dn.toBar (dm.toBar.different mn).symm
  have pn := dn.toBar.erase_hit h car xx (dn.toBar.notin dm.mark) mn
  have pa := da.toBar.erase_hit h car xx (da.toBar.notin dm.mark) ma
  have pb := bb.erase_hit h car xx (bb.notin dm.mark) mb
  have qm := dm.toBar.erase_hit h car ww (dm.toBar.notin wp) tm
  have qn := dn.toBar.erase_hit h car ww (dn.toBar.notin wp) tn
  have qa := da.toBar.erase_hit h car ww (da.toBar.notin wp) ra
  obtain ⟨dp,_,np⟩ := erase_norm h hu xx (car.lines _ dn.mem) dn.size nx dm.used pn
  obtain ⟨dq,vm,pm⟩ := erase_norm h hu ww (car.lines _ dm.mem) dm.size mw tw qm
  obtain ⟨_,vn,pn'⟩ := erase_norm h hu ww (car.lines _ dn.mem) dn.size nw tw qn
  rw [dn.size] at dp
  rw [dm.size] at dq
  let Q := lp u ((S w).erase t)
  have va: ∀ z ∈ a, valAt z Q = 0 := fun z za =>
    (hu.zero (fun j hj => W.2.1 j (mem_of_mem_erase hj)) ((car.lines _ da.mem).sub za)).mpr (qa za)
  have vb: ∀ z ∈ b, valAt z Q = 0 := by
    have tb: t ≠ b := fun e => bw (e ▸ tw)
    refine third_line hu (car.lines _ dn.mem) (car.lines _ da.mem) (car.lines _ bb.mem)
      dn.size da.size na nb ab dp dq ?_ ?_ np (bb.half h car hu ww (bb.notin wp) tb)
    · intro z hz
      have inc := union_subset (union_subset pn pa) pb
      have sub := union_subset (union_subset (car.lines _ dn.mem).sub (car.lines _ da.mem).sub) (car.lines _ bb.mem).sub
      exact (hu.zero (fun j hj => (h.cov _ xx).2.1 j (mem_of_mem_erase hj)) (sub hz)).mpr (inc hz)
    intro z hz
    exact (mem_union.mp hz).elim (vn z) (va z)
  let T: D := {m,n,a,b}
  have tc: T.card = 4 := by
    simp [T,dm.toBar.different mn,dm.toBar.different ma,dm.toBar.different mb,
      dn.toBar.different na,dn.toBar.different nb,da.toBar.different ab]
  have lines: ∀ l ∈ T, IsLine X l := by
    intro l hl
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact car.lines _ dm.mem
    · exact car.lines _ dn.mem
    · exact car.lines _ da.mem
    exact car.lines _ bb.mem
  have uni: T.biUnion id = m ∪ (n ∪ (a ∪ b)) := by simp [T]
  have yc: (T.biUnion id).card = 24 := by
    rw [uni,card_union_of_disjoint (disjoint_union_right.mpr ⟨mn,disjoint_union_right.mpr ⟨ma,mb⟩⟩),
      card_union_of_disjoint (disjoint_union_right.mpr ⟨na,nb⟩),card_union_of_disjoint ab,
      dm.size,dn.size,da.size,bb.size]
  refine no_six_four_sub h hu tc lines Subset.rfl yc dq ?_ (by simp [T]: m ∈ T) (by simp [T]: n ∈ T)
    (dm.toBar.different mn) pm pn'
  rw [uni]
  intro z hz
  exact (mem_union.mp hz).elim (vm z) fun h1 =>
    (mem_union.mp h1).elim (vn z) fun h2 => (mem_union.mp h2).elim (va z) (vb z)

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {p a b n t k B Y: F} {w: Point}

theorem conic_no_three (sub: B ⊆ X) (bl: IsLine X b)
    (yb: Y ⊆ b) (dis: Disjoint B b) (bc: B.card = 4) (yc: Y.card = 2)
    (dep: ∀ x ∈ B ∪ Y, ¬ CanSep 2 (B ∪ Y) x)
    (tl: IsLine X t): (B ∩ t).card ≤ 2 := by
  by_contra! big
  have ne: b ≠ t := by
    intro e;subst t
    rw [disjoint_iff_inter_eq_empty.mp dis,card_empty] at big
    omega
  have few := bl.overlap tl ne
  have cap: (Y ∩ t).card ≤ 1 := (card_le_card (inter_subset_inter_right yb)).trans few
  let V := (B ∪ Y) \ t
  have small: (B \ t).card ≤ 1 := by rw [card_sdiff,inter_comm];omega
  have yn: 1 ≤ (Y \ t).card := by rw [card_sdiff,inter_comm];omega
  have yv: Y \ t ⊆ V := sdiff_subset_sdiff (subset_union_right) Subset.rfl
  have pos: V.Nonempty := card_pos.mp (le_trans yn (card_le_card yv))
  have up: V.card ≤ 3 := by
    have sub': V ⊆ (B \ t) ∪ Y := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
      exact mem_union.mpr ((mem_union.mp h1).imp_left fun h => mem_sdiff.mpr ⟨h,h2⟩)
    have := (card_le_card sub').trans (card_union_le ..)
    omega
  have all: B ∪ Y ⊆ X := union_subset sub (yb.trans bl.sub)
  have cut: ∀ x ∈ V, ¬ CanSep 1 V x := dep_remove_line all tl dep
  have f: ∀ E ⊆ V, (∀ y ∈ E, CanSep 1 E y) → E.card ≤ 2*1 := by
    intro E s sep
    by_contra! bad
    have eq := eq_of_subset_of_card_le s (by omega)
    subst E
    obtain ⟨x,hx⟩ := pos
    exact cut x hx (sep x hx)
  obtain ⟨u,pr,on,lo⟩ := collinear_of_dependent pos cut f
  let L := lineSet X u
  have ll: IsLine X L := ⟨u,pr,rfl⟩
  have vl: V ⊆ L := fun y hy => mem_filter.mpr ⟨all (mem_sdiff.mp hy).1,on y hy⟩
  have i: V ⊆ (B \ t) ∪ (L ∩ b) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,h2⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨vl hz,yb h⟩)
  have lb: L = b := by
    by_contra bad
    have := ll.overlap bl bad
    have := (card_le_card i).trans (card_union_le ..)
    omega
  rw [lb] at vl
  have vy: V ⊆ Y := by
    intro z hz
    exact (mem_union.mp (mem_sdiff.mp hz).1).resolve_left fun h => disjoint_left.mp dis h (vl hz)
  have := card_le_card vy
  omega

theorem forced_gap (h: Data X Z S) (car: Carrier X R) (other: Carrier X C')
    (dif: Disjoint R C') (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C')
    (gap: Disjoint a b)
    (pin: Pin X R S p q) (idle: (users (X \ C'.biUnion id) S p).card = 0)
    (ma: m ≠ a) (mr: m ∈ R)
    (rest: (X \ C'.biUnion id) \ p ⊆ a ∪ (m ∪ n))
    (wp: w ∈ p) (wo: w ∈ X \ C'.biUnion id)
    (tw: t ∈ S w) (tm: Disjoint t m) (tn: Disjoint t n): t = a := by
  by_contra ta
  let B := (X \ C'.biUnion id) \ p
  let L := (X \ (p ∪ users X S p)) ∩ b
  have bb: Disjoint B b := disjoint_left.mpr fun z zb zc =>
    (mem_sdiff.mp (mem_sdiff.mp zb).1).2 (mem_biUnion.mpr ⟨b,bc,zc⟩)
  have wx := (mem_sdiff.mp wo).1
  have tl := (h.cov _ wx).2.1 _ tw
  have sub: B ⊆ X := sdiff_subset.trans sdiff_subset
  have tc: t ∉ C' := by
    intro tc
    have cap := cross_gap other (car.lines _ mr) (disjoint_left.mp dif mr) tc tm.symm
    have ex := (gap_private h car other dif many ar bc gap mr).1
    rw [if_neg ma] at ex
    omega
  have ts: (B ∩ t).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (tl.overlap (car.lines _ ar) ta)
    intro z hz
    obtain ⟨zb,zt⟩ := mem_inter.mp hz
    have za := (mem_union.mp (rest zb)).resolve_right fun h =>
      (mem_union.mp h).elim (disjoint_left.mp tm zt) (disjoint_left.mp tn zt)
    exact mem_inter.mpr ⟨zt,za⟩
  have cols := other.cover h _ wo
  have inc: insert t C' ⊆ S w := insert_subset_iff.mpr ⟨tw,cols⟩
  let J := S w \ insert t C'
  have js: J.card = 1 := by
    unfold J
    rw [card_sdiff_of_subset inc,(h.cov _ wx).1,card_insert_of_notMem tc,other.five]
  obtain ⟨k,hk⟩ := card_eq_one.mp js
  have kw: k ∈ S w := (mem_sdiff.mp (show k ∈ J by rw [hk];simp)).1
  obtain ⟨bc4,lc2,_,dep,_⟩ := pin.conic h car other dif idle ar bc gap
  have ks := conic_no_three sub (other.lines _ bc) (show L ⊆ b from inter_subset_right)
    bb bc4 lc2 dep ((h.cov _ wx).2.1 _ kw)
  have i: B ⊆ (B ∩ t) ∪ (B ∩ k) := by
      intro z zb
      have hit: z ∈ (S w).biUnion id := by
        rw [(h.cov _ wx).2.2]
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp zb).2 (e.symm ▸ wp),sub zb⟩
      obtain ⟨l,lw,zl⟩ := mem_biUnion.mp hit
      by_cases lt: l = t
      · subst l;exact mem_union_left _ (mem_inter.mpr ⟨zb,zl⟩)
      have lj: l ∈ J := mem_sdiff.mpr ⟨lw,fun e => (mem_insert.mp e).elim lt
        (fun lc => (mem_sdiff.mp (mem_sdiff.mp zb).1).2 (mem_biUnion.mpr ⟨l,lc,zl⟩))⟩
      rw [hk,mem_singleton] at lj
      subst l
      exact mem_union_right _ (mem_inter.mpr ⟨zb,zl⟩)
  have bound := (card_le_card i).trans (card_union_le ..)
  change B.card = 4 at bc4
  omega

end OMA.S_g_gasca_maeztu_7.ClusterCharge

end

section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {p a b n t k: F}

theorem Bar.disj (car: Carrier X R) (pr: p ∈ R)
    (allsix: ∀ l ∈ R, l ≠ p → l.card = 6)
    (priv: (privateRow R p).card ≤ 6)
    (dm: Bar R p m) (dn: Bar R p n) (ne: m ≠ n): Disjoint m n := by
  let U := R.erase p
  have um: m ∈ U := mem_erase.mpr ⟨dm.diff,dm.mem⟩
  have un: n ∈ U := mem_erase.mpr ⟨dn.diff,dn.mem⟩
  let V := (U.erase m).erase n
  have uc: U.card = 4 := by unfold U;rw [card_erase_of_mem pr,car.five]
  have vc: V.card = 2 := by
    unfold V
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,un⟩),card_erase_of_mem um,uc]
  have up := card_biUnion_le_card_mul V id 6 (fun t ht =>
    let i := mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase ht))
    (allsix t i.2 i.1).le)
  have lo := card_union_le (U.biUnion id) (privateRow R p)
  rw [show U.biUnion id ∪ privateRow R p = R.biUnion id from (private_part car pr).symm,
    car.thirty] at lo
  have eq: U.biUnion id = m ∪ n ∪ V.biUnion id := by
    unfold V
    rw [union_assoc]
    change _ = id m ∪ (id n ∪ _)
    rw [← biUnion_insert,insert_erase (mem_erase.mpr ⟨ne.symm,un⟩),←biUnion_insert,insert_erase um]
  rw [eq] at lo
  have e := card_union_le (m ∪ n) (V.biUnion id)
  have f := card_union_add_card_inter m n
  rw [dm.size,dn.size] at f
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem driven_active (h: Data X Z S) (car: Carrier X R) (other: Carrier X C')
    (dif: Disjoint R C') (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C') (gap: Disjoint a b)
    (pin: Pin X R S p q) (rigid: RigidSixes Z S R a p)
    (mr: m ∈ R) (ma: m ≠ a) (mp: m ≠ p) (mq: m ≠ q) :
    ∃ x, Driven R S p m x := by
  obtain ⟨ms,active⟩ := rigid m mr ma mp
  obtain ⟨x,hx⟩ := card_pos.mp active
  obtain ⟨xz,mx⟩ := mem_filter.mp hx
  have xp := six_seven_hit h car (car.core h xz) mr ms mx pin.lr pin.ls (pin.apart mr mq ms).symm
  exact ⟨x,⟨mr,mp,ms⟩,(gap_private h car other dif many ar bc gap pin.lr).2
    (mem_inter.mpr ⟨xp,other.core h xz⟩),mx⟩

theorem idle_avoid_repeat (h: Data X Z S) (car: Carrier X R) (other: Carrier X C')
    (dif: Disjoint R C') (apart: Disjoint (X \ R.biUnion id) (X \ C'.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C') (gap: Disjoint a b)
    (pin: Pin X R S p q) (idle: (users (X \ C'.biUnion id) S p).card = 0)
    (allsix: ∀ l ∈ R, l ≠ p → l.card = 6) (rigid: RigidSixes Z S R a p) :
    (privateRow R p).card = 7 := by
  have ap: a ≠ p := by
    intro e
    subst a
    have c := gap_external h car other dif many pin.lr bc gap pin.lr
    rw [if_pos rfl,pin.ls,idle_two h other (car.lines _ pin.lr)
      (disjoint_left.mp dif pin.lr) pin.ls idle] at c
    contradiction
  have aq: a ≠ q := by
    intro e
    have c := pin.gap_pin h car other dif apart many ar bc gap
    rw [if_pos e.symm,idle] at c
    contradiction
  let U := (R.erase q).erase p
  let V := U.erase a
  have au: a ∈ U := mem_erase.mpr ⟨ap,mem_erase.mpr ⟨aq,ar⟩⟩
  have vc: V.card = 2 := by
    unfold V U
    rw [card_erase_of_mem au,card_erase_of_mem (mem_erase.mpr ⟨pin.ql.symm,pin.lr⟩),
      card_erase_of_mem pin.qr,car.five]
  obtain ⟨m,n,mn,ve⟩ := card_eq_two.mp vc
  have vm: m ∈ V := by rw [ve];simp
  have vn: n ∈ V := by rw [ve];simp
  obtain ⟨ma,mu⟩ := mem_erase.mp vm
  obtain ⟨mp,mt⟩ := mem_erase.mp mu
  obtain ⟨mq,mr⟩ := mem_erase.mp mt
  obtain ⟨na,nu⟩ := mem_erase.mp vn
  obtain ⟨np,nt⟩ := mem_erase.mp nu
  obtain ⟨nq,nr⟩ := mem_erase.mp nt
  obtain ⟨x,dm⟩ := driven_active h car other dif many ar bc gap pin rigid mr ma mp mq
  obtain ⟨y,dn⟩ := driven_active h car other dif many ar bc gap pin rigid nr na np nq
  have da: Bar R p a := ⟨ar,ap,allsix _ ar ap⟩
  have dq: Bar R p q := ⟨pin.qr,pin.ql,allsix _ pin.qr pin.ql⟩
  have pc: (privateRow R p).card = 6 ∨ (privateRow R p).card = 7 := by
    have lo := card_union_le ((R.erase p).biUnion id) (privateRow R p)
    rw [← private_part car pin.lr,car.thirty] at lo
    have up := card_biUnion_le_card_mul (R.erase p) id 6 (fun k hk =>
      (allsix k (mem_erase.mp hk).2 (mem_erase.mp hk).1).le)
    rw [card_erase_of_mem pin.lr,car.five] at up
    have hi: (privateRow R p).card ≤ p.card := card_le_card sdiff_subset
    rw [pin.ls] at hi
    omega
  rcases pc with six | seven
  · exfalso
    have bad: ¬ privateRow R p ⊆ C'.biUnion id := by
      intro sub
      have z := (card_le_card (show privateRow R p ⊆ p ∩ C'.biUnion id from
        subset_inter sdiff_subset sub)).trans (other.cross_le (car.lines _ pin.lr)
          (disjoint_left.mp dif pin.lr))
      omega
    obtain ⟨w,wp,wc⟩ := not_subset.mp bad
    have wo: w ∈ X \ C'.biUnion id := mem_sdiff.mpr ⟨car.sub (private_sub pin.lr wp),wc⟩
    have none (t) (d: Bar R p t) (d': ∃ z ∈ Z, t ∈ S z): t ∉ S w := by
      intro tw
      obtain ⟨z,zz,tz⟩ := d'
      have eq := card_le_one.mp (d.few h car) w (mem_filter.mpr ⟨private_sub pin.lr wp,tw⟩)
        z (mem_filter.mpr ⟨car.core h zz,tz⟩)
      exact wc (eq.symm ▸ other.core h zz)
    have active (t) (tr: t ∈ R) (ta: t ≠ a) (tp: t ≠ p): ∃ z ∈ Z, t ∈ S z := by
      obtain ⟨z,hz⟩ := card_pos.mp (rigid t tr ta tp).2
      exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have dis := fun {i j} (di: Bar R p i) (dj: Bar R p j) (ij: i ≠ j) =>
      Bar.disj car pin.lr allsix six.le di dj ij
    have dmn := dis dm.toBar dn.toBar mn
    obtain ⟨t,tw,tm,tn⟩ := dm.avoids h car pin.lr six dn dmn wp
      (none _ dm.toBar (active _ mr ma mp)) (none _ dn.toBar (active _ nr na np))
    have rest: (X \ C'.biUnion id) \ p ⊆ a ∪ (m ∪ n) := by
      intro z hz
      obtain ⟨zo,zp⟩ := mem_sdiff.mp hz
      have xx := (mem_sdiff.mp zo).1
      have zu: z ∉ users X S p := by
        intro h'
        have c: z ∈ users (X \ C'.biUnion id) S p := mem_filter.mpr ⟨zo,(mem_filter.mp h').2⟩
        rw [card_eq_zero.mp idle] at c
        exact notMem_empty _ c
      have on := (pin.nodes h).2.2 (mem_sdiff.mpr ⟨xx,fun d => (mem_union.mp d).elim zp zu⟩)
      obtain ⟨r,ru,zr⟩ := mem_biUnion.mp on
      by_cases ra: r = a
      · subst r; exact mem_union_left _ zr
      have rv: r ∈ V := mem_erase.mpr ⟨ra,ru⟩
      rw [ve,mem_insert,mem_singleton] at rv
      rcases rv with rfl|rfl
      · exact mem_union_right _ (mem_union_left _ zr)
      exact mem_union_right _ (mem_union_right _ zr)
    have e := forced_gap h car other dif many ar bc gap pin idle ma mr rest
      (mem_sdiff.mp wp).1 wo tw tm tn
    subst t
    exact no_three_driven h car pin.lr six dm dn (show Driven R S p a w from ⟨da,wp,tw⟩) dq dmn
      (dis dm.toBar da ma) (dis dm.toBar dq mq) (dis dn.toBar da na)
      (dis dn.toBar dq nq) (dis da dq aq)
  exact seven

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset MvPolynomial
open scoped Classical
variable {X Z q m l: F} {R C': D} {S: Point → D} {x y: Point} {u: F → Equation}

variable {p a b n t k: F} {T: D} {P: Curve}

theorem pin_disjoint (pin: Pin X R S p q)
    (allsix: ∀ l ∈ R, l ≠ p → l.card = 6)
    (mt: m ∈ (R.erase q).erase p) (nt: n ∈ (R.erase q).erase p) (ne: m ≠ n) :
    Disjoint m n := by
  obtain ⟨mp,mu⟩ := mem_erase.mp mt
  obtain ⟨mq,mr⟩ := mem_erase.mp mu
  obtain ⟨_,nu⟩ := mem_erase.mp nt
  obtain ⟨nq,nr⟩ := mem_erase.mp nu
  apply disjoint_left.mpr
  intro z zm zn
  exact disjoint_left.mp (pin.apart mr mq (allsix _ mr mp))
    (pin.only mr nr mp mq nq ne.symm zm zn) zm

theorem Bar.vanish (h: Data X Z S) (car: Carrier X R) (hu: Eqs X u)
    (bb: Bar R p b) (ww: x ∈ X) (wx: x ∉ b) (dl: Disjoint l b) :
    ∀ z ∈ b, valAt z (lp u ((S x).erase l)) = 0 := by
  intro z zb
  exact (hu.zero (fun t ht => (h.cov _ ww).2.1 _ (mem_of_mem_erase ht))
    ((car.lines _ bb.mem).sub zb)).mpr (bb.erase_hit h car ww wx dl zb)

theorem no_idle_full (h: Data X Z S) (car: Carrier X R)
    (pin: Pin X R S p q)
    (allsix: ∀ l ∈ R, l ≠ p → l.card = 6)
    (priv: (privateRow R p).card = 7)
    (dm: Driven R S p q x): False := by
  let T := R.erase q
  let U := T.erase p
  have pt: p ∈ T := mem_erase.mpr ⟨pin.ql.symm,pin.lr⟩
  have tc: T.card = 4 := by unfold T;rw [card_erase_of_mem pin.qr,car.five]
  have uc: U.card = 3 := by unfold U;rw [card_erase_of_mem pt,tc]
  have peq: privateRow R p = p :=
    eq_of_subset_of_card_le sdiff_subset (pin.ls.trans priv.symm).le
  have pq: Disjoint p q := by
    refine disjoint_left.mpr ?_
    intro z zp zq
    have on: z ∈ privateRow R p := peq.symm ▸ zp
    exact (mem_sdiff.mp on).2 (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨pin.ql,pin.qr⟩,zq⟩)
  have one: (q ∩ T.biUnion id).card = 1 := by
    have i: (q \ T.biUnion id).card = 5 := pin.privateSize
    rw [card_sdiff,inter_comm,dm.size] at i
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (q ∩ T.biUnion id).card by omega)
  obtain ⟨zq,zt⟩ := mem_inter.mp hz
  obtain ⟨b,bt,zb⟩ := mem_biUnion.mp zt
  change z ∈ b at zb
  have bp: b ≠ p := fun e => disjoint_left.mp pq (e ▸ zb) zq
  have bu: b ∈ U := mem_erase.mpr ⟨bp,bt⟩
  have rest: (U.erase b).card = 2 := by rw [card_erase_of_mem bu,uc]
  obtain ⟨m,n,mn,eq⟩ := card_eq_two.mp rest
  have hm: m ∈ U.erase b := by rw [eq];simp
  have hn: n ∈ U.erase b := by rw [eq];simp
  obtain ⟨mb,mu⟩ := mem_erase.mp hm
  obtain ⟨nb,nu⟩ := mem_erase.mp hn
  have bar (t) (tu: t ∈ U): Bar R p t :=
    let tp := (mem_erase.mp tu).1
    let tr := mem_of_mem_erase (mem_of_mem_erase tu)
    ⟨tr,tp,allsix _ tr tp⟩
  have mm := bar _ mu
  have nn := bar _ nu
  have bb := bar _ bu
  have miss (t) (tu: t ∈ U) (tb: t ≠ b): Disjoint q t := by
    apply disjoint_left.mpr
    intro y yq yt
    have same := card_le_one.mp one.le y (mem_inter.mpr ⟨yq,mem_biUnion.mpr
      ⟨t,mem_of_mem_erase tu,yt⟩⟩) z hz
    exact disjoint_left.mp (pin_disjoint pin allsix tu bu tb) yt (same.symm ▸ zb)
  have other (t) (tu: t ∈ U): Disjoint p t :=
    pin.apart (bar _ tu).mem (mem_erase.mp (mem_of_mem_erase tu)).1 (bar _ tu).size
  obtain ⟨y,yq⟩ := card_pos.mp (show 0 < (privateRow R q).card by
    unfold privateRow;rw [pin.privateSize];decide)
  have yy := car.sub (private_sub pin.qr yq)
  have xx := car.sub (private_sub pin.lr dm.mark)
  have py: p ∈ S y := (mem_filter.mp (show y ∈ users (R.biUnion id) S p by
    rw [pin.privateEq];exact yq)).2
  have outside (t) (tu: t ∈ U): y ∉ t :=
    fun yt => (mem_sdiff.mp yq).2 (mem_biUnion.mpr ⟨t,mem_of_mem_erase tu,yt⟩)
  have my: m ∉ S y := by
    intro u
    have i: p ∈ S y ∩ R := mem_inter.mpr ⟨py,pin.lr⟩
    rw [six_alone h car (private_sub pin.qr yq) mm.mem mm.size u,mem_singleton] at i
    exact mm.diff i.symm
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨dP,vP,np⟩ := erase_norm h hu yy (car.lines _ mm.mem) mm.size my py
    (mm.erase_hit h car yy (outside _ mu) (other _ mu))
  have nP := nn.vanish h car hu yy (outside _ nu) (other _ nu)
  have bP := bb.vanish h car hu yy (outside _ bu) (other _ bu)
  have mx := dm.one h car pin.lr mm (mem_erase.mp (mem_of_mem_erase mu)).1
  have nx := dm.one h car pin.lr nn (mem_erase.mp (mem_of_mem_erase nu)).1
  obtain ⟨dQ,vQ,mQ⟩ := erase_norm h hu xx (car.lines _ mm.mem) mm.size mx dm.used
    (mm.erase_hit h car xx (mm.notin dm.mark) (miss _ mu mb))
  obtain ⟨_,nQ,nnQ⟩ := erase_norm h hu xx (car.lines _ nn.mem) nn.size nx dm.used
    (nn.erase_hit h car xx (nn.notin dm.mark) (miss _ nu nb))
  rw [mm.size] at dP dQ
  have bQ := third_line hu (car.lines _ mm.mem) (car.lines _ nn.mem) (car.lines _ bb.mem)
    mm.size nn.size (pin_disjoint pin allsix mu nu mn) (pin_disjoint pin allsix mu bu mb)
    (pin_disjoint pin allsix nu bu nb) dP dQ
    (fun z hz => (mem_union.mp hz).elim (fun i => (mem_union.mp i).elim (vP z) (nP z)) (bP z))
    (fun z hz => (mem_union.mp hz).elim (vQ z) (nQ z)) np
    (bb.half h car hu xx (bb.notin dm.mark) (mem_erase.mp bt).1.symm)
  have count: ((T.biUnion id).erase x).card = 24 := by
    have xp: x ∈ p := (mem_sdiff.mp dm.mark).1
    have mem: x ∈ T.biUnion id := mem_biUnion.mpr ⟨p,pt,xp⟩
    have out := card_union_le (T.biUnion id) (privateRow R q)
    have big: R.biUnion id = T.biUnion id ∪ privateRow R q := private_part car pin.qr
    rw [← big,car.thirty] at out
    have num: (privateRow R q).card = 5 := pin.privateSize
    have up := h.four T (fun t ht => car.lines _ (mem_of_mem_erase ht)) tc.le
    rw [card_erase_of_mem mem];omega
  refine no_six_four_sub h hu tc (fun t ht => car.lines _ (mem_of_mem_erase ht))
    (erase_subset ..) count dQ ?_ (mem_of_mem_erase mu) (mem_of_mem_erase nu) mn mQ nnQ
  intro l hl
  obtain ⟨lx,lt⟩ := mem_erase.mp hl
  obtain ⟨r,rt,lr⟩ := mem_biUnion.mp lt
  by_cases rp: r = p
  · subst r
    have hit: l ∈ (S x).biUnion id := by
      rw [(h.cov _ xx).2.2]
      exact mem_erase.mpr ⟨lx,(car.lines _ pin.lr).sub lr⟩
    obtain ⟨j,jx,lj⟩ := mem_biUnion.mp hit
    exact (hu.zero (fun t ht => (h.cov _ xx).2.1 _ (mem_of_mem_erase ht))
      ((car.lines _ pin.lr).sub lr)).mpr (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨fun e =>
        disjoint_left.mp pq lr (e ▸ (show l ∈ j from lj)),jx⟩,lj⟩)
  by_cases rb: r = b
  · subst r;exact bQ _ lr
  have rmn: r ∈ U.erase b := mem_erase.mpr ⟨rb,mem_erase.mpr ⟨rp,rt⟩⟩
  rw [eq,mem_insert,mem_singleton] at rmn
  rcases rmn with rfl|rfl
  · exact vQ _ lr
  exact nQ _ lr

end OMA.S_g_gasca_maeztu_7.ClusterCharge

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X Z q p a b: F} {R C': D} {S: Point → D}

theorem no_idle_rigid (h: Data X Z S) (car: Carrier X R) (other: Carrier X C')
    (dif: Disjoint R C') (apart: Disjoint (X \ R.biUnion id) (X \ C'.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C') (gap: Disjoint a b)
    (pin: Pin X R S p q) (idle: (users (X \ C'.biUnion id) S p).card = 0)
    (allsix: ∀ l ∈ R, l ≠ p → l.card = 6) (rigid: RigidSixes Z S R a p) :
    False := by
  have priv := idle_avoid_repeat h car other dif apart many ar bc gap pin idle allsix rigid
  have qa: q ≠ a := by
    intro e
    have c := pin.gap_pin h car other dif apart many ar bc gap
    rw [if_pos e,idle] at c
    contradiction
  obtain ⟨qs,active⟩ := rigid q pin.qr qa pin.ql
  obtain ⟨x,hx⟩ := card_pos.mp active
  obtain ⟨xz,qx⟩ := mem_filter.mp hx
  have pq: Disjoint q p := by
    have eq: privateRow R p = p := eq_of_subset_of_card_le sdiff_subset (pin.ls.trans priv.symm).le
    apply disjoint_left.mpr
    intro z zq zp
    have on: z ∈ privateRow R p := by rw [eq];exact zp
    exact (mem_sdiff.mp on).2 (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨pin.ql,pin.qr⟩,zq⟩)
  have xp := six_seven_hit h car (car.core h xz) pin.qr qs qx pin.lr pin.ls pq
  have mark := (gap_private h car other dif many ar bc gap pin.lr).2
    (mem_inter.mpr ⟨xp,other.core h xz⟩)
  exact no_idle_full h car pin allsix priv (show Driven R S p q x from
    ⟨⟨pin.qr,pin.ql,qs⟩,mark,qx⟩)

def Narrow (X _Z: F) (S: Point → D) (R C: D) (a: F) :=
    (∃ t ∈ R, t.card = 5) ∨
    (∃ t, Pin X R S t a ∧ (users (X \ C.biUnion id) S t).card = 1)

theorem narrow_of_profile (h: Data X Z S) (car: Carrier X R) (other: Carrier X C')
    (dif: Disjoint R C') (apart: Disjoint (X \ R.biUnion id) (X \ C'.biUnion id))
    (many: 24 ≤ Z.card) (ar: a ∈ R) (bc: b ∈ C') (gap: Disjoint a b)
    (sel: FinalProfile X Z S R C' a): Narrow X Z S R C' a := by
  rcases sel with f|paid|⟨_,_,pin,idle,six,r⟩
  · exact .inl f
  · exact .inr paid
  exact False.elim (no_idle_rigid h car other dif apart many ar bc gap pin idle six r)

theorem two_profiles (h: Data X Z S) (car: Carrier X R) (other: Carrier X C')
    (dif: Disjoint R C') (apart: Disjoint (X \ R.biUnion id) (X \ C'.biUnion id))
    (many: Z.card = 24) (ar: a ∈ R) (bc: b ∈ C') (gap: Disjoint a b)
    (none: ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x) :
    Narrow X Z S R C' a ∨ Narrow X Z S C' R b :=
  (three_profiles h car other dif apart many ar bc gap none).imp
    (narrow_of_profile h car other dif apart many.ge ar bc gap)
    (narrow_of_profile h other car dif.symm apart.symm many.ge bc ar gap.symm)

end OMA.S_g_gasca_maeztu_7.ClusterCharge

end

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge
open Finset
open scoped Classical
variable {X: F} {C: D}

theorem three_of_disjoint
    (cap: ∀ l, IsLine X l → l.card ≤ 7)
    (flat: ∀ a b c, IsLine X a → IsLine X b → IsLine X c → a.card = 7 → b.card = 7 →
      c.card = 7 → Disjoint a b → Disjoint a c → ¬Disjoint b c)
    (W: D) (ln: ∀ l ∈ W, IsLine X l) (size: W.card = 3) :
    (W.biUnion id).card ≤ 20 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp size
  have la := ln a (by simp)
  have lb := ln b (by simp)
  have lc := ln c (by simp)
  have ca := cap a la
  have cb := cap b lb
  have cc := cap c lc
  simp only [biUnion_insert,singleton_biUnion,id_eq]
  by_contra! big
  have ab := card_union_add_card_inter a (b ∪ c)
  have bc := card_union_add_card_inter b c
  have da: Disjoint a (b ∪ c) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have db: Disjoint b c := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact flat a b c la lb lc (by omega) (by omega) (by omega)
    (da.mono_right subset_union_left) (da.mono_right subset_union_right) db

theorem missing_lines {a b: ℝ × ℝ × ℝ} (pa: a.1 ≠ 0 ∨ a.2.1 ≠ 0) :
    (∃ p: ℝ × ℝ, a.1*p.1+a.2.1*p.2+a.2.2=0 ∧ b.1*p.1+b.2.1*p.2+b.2.2=0) ∨
      ∃ v w: ℝ, (v ≠ 0 ∨ w ≠ 0) ∧ a.1*v+a.2.1*w=0 ∧ b.1*v+b.2.1*w=0 := by
  by_cases d: a.1*b.2.1-a.2.1*b.1 = 0
  · right
    refine ⟨-a.2.1,a.1,?_,by ring,by linear_combination d⟩
    exact pa.elim (fun h => .inr h) (fun h => .inl (neg_ne_zero.mpr h))
  left
  refine ⟨((a.2.1*b.2.2-a.2.2*b.2.1)/(a.1*b.2.1-a.2.1*b.1),
    (a.2.2*b.1-a.1*b.2.2)/(a.1*b.2.1-a.2.1*b.1)),?_,?_⟩ <;> dsimp <;> apply mul_right_cancel₀ d <;>
    simp only [zero_mul,add_mul,mul_assoc,div_mul_cancel₀ _ d] <;> ring

end OMA.S_g_gasca_maeztu_7.ClusterCharge
open OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.ClusterCharge Finset
open scoped Classical

theorem OMA.solution: OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X gc hit line cov u hu cap flat four G size full _gc2 D hd E he ne sep apart Z big a ha b hb gap avoids S cs
  obtain ⟨ld,sd,nd⟩ := (full D).mp hd
  obtain ⟨le,se,ne'⟩ := (full E).mp he
  have d: Carrier X D := ⟨ld,sd,nd⟩
  have e: Carrier X E := ⟨le,se,ne'⟩
  have sub: Z ⊆ X := inter_subset_left.trans d.sub
  have pair: ({D,E}: Finset (Finset (Finset Point))) = G :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,hd,he]) (by simp [size,ne])
  have common (W: Finset (Finset Point)) (lines: ∀ l ∈ W, IsLine X l) (sz: W.card = 5) (cover: (W.biUnion id).card = 30) :
      Z ⊆ W.biUnion id := by
    have mem := (full W).mpr ⟨lines,sz,cover⟩
    rw [← pair,mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
  have h: ClusterCharge.Data X Z S :=
    ⟨gc,cap,three_of_disjoint cap flat,four,sub,cs,common⟩
  have none: ∀ x ∈ Z, a ∉ S x ∧ b ∉ S x := by
    intro x hx
    obtain ⟨pt,dir⟩ := avoids x hx (S x) (cs x (sub hx))
    rcases missing_lines (b := u b) (hu a (ld a ha)).1 with ⟨p,pa,pb⟩ | ⟨v,w,good,sa,sb⟩
    · exact ⟨fun t => pt p pa pb a t pa,fun t => pt p pa pb b t pb⟩
    · exact ⟨fun t => dir v w good sa sb a t sa,fun t => dir v w good sa sb b t sb⟩
  rcases two_profiles h d e sep apart big ha hb gap none with (f | ⟨t,p,c⟩) | (f | ⟨t,p,c⟩)
  · obtain ⟨t,ht,s⟩ := f
    exact .inl ⟨t,mem_union_left _ ht,s⟩
  · exact .inr (.inl ⟨t,p.lr,p.ls,p.us,c,p.privateEq⟩)
  · obtain ⟨t,ht,s⟩ := f
    exact .inl ⟨t,mem_union_right _ ht,s⟩
  · exact .inr (.inr ⟨t,p.lr,p.ls,p.us,c,p.privateEq⟩)
