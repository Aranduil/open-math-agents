import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Matching constraints at two disjoint sevens

The degree-seven statement is by @thatoneguy006. The interpolation
lemmas adapt the public proof of g-gasca-maeztu-7.R1.H3.R1.H1,
including work by @drdedge (Apache-2.0).
-/

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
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
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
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
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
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
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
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
def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
def CanSep (d : ℕ) (Y : Finset Point) (x : Point) : Prop :=
  ∃ G, Separates d Y x G
theorem interpolate_users {Y : Finset Point} {d : ℕ} (g : ↥Y → ℝ)
    (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G : DSpace d, samples Y d G = g := by
  have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e : g x = 0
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
theorem line_separates_two {p q : Point} (ne : q ≠ p) :
    ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq : q.1 = p.1
  · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
private theorem partner_degree {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem partner_product {D : Finset (Finset Point)} {u : Finset Point → Equation}
    (good : ∀ L ∈ D, proper (u L)) :
    (∏ L ∈ D, form (u L)).totalDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g := good a (mem_insert_self ..)
    have gs : ∀ L ∈ s, proper (u L) := fun L hl => good L (mem_insert_of_mem hl)
    have nz : (∏ L ∈ s, form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
def mulBy (G : Curve) (d : ℕ) : DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G : Curve} (nz : G ≠ 0) (d : ℕ) : Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem line_dvd_zeros {u : Equation} (hu : proper u) {d : ℕ} {F : Curve}
    (dF : F.totalDegree ≤ d) {R : Finset Point} (size : d < R.card) (on : ∀ p ∈ R, through u p)
    (zero : ∀ p ∈ R, valAt p F = 0) : form u ∣ F := by
  obtain ⟨R',sub,size'⟩ := exists_subset_card_eq (show d+1 ≤ R.card from size)
  replace on : ∀ p ∈ R', through u p := fun p hp => on p (sub hp)
  replace zero : ∀ p ∈ R', valAt p F = 0 := fun p hp => zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e := (totalDegree_eq_zero_iff_eq_C (p := F)).mp (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R'.card by omega)
    have z := zero p hp
    rw [e] at z ⊢
    have : coeff 0 F = 0 := by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx : x ∈ R') : CanSep (d+1) R' x := by
    choose! l dl zl nl using fun q (hq : q ≠ x) => line_separates_two hq
    refine ⟨∏ q ∈ R'.erase x, l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a := sum_le_sum (s := R'.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur : Function.Surjective (samples R' (d+1)) := fun g => interpolate_users g fun x _ => sep x x.2
  have rk := LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g : DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj : Function.Injective g := fun a b e => mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) e)
  have dim : finrank ℝ (DSpace d) = finrank ℝ ↥(LinearMap.ker (samples R' (d+1))) := by
    rw [dim_space]
    have e : (d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2) := by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z : ↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) hv).symm⟩

end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
open Finset MvPolynomial
open scoped Classical
namespace ThreeSeven
variable {A a b c d e L M : Finset Point} {S : Finset (Finset Point)} {x y p : Point}

theorem peel {R : Finset Point} {F : Curve} {n : ℕ} (line : IsLine A a) (sub : R ⊆ a)
    (deg : F.totalDegree ≤ n+1) (sz : n+1 < R.card) (zero : ∀ y ∈ R, valAt y F = 0) :
    (∀ y ∈ a, valAt y F = 0) ∧ ∃ G : Curve, G.totalDegree ≤ n ∧
    ∀ y ∈ A, y ∉ a → (valAt y G = 0 ↔ valAt y F = 0) := by
  obtain ⟨u,hu,rfl⟩ := line
  obtain ⟨G,rfl⟩ := line_dvd_zeros hu deg sz (fun y hy => (mem_filter.mp (sub hy)).2) zero
  constructor
  · intro y hy
    rw [map_mul, (form_through u y).mpr (mem_filter.mp hy).2,zero_mul]
  refine ⟨G,?_,?_⟩
  · by_cases z : G = 0
    · simp [z]
    rw [totalDegree_mul_of_isDomain (form_ne_zero hu) z,form_deg hu] at deg
    omega
  · intro y hy hn
    have nz : valAt y (form u) ≠ 0 :=
      fun h => hn (mem_filter.mpr ⟨hy,(form_through u y).mp h⟩)
    rw [map_mul,mul_eq_zero,or_iff_right nz]

theorem counted (cover : IsCover A x S) (ha : IsLine A a) (avo : a ∉ S)
    {T : Finset (Finset Point)} (sub : T ⊆ S) : (a ∩ T.biUnion id).card ≤ T.card := by
  calc
    _ ≤ (T.biUnion fun r => a ∩ r).card := by
      apply card_le_card
      intro z hz
      obtain ⟨hz,hu⟩ := mem_inter.mp hz
      obtain ⟨r,hr,zr⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hz,zr⟩⟩
    _ ≤ ∑ r ∈ T, (a ∩ r).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, 1 := sum_le_sum fun r hr =>
      ha.overlap (cover.2.1 r (sub hr)) (fun eq => avo (eq.symm ▸ sub hr))
    _ = _ := by simp

theorem unique_hit (cover : IsCover A x S) (ha : IsLine A a) (sa : a.card = 7)
    (xa : x ∉ a) (avo : a ∉ S) (ls : L ∈ S) :
    ∃ z ∈ a, z ∈ L ∧ ∀ t ∈ a, t ∉ (S.erase L).biUnion id ↔ t ∈ L := by
  have bound := counted cover ha avo (erase_subset L S)
  rw [card_erase_of_mem ls,cover.1] at bound
  have miss : ¬ a ⊆ (S.erase L).biUnion id := by
    intro sub
    rw [inter_eq_left.mpr sub,sa] at bound
    omega
  obtain ⟨z,za,zu⟩ := not_subset.mp miss
  have must (t) (ta : t ∈ a) (tu : t ∉ (S.erase L).biUnion id) : t ∈ L := by
    have tv : t ∈ S.biUnion id := by
      rw [cover.2.2]
      exact mem_erase.mpr ⟨fun e => xa (e ▸ ta),ha.sub ta⟩
    obtain ⟨r,hr,tr⟩ := mem_biUnion.mp tv
    by_cases e : r = L
    · exact e ▸ tr
    exact (tu (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨e,hr⟩,tr⟩)).elim
  have zl := must z za zu
  refine ⟨z,za,zl,fun t ta => ⟨must t ta,fun tl => ?_⟩⟩
  have eq : t = z := card_le_one.mp (ha.overlap (cover.2.1 L ls) (fun e => avo (e.symm ▸ ls)))
    t (mem_inter.mpr ⟨ta,tl⟩) z (mem_inter.mpr ⟨za,zl⟩)
  exact eq.symm ▸ zu

end ThreeSeven
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.ThreeSeven
open Finset MvPolynomial
open scoped Classical
variable {A a b v L N P Q d e : Finset Point} {S T : Finset (Finset Point)} {x y p : Point}

theorem erased (cover : IsCover A x S) {z : Point} (hz : z ∈ A)
    (zl : z ∉ L) : z ∈ (S.erase L).biUnion id ↔ z ≠ x := by
  constructor
  · intro zu
    obtain ⟨t,ht,zt⟩ := mem_biUnion.mp zu
    have zS : z ∈ S.biUnion id := mem_biUnion.mpr ⟨t,mem_of_mem_erase ht,zt⟩
    rw [cover.2.2] at zS
    exact (mem_erase.mp zS).1
  · intro zx
    have zS : z ∈ S.biUnion id := by rw [cover.2.2]; exact mem_erase.mpr ⟨zx,hz⟩
    obtain ⟨t,ht,zt⟩ := mem_biUnion.mp zS
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun eq => zl (eq ▸ (show z ∈ t from zt)),ht⟩,zt⟩

theorem sample (cover : IsCover A x S) (ha : IsLine A a) (sa : a.card = 7)
    (xa : x ∉ a) (na : a ∉ S) (ls : L ∈ S) (pa : p ∈ a) (pl : p ∈ L) :
    ∃ F : Curve, F.totalDegree ≤ 6 ∧ valAt p F = 1 ∧
    (∀ z ∈ a, z ≠ p → valAt z F = 0) ∧
    (∀ z ∈ A, valAt z F = 0 ↔ z ∈ (S.erase L).biUnion id) := by
  obtain ⟨_,_,_,ua⟩ := unique_hit cover ha sa xa na ls
  have line := cover.2.1 L ls
  obtain ⟨u,hu⟩ := eqs_exist A
  have lines : ∀ t ∈ S.erase L, IsLine A t := fun t ht => cover.2.1 t (mem_of_mem_erase ht)
  let P := lp u (S.erase L)
  have nz : valAt p P ≠ 0 := fun z => (ua p pa).mpr pl ((hu.zero lines (ha.sub pa)).mp z)
  let F := C (valAt p P)⁻¹ * P
  have test (z) (hz : z ∈ A) : valAt z F = 0 ↔ z ∈ (S.erase L).biUnion id := by
    simp only [F,map_mul,valAt,aeval_C]
    change (valAt p P)⁻¹ * valAt z P = 0 ↔ _
    rw [mul_eq_zero,or_iff_right (inv_ne_zero nz)]
    exact hu.zero lines hz
  refine ⟨F,?_,?_,?_,test⟩
  · have dp : P.totalDegree = 6 := by
      unfold P lp
      rw [partner_product (fun t ht => (hu t (lines t ht)).1),card_erase_of_mem ls,cover.1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,dp])
  · simp only [F,map_mul,valAt,aeval_C]
    exact inv_mul_cancel₀ nz
  · intro z za zp
    apply (test z (ha.sub za)).mpr
    by_contra zn
    exact zp (card_le_one.mp (ha.overlap line (fun eq => na (eq.symm ▸ ls)))
      z (mem_inter.mpr ⟨za,(ua z za).mp zn⟩) p (mem_inter.mpr ⟨pa,pl⟩))

theorem difference (ha : IsLine A a) (sa : a.card = 7)
    (c : IsCover A x S) (xa : x ∉ a) (na : a ∉ S) (ls : L ∈ S)
    (c' : IsCover A y T) (ya : y ∉ a) (ma : a ∉ T) (nt : N ∈ T)
    (pa : p ∈ a) (pl : p ∈ L) (pn : p ∈ N) :
    ∃ H : Curve, H.totalDegree ≤ 5 ∧ ∀ z ∈ A, z ∉ a →
    (z ∈ (S.erase L).biUnion id → z ∈ (T.erase N).biUnion id → valAt z H = 0) ∧
    (valAt z H = 0 → (z ∈ (S.erase L).biUnion id ↔ z ∈ (T.erase N).biUnion id)) := by
  obtain ⟨F,df,pf,af,tf⟩ := sample c ha sa xa na ls pa pl
  obtain ⟨G,dg,pg,ag,tg⟩ := sample c' ha sa ya ma nt pa pn
  have deg := (totalDegree_sub F G).trans (max_le df dg)
  have za (z) (hz : z ∈ a) : valAt z (F-G) = 0 := by
    rw [map_sub,sub_eq_zero]
    by_cases e : z = p
    · rw [e,pf,pg]
    rw [af z hz e,ag z hz e]
  obtain ⟨_,H,dh,hh⟩ := peel (n := 5) ha (Subset.refl _) deg (by omega) za
  refine ⟨H,dh,fun z hz zn => ?_⟩
  rw [hh z hz zn,map_sub,sub_eq_zero,← tf z hz,← tg z hz]
  exact ⟨fun hf hg => hf.trans hg.symm,fun e => by rw [e]⟩

theorem common (ha : IsLine A a) (hb : IsLine A b) (hv : IsLine A v)
    (sa : a.card = 7) (sb : b.card = 7) (sv : v.card = 6)
    (ab : Disjoint a b) (av : Disjoint a v) (bv : Disjoint b v)
    (c : IsCover A x S) (xa : x ∉ a) (xb : x ∉ b) (xv : x ∉ v)
    (na : a ∉ S) (nb : b ∉ S) (nv : v ∉ S) (ls : L ∈ S)
    (c' : IsCover A y T) (ya : y ∉ a) (yb : y ∉ b) (yv : y ∉ v)
    (ma : a ∉ T) (lt : L ∈ T) (xy : x ≠ y) (xA : x ∈ A) :
    ∃ F : Curve, F.totalDegree ≤ 3 ∧ valAt x F ≠ 0 ∧
    ∀ z ∈ A, z ∉ a → z ∉ b → z ∉ v →
    (z ∈ (S.erase L).biUnion id → z ∈ (T.erase L).biUnion id → valAt z F = 0) ∧
    (valAt z F = 0 → (z ∈ (S.erase L).biUnion id ↔ z ∈ (T.erase L).biUnion id)) := by
  obtain ⟨p,pa,pl,_⟩ := unique_hit c ha sa xa na ls
  obtain ⟨H,dh,hh⟩ := difference ha sa c xa na ls c' ya ma lt pa pl pl
  have size : 5 < (b \ L).card := by
    have w := hb.overlap (c.2.1 L ls) (fun e => nb (e.symm ▸ ls))
    have f := card_sdiff_add_card_inter b L
    omega
  have zb (z) (hz : z ∈ b \ L) : valAt z H = 0 := by
    obtain ⟨zb,zn⟩ := mem_sdiff.mp hz
    have zA := hb.sub zb
    exact (hh z zA (disjoint_left.mp ab.symm zb)).1
      ((erased c zA zn).mpr (fun eq => xb (eq ▸ zb)))
      ((erased c' zA zn).mpr (fun eq => yb (eq ▸ zb)))
  obtain ⟨_,G,dg,hg⟩ := peel (n := 4) hb sdiff_subset dh size zb
  have size' : 4 < (v \ L).card := by
    have w := hv.overlap (c.2.1 L ls) (fun e => nv (e.symm ▸ ls))
    have f := card_sdiff_add_card_inter v L
    omega
  have zv (z) (hz : z ∈ v \ L) : valAt z G = 0 := by
    obtain ⟨zv,zn⟩ := mem_sdiff.mp hz
    have zA := hv.sub zv
    apply (hg z zA (disjoint_left.mp bv.symm zv)).mpr
    exact (hh z zA (disjoint_left.mp av.symm zv)).1
      ((erased c zA zn).mpr (fun eq => xv (eq ▸ zv)))
      ((erased c' zA zn).mpr (fun eq => yv (eq ▸ zv)))
  obtain ⟨vv,F,df,hf⟩ := peel (n := 3) hv sdiff_subset dg size' zv
  have xl : x ∉ L := by
    intro h
    have z : x ∈ S.biUnion id := mem_biUnion.mpr ⟨L,ls,h⟩
    rw [c.2.2] at z
    exact (mem_erase.mp z).1 rfl
  refine ⟨F,df,?_,?_⟩
  · intro z
    have eq := (hh x xA xa).2 ((hg x xA xb).mp ((hf x xA xv).mp z))
    exact (erased c xA xl).mp (eq.mpr ((erased c' xA xl).mpr xy)) rfl
  · intro z zA za zb zv
    rw [hf z zA zv,hg z zA zb]
    exact hh z zA za

end OMA.S_g_gasca_maeztu_7.ThreeSeven
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical

end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

/-- On a poised residual set, separations supported on a prescribed part
of it cost one dimension each. Equality forces vanishing on the spare nodes. -/
theorem rank_at {Z e A B : Finset Point}
    (inj : Function.Injective (samples Z 3))
    (out : Disjoint A ((Z \ e) ∪ B))
    (sep : ∀ x ∈ A, CanSep 3 (A ∪ ((Z \ e) ∪ B)) x) :
    A.card ≤ (Z ∩ e).card ∧
    (A.card = (Z ∩ e).card → ∀ q : DSpace 3, q ∈ I (Z \ e) 3 →
      ∀ p ∈ B, valAt p q.val = 0) := by
  let W := I (Z \ e) 3
  let source := (samples (Z ∩ e) 3).comp W.subtype
  have one : Function.Injective source := by
    intro f g eq
    apply Subtype.ext
    apply inj
    funext z
    by_cases h : z.val ∈ e
    · exact congrFun eq ⟨z.val, mem_inter.mpr ⟨z.property,h⟩⟩
    · have hz := mem_sdiff.mpr ⟨z.property,h⟩
      exact (mem_I.mp f.property z.val hz).trans (mem_I.mp g.property z.val hz).symm
  let target := (samples A 3).comp W.subtype
  have solve (g : ↥A → ℝ) :
      ∃ f : ↥W, target f = g ∧ ∀ p ∈ B, valAt p f.val.val = 0 := by
    let R := A ∪ ((Z \ e) ∪ B)
    let v : ↥R → ℝ := fun x => if h : x.val ∈ A then g ⟨x.val,h⟩ else 0
    have exists_sep : ∀ x : ↥R, v x ≠ 0 → CanSep 3 R x.val := by
      intro x hx
      by_cases ha : x.val ∈ A
      · exact sep _ ha
      exact (hx (dif_neg ha)).elim
    obtain ⟨f,hf⟩ := interpolate_users v exists_sep
    have van (p : Point) (hp : p ∈ (Z \ e) ∪ B) : valAt p f.val = 0 :=
      (congrFun hf ⟨p,mem_union_right _ hp⟩).trans (dif_neg (disjoint_right.mp out hp))
    refine ⟨⟨f,mem_I.mpr (fun p hp => van p (mem_union_left _ hp))⟩,?_,
      fun p hp => van p (mem_union_right _ hp)⟩
    funext p
    exact (congrFun hf ⟨p.val, mem_union_left _ p.property⟩).trans (dif_pos p.property)
  have onto : Function.Surjective target := by
    intro g
    obtain ⟨f,h,_⟩ := solve g
    exact ⟨f,h⟩
  have a := LinearMap.finrank_le_finrank_of_injective one
  have b := LinearMap.finrank_le_finrank_of_surjective onto
  rw [Module.finrank_pi,Fintype.card_coe] at a b
  refine ⟨b.trans a, ?_⟩
  intro exactRank q hq
  have mono : Function.Injective target := by
    have D : finrank ℝ ↥W = finrank ℝ (↥A → ℝ) := by
      rw [Module.finrank_pi,Fintype.card_coe]
      exact le_antisymm (a.trans_eq exactRank.symm) b
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := ↥W) (V₂ := ↥A → ℝ) (f := target) D).mpr onto
  obtain ⟨f,h,van⟩ := solve (target ⟨q,hq⟩)
  have same : f = ⟨q,hq⟩ := mono h
  rw [same] at van
  exact van

structure Frame (X a b c d Z : Finset Point) : Prop where
  gc : IsGC 7 X
  la : IsLine X a
  lb : IsLine X b
  lc : IsLine X c
  ld : IsLine X d
  na : a.card = 7
  nb : b.card = 7
  nc : c.card = 6
  nd : d.card = 6
  ab : Disjoint a b
  gap : Disjoint (a ∪ b) (c ∪ d)
  cd : Disjoint c d
  residual : Z = X \ ((a ∪ b) ∪ (c ∪ d))

variable {X a b c d Z e f : Finset Point}

theorem Frame.swap (g : Frame X a b c d Z) : Frame X a b d c Z :=
  ⟨g.gc,g.la,g.lb,g.ld,g.lc,g.na,g.nb,g.nd,g.nc,g.ab,by rw [union_comm d];exact g.gap,
   g.cd.symm,by rw [union_comm d];exact g.residual⟩

theorem Frame.ten (g : Frame X a b c d Z) : Z.card = 10 := by
  have sub := union_subset (union_subset g.la.sub g.lb.sub) (union_subset g.lc.sub g.ld.sub)
  rw [g.residual,card_sdiff_of_subset sub,card_union_of_disjoint g.gap,
    card_union_of_disjoint g.ab,card_union_of_disjoint g.cd,g.na,g.nb,g.nc,g.nd,g.gc.1]

theorem Frame.unique (g : Frame X a b c d Z) : Function.Injective (samples Z 3) := by
  obtain ⟨u,good⟩ := eqs_exist X
  let L := form (u a) * form (u b) * form (u c) * form (u d)
  have nz : L ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (form_ne_zero (good _ g.la).1) (form_ne_zero (good _ g.lb).1))
    (form_ne_zero (good _ g.lc).1)) (form_ne_zero (good _ g.ld).1)
  rw [injective_iff_map_eq_zero]
  intro h van
  have w : h.val * L = 0 := by
    apply vanishing_zero g.gc
    · have bound : L.totalDegree ≤ 4 := by
        unfold L
        exact (totalDegree_mul _ _).trans (Nat.add_le_add
          ((totalDegree_mul _ _).trans (Nat.add_le_add
            ((totalDegree_mul _ _).trans (Nat.add_le_add (form_degree _) (form_degree _)))
              (form_degree _))) (form_degree _))
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (deg_mem h) bound)
    intro p hp
    rw [map_mul,mul_eq_zero]
    by_cases inZ : p ∈ Z
    · exact Or.inl (congrFun van ⟨p,inZ⟩)
    right
    have on : p ∈ (a ∪ b) ∪ (c ∪ d) := by
      by_contra hn
      exact inZ (g.residual.symm ▸ mem_sdiff.mpr ⟨hp,hn⟩)
    simp only [L,map_mul,mul_eq_zero,good.mem g.la hp,good.mem g.lb hp,
      good.mem g.lc hp,good.mem g.ld hp]
    simp only [mem_union] at on
    tauto
  exact Subtype.ext ((mul_eq_zero.mp w).resolve_right nz)

theorem Frame.basis (g : Frame X a b c d Z) {z : Point} (hz : z ∈ Z) :
    ∃ q : DSpace 3, valAt z q.val ≠ 0 ∧ ∀ p ∈ Z, p ≠ z → valAt p q.val = 0 := by
  have surj : Function.Surjective (samples Z 3) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp g.unique
    rw [dim_space,Module.finrank_pi,Fintype.card_coe,g.ten]
  obtain ⟨q,v⟩ := surj (fun p => if p.val = z then 1 else 0)
  refine ⟨q, ?_, ?_⟩
  · have w := congrFun v ⟨z,hz⟩
    change valAt z q.val = if z = z then 1 else 0 at w
    rw [w,if_pos rfl]
    exact one_ne_zero
  intro p hp ne
  exact (congrFun v ⟨p,hp⟩).trans (if_neg ne)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e f : Finset Point} {S : Point → Finset (Finset Point)}
def Users (c : Finset Point) (S : Point → Finset (Finset Point)) (e : Finset Point) :=
  c.filter fun x => e ∈ S x

def Fits (X a b c d : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ x ∈ c, IsCover X x (S x) ∧ a ∉ S x ∧ b ∉ S x ∧ d ∉ S x

theorem Frame.outside (g : Frame X a b c d Z) {x : Point} (hx : x ∈ c) :
    x ∈ X ∧ x ∉ a ∧ x ∉ b ∧ x ∉ d ∧ x ∉ Z := by
  have gap := disjoint_right.mp g.gap (mem_union_left d hx)
  rw [g.residual]
  exact ⟨g.lc.sub hx,fun h => gap (mem_union_left _ h),fun h => gap (mem_union_right _ h),
    disjoint_left.mp g.cd hx,fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_union_left _ hx))⟩

theorem Frame.user_bound (g : Frame X a b c d Z) (v : Fits X a b c d S) (e : Finset Point) :
    let Y := Users c S e
    Y.card ≤ (Z ∩ e).card + 1 ∧
    (Y.card = (Z ∩ e).card + 1 → ∀ q : DSpace 3, q ∈ I (Z \ e) 3 →
      ∀ p ∈ c, p ∉ e → p ∉ Y → valAt p q.val = 0) := by
  let Y := Users c S e
  change Y.card ≤ _ ∧ (Y.card = _ → _)
  by_cases non : Y.Nonempty
  case neg =>
    have em := not_nonempty_iff_eq_empty.mp non
    rw [em,card_empty]
    exact ⟨Nat.zero_le _,fun h => by omega⟩
  obtain ⟨y,hy⟩ := non
  obtain ⟨yc,ey⟩ := mem_filter.mp hy
  obtain ⟨cy,yn,_,_⟩ := v y yc
  obtain ⟨_,ya,yb',yd',_⟩ := g.outside yc
  let A := Y.erase y
  let B := c \ (Y ∪ e)
  have out : Disjoint A ((Z \ e) ∪ B) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have xy : x ∈ Y := mem_of_mem_erase hx
    rcases mem_union.mp hx' with h | h
    · exact (g.outside (mem_filter.mp xy).1).2.2.2.2 (mem_sdiff.mp h).1
    · exact (mem_sdiff.mp h).2 (mem_union_left _ xy)
  have sep (x) (hx : x ∈ A) : CanSep 3 (A ∪ ((Z \ e) ∪ B)) x := by
    obtain ⟨ne,xy⟩ := mem_erase.mp hx
    obtain ⟨xc,ex⟩ := mem_filter.mp xy
    obtain ⟨cx,xn,xb,xd⟩ := v x xc
    obtain ⟨xx,xa,xb',xd',_⟩ := g.outside xc
    obtain ⟨P,deg,nz,zr⟩ := common g.la g.lb g.ld g.na g.nb g.nd g.ab
      (g.gap.mono (subset_union_left) (subset_union_right))
      (g.gap.mono (subset_union_right) (subset_union_right))
      cx xa xb' xd' xn xb xd ex cy ya yb' yd' yn ey ne xx
    refine ⟨P,deg,nz,?_⟩
    intro p hp px
    have safe : p ∈ X ∧ p ∉ a ∧ p ∉ b ∧ p ∉ d ∧ p ∉ e ∧ p ≠ y := by
      rcases mem_union.mp hp with ha | hr
      · obtain ⟨py,py'⟩ := mem_erase.mp ha
        obtain ⟨pc,pe⟩ := mem_filter.mp py'
        obtain ⟨xp,pa,pb,pd,_⟩ := g.outside pc
        refine ⟨xp,pa,pb,pd,?_,py⟩
        intro ep
        have cover := (v p pc).1
        have bad : p ∈ (S p).biUnion id := mem_biUnion.mpr ⟨e,pe,ep⟩
        rw [cover.2.2] at bad
        exact (mem_erase.mp bad).1 rfl
      rcases mem_union.mp hr with hz | h
      · obtain ⟨pz,pe⟩ := mem_sdiff.mp hz
        have py : p ≠ y := fun h => (g.outside yc).2.2.2.2 (h ▸ pz)
        rw [g.residual] at pz
        simp only [mem_sdiff,mem_union,not_or] at pz
        exact ⟨pz.1,pz.2.1.1,pz.2.1.2,pz.2.2.2,pe,py⟩
      obtain ⟨pc,pe⟩ := mem_sdiff.mp h
      obtain ⟨xp,pa,pb,pd,_⟩ := g.outside pc
      exact ⟨xp,pa,pb,pd,fun h => pe (mem_union_right _ h),
        fun h => pe (mem_union_left _ (h.symm ▸ hy))⟩
    obtain ⟨xp,pa,pb,pd,pe,py⟩ := safe
    exact (zr p xp pa pb pd).1 ((erased cx xp pe).mpr px) ((erased cy xp pe).mpr py)
  obtain ⟨bound,eq⟩ := rank_at g.unique out sep
  have size : A.card + 1 = Y.card := card_erase_add_one hy
  refine ⟨by omega,?_⟩
  intro h q hq p pc pe py
  exact eq (by omega) q hq p (mem_sdiff.mpr ⟨pc,by simpa [py,pe]⟩)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e f : Finset Point} {S : Point → Finset (Finset Point)}

theorem Frame.cubic (g : Frame X a b c d Z) {z : Point} (hz : z ∈ Z)
    {P : DSpace 3} (nz : valAt z P.val ≠ 0)
    (zeros : ∀ p ∈ Z, p ≠ z → valAt p P.val = 0)
    {A : Finset Point} (sub : A ⊆ c) (miss : ∀ p ∈ A, valAt p P.val = 0) : A.card ≤ 3 := by
  by_contra! big
  obtain ⟨_,Q,dq,div⟩ := peel (n := 2) g.lc sub (deg_mem P) big miss
  have spec (p : Point) (hp : p ∈ Z) : valAt p Q = 0 ↔ valAt p P.val = 0 := by
    apply div p
    · rw [g.residual] at hp
      exact (mem_sdiff.mp hp).1
    exact fun h => (g.outside h).2.2.2.2 hp
  have ne : Q ≠ 0 := by
    intro bad
    exact nz ((spec z hz).mp (by rw [bad,map_zero]))
  let u : Equation := (1,0,-z.1)
  have vu : valAt z (form u) = 0 := (form_through _ _).mpr (by simp [through,u])
  have nd : form u ≠ 0 := form_ne_zero (Or.inl one_ne_zero)
  let R : DSpace 3 := ⟨Q * form u, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul _ _).trans (Nat.add_le_add dq (form_degree u)))⟩
  have van : R = 0 := by
    apply g.unique
    rw [map_zero]
    funext p
    change valAt p.val (Q * form u) = 0
    rw [map_mul,mul_eq_zero]
    by_cases h : p.val = z
    · exact Or.inr (h.symm ▸ vu)
    exact Or.inl ((spec _ p.property).mpr (zeros _ p.property h))
  exact mul_ne_zero ne nd (congrArg Subtype.val van)

theorem Frame.price (g : Frame X a b c d Z) (v : Fits X a b c d S)
    {z : Point} (hz : z ∈ Z) (ze : z ∈ e) (zf : z ∈ f)
    (le : IsLine X e) (lf : IsLine X f)
    (hit : ∀ x ∈ c, e ∈ S x ∨ f ∈ S x) : 5 ≤ (Z ∩ e).card + (Z ∩ f).card := by
  by_contra! small
  have cov : Users c S e ∪ Users c S f = c := by
    ext x
    simp only [Users,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h => (hit _ h).imp (And.intro h) (And.intro h)⟩
  have cnt := card_union_add_card_inter (Users c S e) (Users c S f)
  rw [cov,g.nc] at cnt
  obtain ⟨ee,ez⟩ := g.user_bound v e
  obtain ⟨fe,fz⟩ := g.user_bound v f
  have sep : Disjoint (Users c S e) (Users c S f) := by
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨q,nz,off⟩ := g.basis hz
  have ev := ez (by omega) q (mem_I.mpr fun p hp =>
    off p (mem_sdiff.mp hp).1 (fun h => (mem_sdiff.mp hp).2 (h.symm ▸ ze)))
  have fv := fz (by omega) q (mem_I.mpr fun p hp =>
    off p (mem_sdiff.mp hp).1 (fun h => (mem_sdiff.mp hp).2 (h.symm ▸ zf)))
  have smallC : (c \ (e ∪ f)).card ≤ 3 := by
    apply g.cubic hz nz off sdiff_subset
    intro p hp
    obtain ⟨pc,pe⟩ := mem_sdiff.mp hp
    by_cases h : p ∈ Users c S e
    · exact fv p pc (fun w => pe (mem_union_right _ w)) (disjoint_left.mp sep h)
    exact ev p pc (fun w => pe (mem_union_left _ w)) h
  have overlap (L) (trace : IsLine X L) (on : z ∈ L) : (c ∩ L).card ≤ 1 :=
    g.lc.overlap trace (fun h => (g.outside (h.symm ▸ on)).2.2.2.2 hz)
  have sz := card_sdiff_add_card_inter c (e ∪ f)
  rw [inter_union_distrib_left,g.nc] at sz
  have := card_union_le (c ∩ e) (c ∩ f)
  have := overlap e le ze
  have := overlap f lf zf
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {z : Point} {T : Finset (Finset Point)}

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-!
# One redundant sample forces a line

If a degree-d interpolation set has one redundant sample, delete a point z
to get a basis. If every polynomial of degree at most d+1 vanishing on
the original set also vanishes at p, every such polynomial vanishing
on the samples on the line pz must vanish at p. Indeed, interpolate its
quotient by the line equation at the basis points off the line.
The line therefore contains at least d+2 samples.
-/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X Z Y f : Finset Point} {p : Point} {d : ℕ}

theorem erase_poised (inj : Function.Injective (samples Y d))
    (count : Y.card = finrank ℝ (DSpace d) + 1) :
    ∃ z ∈ Y, Function.Surjective (samples (Y.erase z) d) := by
  have missing : ∃ z ∈ Y, ¬ CanSep d Y z := by
    by_contra! all
    have onto : Function.Surjective (samples Y d) := by
      intro v
      exact interpolate_users v (fun z _ => all z z.property)
    have h := LinearMap.finrank_le_finrank_of_surjective onto
    rw [Module.finrank_pi,Fintype.card_coe] at h
    omega
  obtain ⟨z,hz,bad⟩ := missing
  refine ⟨z,hz,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have zero (y) (hy : y ∈ Y) (ne : y ≠ z) : valAt y q.val = 0 :=
      congrFun hq ⟨y,mem_erase.mpr ⟨ne,hy⟩⟩
    have atz : valAt z q.val = 0 :=
      Classical.byContradiction fun nz => bad ⟨q.val,deg_mem q,nz,zero⟩
    apply inj
    rw [map_zero]
    funext y
    by_cases ne : y.val = z
    · change valAt y.val q.val = 0
      rw [ne,atz]
    exact zero y y.property ne
  · rw [Module.finrank_pi,Fintype.card_coe,card_erase_of_mem hz,count,Nat.add_sub_cancel]

theorem restrict_away (inj : Function.Injective (samples Z (d+1)))
    (line : IsLine X f) :
    Function.Injective (samples (Z \ f) d) := by
  obtain ⟨u,proper_u,rfl⟩ := line
  rw [injective_iff_map_eq_zero]
  intro q hq
  let Q : DSpace (d+1) := ⟨q.val * form u, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul ..).trans (Nat.add_le_add (deg_mem q) (form_degree u)))⟩
  have eq : Q = 0 := by
    apply inj
    rw [map_zero]
    funext z
    change valAt z.val (q.val * form u) = 0
    rw [map_mul,mul_eq_zero]
    by_cases h : z.val ∈ lineSet X u
    · exact Or.inr ((form_through _ _).mpr (mem_filter.mp h).2)
    exact Or.inl (congrFun hq ⟨z,mem_sdiff.mpr ⟨z.property,h⟩⟩)
  have zero : q.val * form u = 0 := congrArg Subtype.val eq
  exact Subtype.ext ((mul_eq_zero.mp zero).resolve_right (form_ne_zero proper_u))

theorem tight_core (inj : Function.Injective (samples Y d))
    (count : Y.card = finrank ℝ (DSpace d) + 1)
    (sub : Y ⊆ X) (pX : p ∈ X) (py : p ∉ Y)
    (miss : ∀ q : DSpace (d+1), q ∈ I Y (d+1) → valAt p q.val = 0) :
    ∃ H, IsLine X H ∧ p ∈ H ∧ d+2 ≤ (Y ∩ H).card := by
  obtain ⟨z,hz,onto⟩ := erase_poised inj count
  let u : Equation := (p.2-z.2,z.1-p.1,p.1*z.2-z.1*p.2)
  have good : proper u := by
    unfold proper u
    by_contra! h
    exact py ((Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1) : p = z).symm ▸ hz)
  have left : through u p := by unfold through u; ring
  have right : through u z := by unfold through u; ring
  let H := lineSet X u
  refine ⟨H,⟨u,good,rfl⟩,mem_filter.mpr ⟨pX,left⟩,?_⟩
  by_contra! small
  let E := Y ∩ H
  have sep (y) (hy : y ∈ E) : ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt y L = 0 ∧
      valAt p L ≠ 0 := line_separates_two (fun e => py (e ▸ (mem_inter.mp hy).1))
  choose! L hL using sep
  let G := ∏ y ∈ E, L y
  have dg : G.totalDegree ≤ d+1 := by
    have s := sum_le_sum (s := E) (fun y hy => (hL y hy).1)
    rw [sum_const,smul_eq_mul,mul_one] at s
    exact (totalDegree_finsetProd E L).trans (s.trans (Nat.le_of_lt_succ small))
  have nG : valAt p G ≠ 0 := by
    unfold G
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun y hy => (hL y hy).2.2
  have zero (y) (hy : y ∈ E) : valAt y G = 0 := by
    unfold G
    rw [map_prod]
    exact prod_eq_zero hy (hL y hy).2.1
  obtain ⟨q,hq⟩ := onto (fun y => valAt y.val G / valAt y.val (form u))
  let F : DSpace (d+1) := ⟨G - q.val * form u, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_sub ..).trans (max_le dg
      ((totalDegree_mul ..).trans (Nat.add_le_add (deg_mem q) (form_degree u)))))⟩
  have all : F ∈ I Y (d+1) := by
    apply mem_I.mpr
    intro y hy
    change valAt y (G - q.val * form u) = 0
    rw [map_sub,map_mul,sub_eq_zero]
    by_cases h : through u y
    · rw [(form_through _ _).mpr h,mul_zero]
      exact zero y (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨sub hy,h⟩⟩)
    have ne : y ≠ z := fun e => h (e.symm ▸ right)
    have nz := mt (form_through u y).mp h
    have v : valAt y q.val = valAt y G / valAt y (form u) :=
      congrFun hq ⟨y,mem_erase.mpr ⟨ne,hy⟩⟩
    rw [v,div_mul_cancel₀ _ nz]
  have bad := miss F all
  change valAt p (G - q.val * form u) = 0 at bad
  rw [map_sub,map_mul,(form_through _ _).mpr left,mul_zero,sub_zero] at bad
  exact nG bad

theorem tight_line_general (inj : Function.Injective (samples Z (d+1)))
    (count : Z.card = finrank ℝ (DSpace d) + (d+2)) (sub : Z ⊆ X) (line : IsLine X f)
    (meet : (Z ∩ f).card = d+1) (pX : p ∈ X) (pz : p ∉ Z)
    (miss : ∀ q : DSpace (d+1), q ∈ I (Z \ f) (d+1) → valAt p q.val = 0) :
    ∃ H, IsLine X H ∧ p ∈ H ∧ (Z ∩ H).card = d+2 ∧ Disjoint (Z ∩ H) f := by
  have sz := card_sdiff_add_card_inter Z f
  obtain ⟨H,hl,hp,big⟩ := tight_core (restrict_away inj line) (by omega)
    (sdiff_subset.trans sub) pX (fun h => pz (mem_sdiff.mp h).1) miss
  have cap := LinearMap.finrank_le_finrank_of_injective (restrict_away inj hl)
  rw [Module.finrank_pi,Fintype.card_coe] at cap
  have h := card_sdiff_add_card_inter Z H
  have eq : (Z \ f) ∩ H = (Z ∩ H) \ f := by
    ext
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [eq] at big
  have m := card_sdiff_add_card_inter (Z ∩ H) f
  exact ⟨H,hl,hp,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

theorem tight_line (inj : Function.Injective (samples Z 3))
    (count : Z.card = 10) (sub : Z ⊆ X) (line : IsLine X f)
    (meet : (Z ∩ f).card = 3) (pX : p ∈ X) (pz : p ∉ Z) (_pf : p ∉ f)
    (miss : ∀ q : DSpace 3, q ∈ I (Z \ f) 3 → valAt p q.val = 0) :
    ∃ H, IsLine X H ∧ p ∈ H ∧ (Z ∩ H).card = 4 ∧ Disjoint (Z ∩ H) f :=
  tight_line_general (d := 2) inj (by rw [dim_space]; exact count) sub line meet pX pz miss

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-!
# Tight rank for a line carrying two residual nodes

Two common zeros off the residual set force a linear syzygy between
the two fundamental cubics. The common conic contains seven of the eight
remaining nodes, and contains every common zero outside the original set.

The linear syzygy argument adapts W24LTen. The elementary lemmas on linear
forms follow the rank argument for the original degree-seven problem.
-/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X Z a b c d e Y : Finset Point} {p q : Point}

theorem tight_degree_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem tight_linear_form {p : Curve} (hp : p.totalDegree ≤ 1) : ∃ u, p = form u := by
  let g : Equation →ₗ[ℝ] DSpace 1 :=
    { toFun := fun u => ⟨form u,(mem_restrictTotalDegree _ _ _).mpr (form_degree u)⟩
      map_add' := fun u v => Subtype.ext (by simp [form]; ring)
      map_smul' := fun a v => Subtype.ext (by simp [form,smul_eq_C_mul]; ring) }
  have inj : Function.Injective g := by
    intro u v e
    have q (z : Point) : valAt z (form u) = valAt z (form v) :=
      congrArg (fun w : DSpace 1 => valAt z w.val) e
    have a := q (0,0)
    have b := q (1,0)
    have d := q (0,1)
    simp [form,valAt] at a b d
    ext <;> linarith
  have dim : finrank ℝ Equation = finrank ℝ (DSpace 1) := by rw [dim_space]; simp
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  exact ⟨u,(congrArg Subtype.val hu).symm⟩
theorem tight_cubic_relation {P Q : Curve} (np : P ≠ 0) (nq : Q ≠ 0)
    (dp : P.totalDegree ≤ 3) (dq : Q.totalDegree ≤ 3)
    (vp : ∀ y ∈ Z, valAt y P = 0) (vq : ∀ y ∈ Z, valAt y Q = 0)
    (rk : finrank ℝ (I Z 4) ≤ 5) :
    ∃ a b : Curve, a ≠ 0 ∧ b ≠ 0 ∧ a.totalDegree ≤ 1 ∧ b.totalDegree ≤ 1 ∧
      P * a = Q * b := by
  let m : DSpace 1 × DSpace 1 →ₗ[ℝ] Curve :=
    (mulBy P 1).comp (LinearMap.fst ..) - (mulBy Q 1).comp (LinearMap.snd ..)
  let f : DSpace 1 × DSpace 1 →ₗ[ℝ] ↥(I Z 4) :=
    LinearMap.codRestrict _ (m.codRestrict (DSpace 4) fun w =>
      (mem_restrictTotalDegree _ _ _).mpr (show (P * w.1.val - Q * w.2.val).totalDegree ≤ 4 from
        (totalDegree_sub _ _).trans (max_le
          ((totalDegree_mul _ _).trans (Nat.add_le_add dp (deg_mem w.1)))
          ((totalDegree_mul _ _).trans (Nat.add_le_add dq (deg_mem w.2)))))) (fun w =>
        mem_I.mpr fun y hy => by
          change valAt y (P * w.1.val - Q * w.2.val) = 0
          rw [map_sub,map_mul,map_mul,vp y hy,vq y hy,zero_mul,zero_mul,sub_zero])
  have ni : ¬ Function.Injective f := by
    intro inj
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod,dim_space] at dim
    omega
  rw [injective_iff_map_eq_zero f] at ni
  push Not at ni
  obtain ⟨w,hw,nw⟩ := ni
  have rel : P * w.1.val - Q * w.2.val = 0 :=
    congrArg (fun z : ↥(I Z 4) => z.val.val) hw
  rw [sub_eq_zero] at rel
  refine ⟨w.1.val,w.2.val,?_,?_,deg_mem w.1,deg_mem w.2,rel⟩
  · intro z
    rw [z,mul_zero] at rel
    exact nw (Prod.ext (Subtype.ext z) (Subtype.ext ((mul_eq_zero.mp rel.symm).resolve_left nq)))
  · intro z
    rw [z,mul_zero] at rel
    exact nw (Prod.ext (Subtype.ext ((mul_eq_zero.mp rel).resolve_left np)) (Subtype.ext z))

theorem tight_conic_base {P Q a b : Curve} {x : Point}
    (nq : Q ≠ 0) (dq : Q.totalDegree = 3)
    (px : valAt x P ≠ 0) (qx : valAt x Q = 0)
    (na : a ≠ 0) (da : a.totalDegree ≤ 1) (db : b.totalDegree ≤ 1)
    (rel : P * a = Q * b) (vp : ∀ y ∈ Z, valAt y P = 0)
    (vq : ∀ y ∈ Z, valAt y Q = 0) :
    ∃ H : Curve, H ≠ 0 ∧ H.totalDegree = 2 ∧
      (Z.filter fun y => valAt y H ≠ 0).card ≤ 1 := by
  have ax : valAt x a = 0 := by
    have h := congrArg (valAt x) rel
    rw [map_mul,map_mul,qx,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left px
  have da1 : a.totalDegree = 1 := by
    by_contra notOne
    have c := (totalDegree_eq_zero_iff_eq_C (p := a)).mp (by omega)
    have z : coeff 0 a = 0 := by
      rw [c] at ax
      simpa [valAt] using ax
    exact na (by rw [c,z,map_zero])
  have nodiv : ¬ a ∣ b := by
    rintro ⟨k,hk⟩
    have eq : P = Q*k := by
      apply mul_right_cancel₀ na
      rw [rel,hk,mul_assoc,mul_comm k a]
    exact px (by rw [eq,map_mul,qx,zero_mul])
  obtain ⟨H,hq⟩ := ((tight_degree_prime da1).dvd_mul.mp
    (show a ∣ Q * b by rw [← rel]; exact dvd_mul_left ..)).resolve_right nodiv
  have nh : H ≠ 0 := fun z => nq (by rw [hq,z,mul_zero])
  have hp : P = b*H := by
    apply mul_right_cancel₀ na
    rw [rel,hq]
    ring
  have dh : H.totalDegree = 2 := by
    rw [hq,totalDegree_mul_of_isDomain na nh,da1] at dq
    omega
  obtain ⟨u,hu⟩ := tight_linear_form da
  obtain ⟨v,hv⟩ := tight_linear_form db
  have properU : proper u := by
    by_contra bad
    obtain ⟨ha,hb⟩ := not_or.mp bad
    have hu1 := not_not.mp ha
    have hu2 := not_not.mp hb
    rw [hu] at ax
    have hu3 := (form_through u x).mp ax
    simp [through,hu1,hu2] at hu3
    exact na (by rw [hu]; simp [form,hu1,hu2,hu3])
  have both (y) (hy : y ∈ Z.filter fun z => valAt z H ≠ 0) :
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

theorem Frame.quartic_sep (g : Frame X a b c d Z) (sub : Y ⊆ Z)
    (pc : p ∈ c) (qc : q ∈ c) (ne : p ≠ q) :
    CanSep 4 (insert p (insert q Y)) p := by
  obtain ⟨L,deg,Lq,Lp⟩ := line_separates_two ne.symm
  obtain ⟨u,ok⟩ := eqs_exist X
  let C := form (u c)
  have nz (y) (hy : y ∈ Z) : valAt y C ≠ 0 := by
    have yX : y ∈ X := by rw [g.residual] at hy; exact (mem_sdiff.mp hy).1
    exact fun h => (g.outside ((ok.mem g.lc yX).mp h)).2.2.2.2 hy
  have surj : Function.Surjective (samples Z 3) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp g.unique
    rw [dim_space,Module.finrank_pi,Fintype.card_coe,g.ten]
  obtain ⟨K,hk⟩ := surj (fun y => valAt y.val L / valAt y.val C)
  have atc (x) (hx : x ∈ c) : valAt x C = 0 := (ok.mem g.lc (g.lc.sub hx)).mpr hx
  refine ⟨L - K.val * C, (totalDegree_sub ..).trans (max_le (by omega)
    ((totalDegree_mul ..).trans (Nat.add_le_add (deg_mem K) (form_degree _)))),
    by rw [map_sub,map_mul,atc _ pc,mul_zero,sub_zero]; exact Lp,?_⟩
  intro y hy ny
  rw [map_sub,map_mul,sub_eq_zero]
  rcases mem_insert.mp ((mem_insert.mp hy).resolve_left ny) with rfl | hy
  · rw [Lq,atc _ qc,mul_zero]
  have eq : valAt y K.val = valAt y L / valAt y C := congrFun hk ⟨y,sub hy⟩
  rw [eq,div_mul_cancel₀ _ (nz y (sub hy))]

theorem Frame.quartic_rank (g : Frame X a b c d Z) (sub : Y ⊆ Z) (eight : Y.card = 8)
    (pc : p ∈ c) (qc : q ∈ c) (ne : p ≠ q) :
    finrank ℝ (I (insert p (insert q Y)) 4) ≤ 5 := by
  let V := insert p (insert q Y)
  have surj : Function.Surjective (samples V 4) := by
    intro v
    apply interpolate_users
    intro y _
    rcases mem_insert.mp y.property with ep|h
    · rw [ep]
      exact g.quartic_sep sub pc qc ne
    rcases mem_insert.mp h with eq|h
    · rw [eq]
      unfold V
      rw [insert_comm]
      exact g.quartic_sep sub qc pc ne.symm
    obtain ⟨K,nz,van⟩ := g.basis (sub h)
    obtain ⟨u,ok⟩ := eqs_exist X
    have yX : y.val ∈ X := by
      have hy := sub h
      rw [g.residual] at hy
      exact (mem_sdiff.mp hy).1
    refine ⟨K.val * form (u c), (totalDegree_mul ..).trans (Nat.add_le_add (deg_mem K) (form_degree _)),?_,?_⟩
    · rw [map_mul]
      exact mul_ne_zero nz fun a => (g.outside ((ok.mem g.lc yX).mp a)).2.2.2.2 (sub h)
    intro x hx xy
    rw [map_mul,mul_eq_zero]
    simp only [V,mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact Or.inr ((ok.mem g.lc (g.lc.sub pc)).mpr pc)
    · exact Or.inr ((ok.mem g.lc (g.lc.sub qc)).mpr qc)
    exact Or.inl (van x (sub hx) xy)
  have sz : V.card = 10 := by
    have outside (x) (hx : x ∈ c) : x ∉ Y := fun m => (g.outside hx).2.2.2.2 (sub m)
    have miss : p ∉ insert q Y := by simp [ne,outside p pc]
    rw [show V = insert p (insert q Y) from rfl,card_insert_of_notMem miss,
      card_insert_of_notMem (outside q qc),eight]
  have rank := (samples V 4).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi,Fintype.card_coe,sz,dim_space] at rank
  change finrank ℝ (LinearMap.ker (samples V 4)) ≤ 5
  omega

theorem Frame.tight_conic (g : Frame X a b c d Z) (line : IsLine X e)
    (meet : (Z ∩ e).card = 2) (pc : p ∈ c) (qc : q ∈ c) (ne : p ≠ q)
    (pm : ∀ G : DSpace 3, G ∈ I (Z \ e) 3 → valAt p G.val = 0)
    (qm : ∀ G : DSpace 3, G ∈ I (Z \ e) 3 → valAt q G.val = 0) :
    ∃ H : Curve, H ≠ 0 ∧ H.totalDegree = 2 ∧ ∃ r ∈ Z \ e, valAt r H ≠ 0 ∧
      (∀ t ∈ Z \ e, t ≠ r → valAt t H = 0) ∧
      ∀ t, t ∉ Z → (∀ G : DSpace 3, G ∈ I (Z \ e) 3 → valAt t G.val = 0) →
        valAt t H = 0 := by
  let U := Z \ e
  have sub : U ⊆ Z := sdiff_subset
  have eight : U.card = 8 := by
    have r := card_sdiff_add_card_inter Z e
    rw [meet,g.ten] at r
    unfold U
    omega
  let V := insert p (insert q U)
  have rank : finrank ℝ (I V 4) ≤ 5 := g.quartic_rank sub eight pc qc ne
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (Z ∩ e).card by omega)
  obtain ⟨P,nx,offx⟩ := g.basis (mem_inter.mp hx).1
  obtain ⟨Q,ny,offy⟩ := g.basis (mem_inter.mp hy).1
  have vanish {z : Point} (hz : z ∈ Z ∩ e) {F : DSpace 3}
      (off : ∀ t ∈ Z, t ≠ z → valAt t F.val = 0) : ∀ t ∈ V, valAt t F.val = 0 := by
    have zU : F ∈ I U 3 := mem_I.mpr fun t ht => off t (sub ht)
      (fun eq => (mem_sdiff.mp ht).2 (eq.symm ▸ (mem_inter.mp hz).2))
    intro t ht
    simp only [V,mem_insert] at ht
    rcases ht with rfl|rfl|ht
    · exact pm F zU
    · exact qm F zU
    exact mem_I.mp zU t ht
  have nP : P.val ≠ 0 := fun z => nx (by rw [z,map_zero])
  have nQ : Q.val ≠ 0 := fun z => ny (by rw [z,map_zero])
  have vP := vanish hx offx
  have vQ := vanish hy offy
  have inj : Function.Injective (samples U 2) := restrict_away (d:=2) g.unique line
  have nonzero (F : Curve) (nz : F ≠ 0) (small : F.totalDegree ≤ 2) :
      ∃ t ∈ U, valAt t F ≠ 0 := by
    by_contra! noth
    let G : DSpace 2 := ⟨F,(mem_restrictTotalDegree _ _ _).mpr small⟩
    have eq : G = 0 := by
      apply inj
      rw [map_zero]
      exact funext fun t => noth t.val t.property
    exact nz (congrArg Subtype.val eq)
  have dq : Q.val.totalDegree = 3 := by
    have dQ := deg_mem Q
    by_contra wrong
    obtain ⟨t,ht,n⟩ := nonzero Q.val nQ (by omega)
    exact n (vQ t (mem_insert_of_mem (mem_insert_of_mem ht)))
  obtain ⟨A,B,nA,_,dA,dB,rel⟩ := tight_cubic_relation nP nQ (deg_mem P) dq.le vP vQ rank
  obtain ⟨H,nH,dH,one⟩ := tight_conic_base nQ dq nx (offy x (mem_inter.mp hx).1 xy)
    nA dA dB rel vP vQ
  obtain ⟨r,hr,nr⟩ := nonzero H nH dH.le
  have zero (t) (ht : t ∈ U) (tr : t ≠ r) : valAt t H = 0 := by
    by_contra bad
    exact tr (card_le_one.mp one t (mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem ht),bad⟩)
      r (mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hr),nr⟩))
  refine ⟨H,nH,dH,r,hr,nr,zero,?_⟩
  intro t nt h
  obtain ⟨L,dl,lr,lt⟩ := line_separates_two (show r ≠ t from fun eq => nt (eq ▸ sub hr))
  let G : DSpace 3 := ⟨H * L,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul ..).trans (Nat.add_le_add dH.le dl))⟩
  have mem : G ∈ I U 3 := by
    apply mem_I.mpr
    intro u hu
    change valAt u (H * L) = 0
    rw [map_mul,mul_eq_zero]
    by_cases ur : u = r
    · exact Or.inr (ur.symm ▸ lr)
    exact Or.inl (zero u hu ur)
  have v : valAt t (H * L) = 0 := h G mem
  rw [map_mul] at v
  exact (mul_eq_zero.mp v).resolve_right lt

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-! A common conic splits because adjoining five factors gives a GC separator. -/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X Z a b c d e : Finset Point}

theorem tight_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
    (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
    (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
  have nz : valAt x F ≠ 0 := by
    intro hx
    apply hn
    apply vanishing_zero h F hf
    intro y hy
    by_cases e : y = x
    · subst y; exact hx
    exact zf y hy e
  let c := valAt x P / valAt x F
  refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
  · refine (totalDegree_sub ..).trans (max_le hp ?_)
    exact (totalDegree_mul ..).trans (by simpa using hf)
  · intro y hy
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases e : y = x
    · subst y
      rw [mul_comm]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    rw [zp y hy e, zf y hy e, zero_mul, sub_self]

theorem tight_pick_div {H : Curve} (nh : H ≠ 0) (deg : H.totalDegree = 2)
    (L : Fin 7 → Equation) (good : ∀ i, proper (L i)) (T : Finset (Fin 7))
    (dv : H ∣ ∏ i ∈ T, form (L i)) : ∃ i, form (L i) ∣ H := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty] at dv
    obtain ⟨A,ha⟩ := dv
    have an : A ≠ 0 := fun e => one_ne_zero (by rw [ha,e,mul_zero])
    have dd := congrArg MvPolynomial.totalDegree ha
    rw [totalDegree_one,totalDegree_mul_of_isDomain nh an,deg] at dd
    omega
  | @insert i T h ih =>
    rw [prod_insert h] at dv
    obtain ⟨A,ha⟩ := dv
    have pr := tight_degree_prime (form_deg (good i))
    rcases pr.dvd_mul.mp (show form (L i) ∣ H * A by
      rw [←ha]; exact dvd_mul_right ..) with hi|hi
    · exact ⟨i,hi⟩
    obtain ⟨K,hk⟩ := hi
    apply ih
    refine ⟨K, mul_left_cancel₀ pr.ne_zero ?_⟩
    rw [ha,hk]
    ring

theorem Frame.tight_split (g : Frame X a b c d Z) (line : IsLine X e)
    {H : Curve} (nh : H ≠ 0) (deg : H.totalDegree = 2)
    {r : Point} (hr : r ∈ Z \ e) (van : ∀ t ∈ Z \ e, t ≠ r → valAt t H = 0) :
    ∃ h j, IsLine X h ∧ IsLine X j ∧ ∀ y ∈ X, (valAt y H = 0 ↔ y ∈ h ∪ j) := by
  obtain ⟨u,ok⟩ := eqs_exist X
  let F := form (u a) * form (u b) * form (u c) * form (u d) * form (u e) * H
  have nF : F ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (form_ne_zero (ok _ g.la).1) (form_ne_zero (ok _ g.lb).1))
    (form_ne_zero (ok _ g.lc).1)) (form_ne_zero (ok _ g.ld).1)) (form_ne_zero (ok _ line).1)) nh
  have dF : F.totalDegree ≤ 7 := by
    unfold F
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add
        ((totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_mul ..).trans (Nat.add_le_add
            ((totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _)))
              (form_degree _))) (form_degree _))) (form_degree _))) deg.le)
  have zF (y) (hy : y ∈ X) (ne : y ≠ r) : valAt y F = 0 := by
    simp only [F,map_mul,mul_eq_zero,ok.mem g.la hy,ok.mem g.lb hy,ok.mem g.lc hy,
      ok.mem g.ld hy,ok.mem line hy]
    by_cases k : y ∈ ((a ∪ b) ∪ (c ∪ d)) ∪ e
    · simp only [mem_union] at k
      tauto
    right
    apply van _ _ ne
    rw [g.residual]
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, fun h => k (mem_union_left _ h)⟩,
      fun h => k (mem_union_right _ h)⟩
  have rZ := (mem_sdiff.mp hr).1
  rw [g.residual] at rZ
  obtain ⟨L,good,cov⟩ := g.gc.2 r (mem_sdiff.mp rZ).1
  let P := ∏ i : Fin 7, form (L i)
  have dP : P.totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have zP (y) (hy : y ∈ X) (ne : y ≠ r) : valAt y P = 0 := by
    obtain ⟨i,hi⟩ := (cov y hy).mpr ne
    unfold P
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
  have dv : H ∣ P := (show H ∣ F from dvd_mul_left ..).trans
    (tight_separator_multiple g.gc dP dF nF zP zF)
  obtain ⟨i,K,hk⟩ := tight_pick_div nh deg L good univ dv
  have nk : K ≠ 0 := fun z => nh (by rw [hk,z,mul_zero])
  rw [hk,totalDegree_mul_of_isDomain (form_ne_zero (good i)) nk,form_deg (good i)] at deg
  obtain ⟨v,hv⟩ := tight_linear_form (show K.totalDegree ≤ 1 by omega)
  have pv : proper v := by
    by_contra n
    simp only [proper,not_or,not_not] at n
    simp [hv,form,n.1,n.2] at deg
  refine ⟨_,_,⟨_,good i,rfl⟩,⟨_,pv,rfl⟩,?_⟩
  intro y hy
  simp [hk,hv,map_mul,form_through,lineSet,hy]

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z H : Finset Point} {r : Point}

theorem frame_deg {n : ℕ} (inj : Function.Injective (samples Z (n+1)))
    {Q : DSpace (n+1)} (nz : valAt r Q.val ≠ 0)
    (van : ∀ t ∈ Z, t ≠ r → valAt t Q.val = 0) : Q.val.totalDegree = n+1 := by
  have bd := deg_mem Q
  by_contra wrong
  have lo : Q.val.totalDegree ≤ n := by omega
  let u : Equation := (1,0,-r.1)
  have vu : valAt r (form u) = 0 := (form_through _ _).mpr (by simp [through,u])
  have nd : form u ≠ 0 := form_ne_zero (Or.inl one_ne_zero)
  let R : DSpace (n+1) := ⟨Q.val * form u, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul _ _).trans (Nat.add_le_add lo (form_degree u)))⟩
  have zero : R = 0 := by
    apply inj
    rw [map_zero]
    funext p
    change valAt p.val (Q.val * form u) = 0
    rw [map_mul,mul_eq_zero]
    by_cases h : p.val = r
    · exact Or.inr (h.symm ▸ vu)
    exact Or.inl (van _ p.property h)
  exact mul_ne_zero (show Q.val ≠ 0 from fun z => nz (by rw [z,map_zero])) nd
    (congrArg Subtype.val zero)

theorem frame_div {H : Curve} (nh : H ≠ 0) (deg : H.totalDegree = 3)
    (L : Fin 7 → Equation) (good : ∀ i, proper (L i)) (T : Finset (Fin 7))
    (dv : H ∣ ∏ i ∈ T, form (L i)) : ∃ i, form (L i) ∣ H := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty] at dv
    obtain ⟨A,ha⟩ := dv
    have an : A ≠ 0 := fun e => one_ne_zero (by rw [ha,e,mul_zero])
    have dd := congrArg MvPolynomial.totalDegree ha
    rw [totalDegree_one,totalDegree_mul_of_isDomain nh an,deg] at dd
    omega
  | @insert i T h ih =>
    rw [prod_insert h] at dv
    obtain ⟨A,ha⟩ := dv
    have pr := tight_degree_prime (form_deg (good i))
    rcases pr.dvd_mul.mp (show form (L i) ∣ H * A by
      rw [←ha]; exact dvd_mul_right ..) with hi|hi
    · exact ⟨i,hi⟩
    obtain ⟨K,hk⟩ := hi
    apply ih
    refine ⟨K, mul_left_cancel₀ pr.ne_zero ?_⟩
    rw [ha,hk]
    ring

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-! The residual rank bound at equality forces a pair of lines through missed users. -/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X Z a b c d e h j : Finset Point} {S : Point → Finset (Finset Point)}

theorem Frame.tight_cap (g : Frame X a b c d Z) (line : IsLine X h) :
    (Z ∩ h).card ≤ 4 := by
  have cap := LinearMap.finrank_le_finrank_of_injective (restrict_away (d := 2) g.unique line)
  rw [Module.finrank_pi,Fintype.card_coe,dim_space] at cap
  have := card_sdiff_add_card_inter Z h
  have := g.ten
  omega

theorem Frame.tight_overlap (g : Frame X a b c d Z) (line : IsLine X h)
    (pos : 0 < (Z ∩ h).card) : (c ∩ h).card ≤ 1 := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨zz,zh⟩ := mem_inter.mp hz
  exact g.lc.overlap line (fun eq => (g.outside (eq.symm ▸ zh)).2.2.2.2 zz)

theorem Frame.tight_misses (g : Frame X a b c d Z) (line : IsLine X e)
    (meet : (Z ∩ e).card = 2) (uc : (Users c S e).card = 3) :
    ∃ p ∈ c, p ∉ e ∧ p ∉ Users c S e ∧ ∃ q ∈ c, q ∉ e ∧ q ∉ Users c S e ∧ p ≠ q := by
  let T := c \ (e ∪ Users c S e)
  have big : 1 < T.card := by
    have bd := g.tight_overlap line (by omega)
    have ub := card_le_card (show c ∩ Users c S e ⊆ Users c S e from inter_subset_right)
    have cnt := card_sdiff_add_card_inter c (e ∪ Users c S e)
    rw [inter_union_distrib_left] at cnt
    have := card_union_le (c ∩ e) (c ∩ Users c S e)
    have := g.nc
    unfold T
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (T.erase p).card by
    have := card_erase_add_one hp
    omega)
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  simp only [T,mem_sdiff,mem_union,not_or] at hp hq
  exact ⟨p,hp.1,hp.2.1,hp.2.2,q,hq.1,hq.2.1,hq.2.2,ne.symm⟩

def TightPair (X c Z e h j : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  IsLine X h ∧ IsLine X j ∧ (Z ∩ h).card = 4 ∧ Disjoint (Z ∩ h) e ∧
  (((Z \ e) ∩ j) \ h).card = 3 ∧
  (∃ p ∈ c, p ∈ h ∧ p ∉ Users c S e ∧ p ∉ e) ∧
  (∃ q ∈ c, q ∈ j ∧ q ∉ h ∧ q ∉ Users c S e ∧ q ∉ e)

theorem Frame.tight_ordered (g : Frame X a b c d Z) (lh : IsLine X h) (lj : IsLine X j)
    (seven : ((Z \ e) ∩ (h ∪ j)).card = 7) (four : ((Z \ e) ∩ h).card = 4)
    {p q : Point} (pc : p ∈ c) (pe : p ∉ e) (pu : p ∉ Users c S e)
    (qc : q ∈ c) (qe : q ∉ e) (qu : q ∉ Users c S e) (ne : p ≠ q)
    (ph : p ∈ h ∪ j) (qh : q ∈ h ∪ j) :
    TightPair X c Z e h j S := by
  have inside (s : Finset Point) : (Z \ e) ∩ s ⊆ Z ∩ s :=
    inter_subset_inter sdiff_subset (Subset.refl _)
  have eq := eq_of_subset_of_card_le (inside h) ((g.tight_cap lh).trans_eq four.symm)
  have cnt := card_sdiff_add_card_inter ((Z \ e) ∩ (h ∪ j)) h
  have sub : ((Z \ e) ∩ (h ∪ j)) \ h = ((Z \ e) ∩ j) \ h := by
    ext z
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  have inter : ((Z \ e) ∩ (h ∪ j)) ∩ h = (Z \ e) ∩ h := by
    ext z
    simp only [mem_union,mem_inter]
    tauto
  rw [sub,inter,four,seven] at cnt
  have three : (((Z \ e) ∩ j) \ h).card = 3 := by omega
  have nz : 0 < (Z ∩ j).card := by
    have := card_le_card ((show ((Z \ e) ∩ j) \ h ⊆ (Z \ e) ∩ j from sdiff_subset).trans (inside j))
    omega
  have mh := g.tight_overlap lh (by rw [←eq,four];decide)
  have mj := g.tight_overlap lj nz
  have gap : Disjoint (Z ∩ h) e := by
    rw [← eq]
    exact disjoint_left.mpr fun z hz => (mem_sdiff.mp (mem_inter.mp hz).1).2
  refine ⟨lh,lj,eq ▸ four,gap,three,?_⟩
  have noH (p' : p ∈ h) (q' : q ∈ h) : False :=
    ne (card_le_one.mp mh p (mem_inter.mpr ⟨pc,p'⟩) q (mem_inter.mpr ⟨qc,q'⟩))
  have noJ (p' : p ∈ j) (q' : q ∈ j) : False :=
    ne (card_le_one.mp mj p (mem_inter.mpr ⟨pc,p'⟩) q (mem_inter.mpr ⟨qc,q'⟩))
  rcases mem_union.mp ph with h1|j1
  · exact ⟨⟨p,pc,h1,pu,pe⟩, q,qc,(mem_union.mp qh).resolve_left (noH h1),noH h1,qu,qe⟩
  have h2 := (mem_union.mp qh).resolve_right (noJ j1)
  exact ⟨⟨q,qc,h2,qu,qe⟩,p,pc,j1,fun h1 => noH h1 h2,pu,pe⟩

theorem Frame.tight_pair (g : Frame X a b c d Z) (v : Fits X a b c d S) (line : IsLine X e)
    (meet : (Z ∩ e).card = 2) (uc : (Users c S e).card = 3) :
    ∃ h j, TightPair X c Z e h j S := by
  obtain ⟨p,pc,pe,pu,q,qc,qe,qu,ne⟩ := g.tight_misses line meet uc
  have van := (g.user_bound v e).2 (by omega)
  have pm : ∀ G : DSpace 3, G ∈ I (Z \ e) 3 → valAt p G.val = 0 :=
    fun G hG => van G hG p pc pe pu
  have qm : ∀ G : DSpace 3, G ∈ I (Z \ e) 3 → valAt q G.val = 0 :=
    fun G hG => van G hG q qc qe qu
  obtain ⟨H,nh,deg,r,hr,nr,zH,miss⟩ := g.tight_conic line meet pc qc ne pm qm
  obtain ⟨h,j,lh,lj,hj⟩ := g.tight_split line nh deg hr zH
  have ph := (hj p (g.lc.sub pc)).mp (miss p (g.outside pc).2.2.2.2 pm)
  have qh := (hj q (g.lc.sub qc)).mp (miss q (g.outside qc).2.2.2.2 qm)
  have eq : (Z \ e) ∩ (h ∪ j) = (Z \ e).erase r := by
    ext y
    by_cases hy : y ∈ Z \ e
    · have yz := (mem_sdiff.mp hy).1
      rw [g.residual] at yz
      rw [mem_inter,mem_erase,←hj y (mem_sdiff.mp yz).1]
      exact ⟨fun t => ⟨fun eq => nr (eq ▸ t.2),hy⟩,fun t => ⟨hy,zH y hy t.1⟩⟩
    simp [hy]
  have seven : ((Z \ e) ∩ (h ∪ j)).card = 7 := by
    rw [eq,card_erase_of_mem hr]
    have := card_sdiff_add_card_inter Z e
    have := g.ten
    omega
  by_cases four : ((Z \ e) ∩ h).card = 4
  · exact ⟨h,j,g.tight_ordered lh lj seven four pc pe pu qc qe qu ne ph qh⟩
  have other : ((Z \ e) ∩ j).card = 4 := by
    rw [inter_union_distrib_left] at seven
    have := card_union_le ((Z \ e) ∩ h) ((Z \ e) ∩ j)
    have cap (s : Finset Point) (ls : IsLine X s) : ((Z \ e) ∩ s).card ≤ 4 :=
      (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans (g.tight_cap ls)
    have := cap h lh
    have := cap j lj
    omega
  rw [union_comm h j] at seven ph qh
  exact ⟨j,h,g.tight_ordered lj lh seven other pc pe pu qc qe qu ne ph qh⟩

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H : Finset Point} {S : Point → Finset (Finset Point)}

theorem mixed_core (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    {x y : Point} (xc : x ∈ c) (yd : y ∈ d) (fx : f ∈ S x) (fy : f ∈ S y) :
    ∃ P : Curve, P.totalDegree ≤ 4 ∧ valAt y P ≠ 0 ∧
    ∀ p ∈ X, p ∉ a → p ∉ b → p ∉ f → p ≠ x → p ≠ y → valAt p P = 0 := by
  obtain ⟨cx,xn,xb,_⟩ := v x xc
  obtain ⟨cy,yn,_,_⟩ := w y yd
  obtain ⟨_,xa,xnb,_,_⟩ := g.outside xc
  obtain ⟨yy,ya,yb,yc,_⟩ := g.swap.outside yd
  obtain ⟨p,pa,pf,_⟩ := unique_hit cx g.la g.na xa xn fx
  obtain ⟨R,dr,hr⟩ := difference g.la g.na cx xa xn fx cy ya yn fy pa pf pf
  have size : 5 < (b \ f).card := by
    have p := g.lb.overlap (cx.2.1 f fx) (fun e => xb (e.symm ▸ fx))
    have c := card_sdiff_add_card_inter b f
    have := g.nb
    omega
  have zb (t) (ht : t ∈ b \ f) : valAt t R = 0 := by
    obtain ⟨tb,tn⟩ := mem_sdiff.mp ht
    have tx := g.lb.sub tb
    exact (hr t tx (disjoint_right.mp g.ab tb)).1
      ((erased cx tx tn).mpr (fun e => xnb (e ▸ tb)))
      ((erased cy tx tn).mpr (fun e => yb (e ▸ tb)))
  obtain ⟨_,P,dp,hp⟩ := peel (n := 4) g.lb sdiff_subset dr size zb
  refine ⟨P,dp,?_,?_⟩
  · intro bad
    have yf : y ∉ f := by
      intro h
      have line : y ∈ (S y).biUnion id := mem_biUnion.mpr ⟨f,fy,h⟩
      rw [cy.2.2] at line
      exact (mem_erase.mp line).1 rfl
    have h := (hr y yy ya).2 ((hp y yy yb).mp bad)
    exact (erased cy yy yf).mp (h.mp ((erased cx yy yf).mpr (fun e => yc (e.symm ▸ xc)))) rfl
  intro t tx ta tb tf neX neY
  exact (hp t tx tb).mpr ((hr t tx ta).1 ((erased cx tx tf).mpr neX)
    ((erased cy tx tf).mpr neY))

/-- A tight residual four-line forces a second exceptional label. -/
theorem missing (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    {x y p : Point} (xc : x ∈ c) (yd : y ∈ d) (fx : f ∈ S x) (fy : f ∈ S y)
    (pc : p ∈ c) (pn : p ∉ Users c S f) (pf : p ∉ f)
    (line : IsLine X H) (ph : p ∈ H) (count : (Z ∩ H).card = 4)
    (gap : Disjoint (Z ∩ H) f) :
    y ∉ H ∧ ∃ q ∈ d, q ∈ H ∧ q ∉ f := by
  obtain ⟨P,dp,ny,zp⟩ := mixed_core g v w xc yd fx fy
  have off (t) (ht : t ∈ Z ∩ H) : valAt t P = 0 := by
    have hz := (mem_inter.mp ht).1
    have tx : t ≠ x := fun e => (g.outside xc).2.2.2.2 (e ▸ hz)
    have ty : t ≠ y := fun e => (g.swap.outside yd).2.2.2.2 (e ▸ hz)
    rw [g.residual] at hz
    have tX := (mem_sdiff.mp hz).1
    have tn := (mem_sdiff.mp hz).2
    exact zp t tX (fun h => tn (mem_union_left _ (mem_union_left _ h)))
      (fun h => tn (mem_union_left _ (mem_union_right _ h))) (disjoint_left.mp gap ht) tx ty
  obtain ⟨pX,pa,pb,pd,pz⟩ := g.outside pc
  have vp := zp p pX pa pb pf (fun e => pn (e.symm ▸ (show x ∈ Users c S f from
    mem_filter.mpr ⟨xc,fx⟩))) (fun e => pd (e.symm ▸ yd))
  have n : p ∉ Z ∩ H := fun h => pz (mem_inter.mp h).1
  have sub : insert p (Z ∩ H) ⊆ H := insert_subset ph inter_subset_right
  obtain ⟨all,Q,dq,hq⟩ := peel (n := 3) line sub dp
    (by rw [card_insert_of_notMem n,count];decide) (by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact vp
      exact off t ht)
  have yh : y ∉ H := fun h => ny (all y h)
  refine ⟨yh,?_⟩
  by_contra! miss
  have size : 3 < ((d \ f).erase y).card := by
    have h := g.ld.overlap ((v x xc).1.2.1 f fx)
      (fun e => (v x xc).2.2.2 (e.symm ▸ fx))
    have s := card_sdiff_add_card_inter d f
    have := g.nd
    by_cases ys : y ∈ d \ f
    · have t' := card_erase_add_one ys; omega
    rw [erase_eq_of_notMem ys]
    omega
  have zero (t) (ht : t ∈ (d \ f).erase y) : valAt t Q = 0 := by
    obtain ⟨ty,ts⟩ := mem_erase.mp ht
    obtain ⟨td,tf⟩ := mem_sdiff.mp ts
    obtain ⟨tX,ta,tb,tc,_⟩ := g.swap.outside td
    exact (hq t tX (fun h => tf (miss t td h))).mpr
      (zp t tX ta tb tf (fun e => tc (e.symm ▸ xc)) ty)
  have z := (peel (n := 2) g.ld ((erase_subset y _).trans sdiff_subset) dq size zero).1
  exact ny ((hq y (g.ld.sub yd) yh).mp (z y yd))

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-! One opposing user transfers both missing labels to the second six. -/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e h j : Finset Point} {S : Point → Finset (Finset Point)}

theorem TightPair.second_missing (pair : TightPair X c Z e h j S)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    {x y : Point} (xc : x ∈ c) (yd : y ∈ d) (fx : e ∈ S x) (fy : e ∈ S y) :
    y ∉ j ∧ ∃ t ∈ d, t ∈ j ∧ t ∉ h ∧ t ∉ e := by
  obtain ⟨lh,lj,count,gap,three,⟨p,pc,ph,pn,pf⟩,q,qc,qj,qh,qn,qf⟩ := pair
  obtain ⟨P,dp,ny,zp⟩ := mixed_core g v w xc yd fx fy
  have off (t) (hz : t ∈ Z) (tf : t ∉ e) : valAt t P = 0 := by
    have tx : t ≠ x := fun eq => (g.outside xc).2.2.2.2 (eq ▸ hz)
    have ty : t ≠ y := fun eq => (g.swap.outside yd).2.2.2.2 (eq ▸ hz)
    rw [g.residual] at hz
    obtain ⟨tX,tn⟩ := mem_sdiff.mp hz
    exact zp t tX (fun h => tn (mem_union_left _ (mem_union_left _ h)))
      (fun h => tn (mem_union_left _ (mem_union_right _ h))) tf tx ty
  have miss (r) (rc : r ∈ c) (rn : r ∉ Users c S e) (rf : r ∉ e) : valAt r P = 0 := by
    obtain ⟨rX,ra,rb,rd,_⟩ := g.outside rc
    exact zp r rX ra rb rf (fun eq => rn (eq.symm ▸ (show x ∈ Users c S e from
      mem_filter.mpr ⟨xc,fx⟩))) (fun eq => rd (eq.symm ▸ yd))
  have n : p ∉ Z ∩ h := fun ht => (g.outside pc).2.2.2.2 (mem_inter.mp ht).1
  have sub : insert p (Z ∩ h) ⊆ h := insert_subset ph inter_subset_right
  obtain ⟨all,Q,dq,hq⟩ := peel (n := 3) lh sub dp
    (by rw [card_insert_of_notMem n,count];decide) (by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact miss _ pc pn pf
      exact off t (mem_inter.mp ht).1 (disjoint_left.mp gap ht))
  have yh : y ∉ h := fun ht => ny (all y ht)
  have nQ : valAt y Q ≠ 0 := mt (hq y (g.ld.sub yd) yh).mp ny
  have m : q ∉ ((Z \ e) ∩ j) \ h := fun ht =>
    (g.outside qc).2.2.2.2 (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp ht).1).1).1
  have sub' : insert q (((Z \ e) ∩ j) \ h) ⊆ j :=
    insert_subset qj (sdiff_subset.trans inter_subset_right)
  obtain ⟨all',R,dr,hr⟩ := peel (n := 2) lj sub' dq
    (by rw [card_insert_of_notMem m,three];decide) (by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact (hq _ (g.lc.sub qc) qh).mpr (miss _ qc qn qf)
      obtain ⟨tj,tn⟩ := mem_sdiff.mp ht
      obtain ⟨tz,tf⟩ := mem_sdiff.mp (mem_inter.mp tj).1
      exact (hq t (lj.sub (mem_inter.mp tj).2) tn).mpr (off _ tz tf))
  have yj : y ∉ j := fun ht => nQ (all' y ht)
  refine ⟨yj,?_⟩
  by_contra! miss'
  have size : 2 < (((d \ e) \ h).erase y).card := by
    have le := g.ld.overlap ((v x xc).1.2.1 e fx)
      (fun eq => (v x xc).2.2.2 (eq.symm ▸ fx))
    have one := g.swap.tight_overlap lh (by rw [count];decide)
    have inter : ((d \ e) ∩ h).card ≤ 1 :=
      (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans one
    have := card_sdiff_add_card_inter d e
    have := card_sdiff_add_card_inter (d \ e) h
    have := g.nd
    by_cases ys : y ∈ (d \ e) \ h
    · have := card_erase_add_one ys; omega
    rw [erase_eq_of_notMem ys]
    omega
  have zero (t) (ht : t ∈ ((d \ e) \ h).erase y) : valAt t R = 0 := by
    obtain ⟨ty,ts⟩ := mem_erase.mp ht
    obtain ⟨te,th⟩ := mem_sdiff.mp ts
    obtain ⟨td,tf⟩ := mem_sdiff.mp te
    obtain ⟨tX,ta,tb,tc,_⟩ := g.swap.outside td
    exact (hr t tX (fun tj => tf (miss' t td tj th))).mpr ((hq t tX th).mpr
      (zp t tX ta tb tf (fun eq => tc (eq.symm ▸ xc)) ty))
  have subD : ((d \ e) \ h).erase y ⊆ d :=
    (erase_subset y _).trans (sdiff_subset.trans sdiff_subset)
  have z := (peel (n := 1) g.ld subD dr size zero).1
  exact nQ ((hr y (g.ld.sub yd) yj).mp (z y yd))

theorem TightPair.mixed (pair : TightPair X c Z e h j S)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (uc : (Users c S e).Nonempty) (ud : (Users d S e).Nonempty) :
    TightPair X d Z e h j S := by
  obtain ⟨x,hx⟩ := uc
  obtain ⟨y,hy⟩ := ud
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨yd,fy⟩ := mem_filter.mp hy
  have saved := pair
  obtain ⟨lh,lj,count,gap,three,⟨p,pc,ph,pn,pf⟩,_⟩ := pair
  obtain ⟨q,qd,qh,qf⟩ := (missing g v w xc yd fx fy pc pn pf lh ph count gap).2
  obtain ⟨r,rd,rj,rh,rf⟩ := (saved.second_missing g v w xc yd fx fy).2
  refine ⟨lh,lj,count,gap,three,⟨q,qd,qh,?_,qf⟩,r,rd,rj,rh,?_,rf⟩
  · intro hu
    exact (missing g v w xc qd fx (mem_filter.mp hu).2 pc pn pf lh ph count gap).1 qh
  intro hu
  exact (saved.second_missing g v w xc rd fx (mem_filter.mp hu).2).1 rj

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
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
theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht

namespace Sparse
theorem propagate {X : Finset Point} {S : Point → Finset (Finset Point)}
    (gc : IsGC 7 X) {Y f : Finset Point} (sub : Y ⊆ X)
    (fc : ∀ x ∈ Y, IsCover X x (S x)) {u : Finset Point → Equation} (hu : Eqs X u)
    (lf : IsLine X f) {y : Point} (hy : y ∈ Y)
    (haveRest : ∀ x ∈ Y, x ≠ y → f ∈ S x)
    (P : Curve) (deg : P.totalDegree ≤ 7) (part : form (u f) ∣ P)
    (nz : valAt y P ≠ 0) (zero : ∀ t ∈ X, t ∉ Y → valAt t P = 0) :
    f ∈ S y := by
  let g := fun x => lp u (S x)
  have values (x) (hx : x ∈ Y) (t) (ht : t ∈ X) :
      valAt t (g x) = 0 ↔ t ≠ x := by
    rw [show g x = lp u (S x) from rfl,hu.zero (fc x hx).2.1 ht,(fc x hx).2.2,mem_erase]
    exact and_iff_left ht
  let a := fun x => valAt x P / valAt x (g x)
  have eq : P = ∑ x ∈ Y, C (a x) * g x := by
    apply sub_eq_zero.mp
    apply vanishing_zero gc
    · refine (totalDegree_sub _ _).trans (max_le deg ?_)
      apply totalDegree_finsetSum_le
      intro x hx
      have d : (g x).totalDegree = 7 :=
        (partner_product (u := u) (D := S x) (fun t ht => (hu _ ((fc x hx).2.1 _ ht)).1)).trans (fc x hx).1
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,d])
    intro t ht
    rw [map_sub,sub_eq_zero,map_sum]
    simp only [map_mul,show ∀ x : ℝ, valAt t (C x) = x from fun x => aeval_C ..]
    by_cases ty : t ∈ Y
    · rw [sum_eq_single_of_mem t ty (fun x hx ne => by rw [(values x hx t ht).mpr ne.symm,mul_zero])]
      exact (div_mul_cancel₀ _ (fun h => (values t ty t ht).mp h rfl)).symm
    rw [zero t ht ty]
    exact (sum_eq_zero (fun x hx => by
      rw [(values x hx t ht).mpr (fun e => ty (e.symm ▸ hx)),mul_zero])).symm
  rw [← add_sum_erase _ _ hy] at eq
  have rest : form (u f) ∣ ∑ x ∈ Y.erase y, C (a x) * g x := by
    apply Finset.dvd_sum
    intro x hx
    apply dvd_mul_of_dvd_right
    exact dvd_prod_of_mem _ (haveRest x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
  have term : form (u f) ∣ C (a y) * g y := by
    rw [eq] at part
    exact (dvd_add_left rest).mp part
  apply hu.dvd (fc y hy).2.1 lf
  refine ((form_prime (hu _ lf).1).dvd_or_dvd term).resolve_left ?_
  intro bad
  have yn : valAt y (g y) ≠ 0 := fun h => (values y hy y (sub hy)).mp h rfl
  have an : a y ≠ 0 := div_ne_zero nz yn
  obtain ⟨z,hz⟩ := bad
  have ne : C (a y) ≠ (0 : Curve) := C_ne_zero.mpr an
  have zn : z ≠ 0 := fun h => ne (hz.trans (by rw [h,mul_zero]))
  have d := congrArg totalDegree hz
  rw [totalDegree_C,totalDegree_mul_of_isDomain (form_ne_zero (hu _ lf).1) zn,
    form_deg (hu _ lf).1] at d
  omega
variable {X a b c d Z f H : Finset Point} {S : Point → Finset (Finset Point)} {p q : Point}
theorem line_through (hp : p ∈ X) (hq : q ∈ X) (ne : p ≠ q) : ∃ M, IsLine X M ∧ p ∈ M ∧ q ∈ M := by
  refine ⟨lineSet X (p.2-q.2,q.1-p.1,p.1*q.2-p.2*q.1),⟨_,?_,rfl⟩,mem_filter.mpr ⟨hp,?_⟩,mem_filter.mpr ⟨hq,?_⟩⟩
  · by_contra n
    simp only [proper,not_or,not_not] at n
    exact ne (Prod.ext (by linarith [n.2]) (by linarith [n.1]))
  · simp only [through]; ring
  · simp only [through]; ring

theorem pair_polynomial {A B : Finset Point} (sub : A ⊆ d) (ld : IsLine X d)
    (sub' : B ⊆ X) (gap : Disjoint d B) (ca : A.card = 3) (cb : B.card = 3)
    (yd : p ∈ d) (ya : p ∉ A) :
    ∃ Q : Curve, Q.totalDegree ≤ 3 ∧ valAt p Q ≠ 0 ∧ ∀ t ∈ A ∪ B, valAt t Q = 0 := by
  let e : ↥A ≃ ↥B := (equivFinOfCardEq ca).trans (equivFinOfCardEq cb).symm
  have pair (a : ↥A) : ∃ M, IsLine X M ∧ a.val ∈ M ∧ (e a).val ∈ M :=
    line_through (ld.sub (sub a.property)) (sub' (e a).property)
      (fun eq => disjoint_left.mp gap (sub a.property) (eq.symm ▸ (e a).property))
  choose M hits using pair
  obtain ⟨u,hu⟩ := eqs_exist X
  let Q := ∏ a : ↥A, form (u (M a))
  refine ⟨Q,?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_sum (f := fun a : ↥A => (form (u (M a))).totalDegree)
      (g := fun _ => 1) (fun a _ => form_degree _)).trans ?_
    simp [ca]
  · unfold Q
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro x _
    obtain ⟨lm,xm,ym⟩ := hits x
    intro hz
    have neq : d ≠ M x := fun eq => disjoint_right.mp gap (e x).property (eq.symm ▸ ym)
    have eq := card_le_one.mp (ld.overlap lm neq) p
      (mem_inter.mpr ⟨yd,(hu.mem lm (ld.sub yd)).mp hz⟩) x.val
      (mem_inter.mpr ⟨sub x.property,xm⟩)
    exact ya (eq.symm ▸ x.property)
  intro t ht
  unfold Q
  rw [map_prod]
  rcases mem_union.mp ht with ha | hb
  · let x : ↥A := ⟨t,ha⟩
    exact prod_eq_zero (mem_univ x)
      ((hu.mem (hits x).1 (ld.sub (sub ha))).mpr (hits x).2.1)
  let x : ↥A := e.symm ⟨t,hb⟩
  have h : (e x).val ∈ M x := (hits x).2.2
  have ex : (e x).val = t := congrArg Subtype.val (e.apply_symm_apply _)
  exact prod_eq_zero (mem_univ x)
    ((hu.mem (hits x).1 (sub' hb)).mpr (ex ▸ h))

def active (c f H : Finset Point) := c \ (f ∪ H)

theorem transfer (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (lf : IsLine X f) (lh : IsLine X H)
    (size : (active d f H).card = 4)
    (res : (Z \ (f ∪ H)).card = 3)
    (full : ∀ x ∈ active c f H, f ∈ S x) :
    ∀ x ∈ active d f H, f ∈ S x := by
  intro y hy
  obtain ⟨yd,yo⟩ := mem_sdiff.mp hy
  obtain ⟨yx,ya,yb,_,_⟩ := g.swap.outside yd
  let A := (active d f H).erase y
  let B := Z \ (f ∪ H)
  have sub : A ⊆ d := (erase_subset y _).trans sdiff_subset
  have bs : B ⊆ X := by unfold B; rw [g.residual]; exact sdiff_subset.trans sdiff_subset
  have gap : Disjoint d B := disjoint_left.mpr fun t ht tb =>
    (g.swap.outside ht).2.2.2.2 (mem_sdiff.mp tb).1
  have ca : A.card = 3 := by unfold A; rw [card_erase_of_mem hy,size]
  obtain ⟨Q,dq,ny,hq⟩ := pair_polynomial sub g.ld bs gap ca res yd (notMem_erase _ _)
  obtain ⟨u,hu⟩ := eqs_exist X
  let R := form (u a) * form (u b) * form (u f) * form (u H)
  let Y := insert y (active c f H)
  have ys : Y ⊆ X := insert_subset yx (sdiff_subset.trans g.lc.sub)
  have cov (x) (hx : x ∈ Y) : IsCover X x (S x) := by
    rcases mem_insert.mp hx with rfl | hx
    · exact (w _ yd).1
    exact (v _ (mem_sdiff.mp hx).1).1
  have test (x) (hx : x ∈ X) : valAt x R = 0 ↔ x ∈ (a ∪ b) ∪ (f ∪ H) := by
    simp only [R,map_mul,mul_eq_zero,hu.mem g.la hx,hu.mem g.lb hx,hu.mem lf hx,
      hu.mem lh hx,mem_union]
    tauto
  apply propagate g.gc ys cov hu lf (mem_insert_self ..)
    (fun x hx ne => full x ((mem_insert.mp hx).resolve_left ne)) (Q * R)
  · have dr : R.totalDegree ≤ 4 := by
      unfold R
      exact (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add
          ((totalDegree_mul _ _).trans (Nat.add_le_add (form_degree _) (form_degree _)))
            (form_degree _))) (form_degree _))
    exact (totalDegree_mul _ _).trans (Nat.add_le_add dq dr)
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · rw [map_mul]
    exact mul_ne_zero ny (fun h => (mem_union.mp ((test y yx).mp h)).elim
      (fun bad => (mem_union.mp bad).elim ya yb) yo)
  intro t ht out
  rw [map_mul,mul_eq_zero,test t ht]
  by_cases h : t ∈ (a ∪ b) ∪ (f ∪ H)
  · exact Or.inr h
  have off : t ∉ f ∪ H := fun hn => h (mem_union_right _ hn)
  apply Or.inl
  apply hq
  by_cases td : t ∈ d
  · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => out (mem_insert.mpr (Or.inl eq)),mem_sdiff.mpr ⟨td,off⟩⟩)
  have tc : t ∉ c := fun hn => out (mem_insert_of_mem (mem_sdiff.mpr ⟨hn,off⟩))
  apply mem_union_right
  apply mem_sdiff.mpr
  refine ⟨?_,off⟩
  rw [g.residual]
  exact mem_sdiff.mpr ⟨ht,fun he => (mem_union.mp he).elim (fun hit => h (mem_union_left _ hit))
    (fun hit => (mem_union.mp hit).elim tc td)⟩
end Sparse
end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H : Finset Point} {S : Point → Finset (Finset Point)}

def Unique7 (X : Finset Point) : Prop :=
  ∀ l m n, IsLine X l → IsLine X m → IsLine X n →
    l.card=7 → m.card=7 → n.card=7 → Disjoint l m → Disjoint l n → m=n

structure Eight (X a b c d Z : Finset Point) (S : Point → Finset (Finset Point))
    (f H : Finset Point) : Prop where
  frame : Frame X a b c d Z
  first : Fits X a b c d S
  second : Fits X a b d c S
  lf : IsLine X f
  lh : IsLine X H
  nh : H.card = 6
  nf : f.card = 7
  ah : Disjoint a H
  bh : Disjoint b H
  fh : Disjoint f H
  cf : (c ∩ f).card = 1
  df : (d ∩ f).card = 1
  ch : (c ∩ H).card = 1
  dh : (d ∩ H).card = 1
  usersC : ∀ x ∈ active c f H, f ∈ S x
  usersD : ∀ x ∈ active d f H, f ∈ S x
  csize : (active c f H).card = 4
  dsize : (active d f H).card = 4
  rem : (Z \ (f ∪ H)).card = 3

theorem Eight.swap (E : Eight X a b c d Z S f H) : Eight X a b d c Z S f H :=
  ⟨E.frame.swap,E.second,E.first,E.lf,E.lh,E.nh,E.nf,E.ah,E.bh,E.fh,E.df,E.cf,E.dh,E.ch,
    E.usersD,E.usersC,E.dsize,E.csize,E.rem⟩

theorem split_three {A B : Finset Point} (dis : Disjoint A B)
    (R : Finset Point) : (R ∩ (A ∪ B)).card = (R ∩ A).card + (R ∩ B).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]

theorem avoid_user (v : Fits X a b c d S) {x} (xc : x ∈ c) (fx : f ∈ S x) : x ∉ f := by
  intro xf
  have hit : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨f,fx,xf⟩
  rw [(v x xc).1.2.2] at hit
  exact (mem_erase.mp hit).1 rfl

theorem disjoint6 (g : Frame X a b c d Z) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (unique : Unique7 X) (line : IsLine X H) (ch : (c ∩ H).card = 1)
    (dh : (d ∩ H).card = 1) (zh : (Z ∩ H).card = 4) :
    H.card = 6 ∧ Disjoint a H ∧ Disjoint b H := by
  have both : ((c ∪ d) ∩ H).card = 2 := by
    rw [inter_comm,split_three g.cd,inter_comm H c,inter_comm H d,ch,dh]
  have ht : H \ ((a ∪ b) ∪ (c ∪ d)) = Z ∩ H := by
    rw [g.residual]
    ext t
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨⟨line.sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have n := card_sdiff_add_card_inter H ((a ∪ b) ∪ (c ∪ d))
  rw [ht,zh,split_three g.gap,inter_comm H (c ∪ d),both,split_three g.ab] at n
  have limit := cap H line
  have only : H.card = 6 := by
    by_contra bad
    have sev : H.card = 7 := by omega
    by_cases x : (H ∩ a).card = 0
    · have gap := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp x)
      have h := unique a H b g.la line g.lb g.na sev g.nb gap.symm g.ab
      have nb := g.nb
      rw [h,inter_self] at n
      omega
    have hd : (H ∩ b).card = 0 := by omega
    have gap := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hd)
    have h := unique b H a g.lb line g.la g.nb sev g.na gap.symm g.ab.symm
    have na := g.na
    rw [h,inter_self] at n
    omega
  exact ⟨only, (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (H ∩ a).card = 0 by omega))).symm, (disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (show (H ∩ b).card = 0 by omega))).symm⟩
set_option maxHeartbeats 900000 in
theorem assemble (g : Frame X a b c d Z) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (unique : Unique7 X) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (lf : IsLine X f) (nf : f.card = 7) (cf : (c ∩ f).card = 1)
    (df : (d ∩ f).card = 1) (zf : (Z ∩ f).card = 3)
    (four : (Users c S f).card = 4) (witness : (Users d S f).Nonempty) :
    ∃ H, Eight X a b c d Z S f H := by
  have xne : 0 < (Users c S f).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp xne
  obtain ⟨y,hy⟩ := witness
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨yd,fy⟩ := mem_filter.mp hy
  have outside : ((c \ f) \ Users c S f).card = 1 := by
    rw [card_sdiff_of_subset (show Users c S f ⊆ c \ f from by
      intro t ht
      obtain ⟨tc,ft⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨tc,avoid_user v tc ft⟩)]
    have cnt := card_sdiff_add_card_inter c f
    have := g.nc
    omega
  obtain ⟨p,eq⟩ := card_eq_one.mp outside
  have hp : p ∈ (c \ f) \ Users c S f := eq.symm ▸ mem_singleton_self p
  obtain ⟨ps,pn⟩ := mem_sdiff.mp hp
  obtain ⟨pc,pf⟩ := mem_sdiff.mp ps
  obtain ⟨px,_,_,_,pz⟩ := g.outside pc
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have vanish (q : DSpace 3) (hq : q ∈ I (Z \ f) 3) : valAt p q.val = 0 :=
    (g.user_bound v f).2 (by omega) q hq p pc pf pn
  obtain ⟨H,line,ph,count,gap⟩ := tight_line g.unique g.ten sub lf zf px pz pf vanish
  obtain ⟨_,q,qd,qh,qf⟩ := missing g v w xc yd fx fy pc pn pf line ph count gap
  have ch : (c ∩ H).card = 1 := by
    refine le_antisymm (g.lc.overlap line ?_) (card_pos.mpr ⟨p,mem_inter.mpr ⟨pc,ph⟩⟩)
    exact fun e => disjoint_right.mp g.cd qd (e.symm ▸ qh)
  have dh : (d ∩ H).card = 1 := by
    refine le_antisymm (g.ld.overlap line ?_) (card_pos.mpr ⟨q,mem_inter.mpr ⟨qd,qh⟩⟩)
    exact fun e => disjoint_left.mp g.cd pc (e.symm ▸ ph)
  obtain ⟨nh,ah,bh⟩ := disjoint6 g cap unique line ch dh count
  have fh : Disjoint f H := by
    apply disjoint_right.mpr
    intro t th tf
    have tc : t ∉ c := by
      intro tc
      have tp := card_le_one.mp ch.le t (mem_inter.mpr ⟨tc,th⟩) p (mem_inter.mpr ⟨pc,ph⟩)
      exact pf (tp ▸ tf)
    have td : t ∉ d := by
      intro td
      have tq := card_le_one.mp dh.le t (mem_inter.mpr ⟨td,th⟩) q (mem_inter.mpr ⟨qd,qh⟩)
      exact qf (tq ▸ tf)
    have tz : t ∈ Z := by
      rw [g.residual]
      have ta := disjoint_right.mp ah th
      have tb := disjoint_right.mp bh th
      exact mem_sdiff.mpr ⟨line.sub th,by simp [ta,tb,tc,td]⟩
    exact disjoint_left.mp gap (mem_inter.mpr ⟨tz,th⟩) tf
  have ca : (active c f H).card = 4 := by
    unfold active
    have e := card_sdiff_add_card_inter c (f ∪ H)
    rw [split_three fh,cf,ch,g.nc] at e
    omega
  have da : (active d f H).card = 4 := by
    unfold active
    have e := card_sdiff_add_card_inter d (f ∪ H)
    rw [split_three fh,df,dh,g.nd] at e
    omega
  have rem : (Z \ (f ∪ H)).card = 3 := by
    have e := card_sdiff_add_card_inter Z (f ∪ H)
    rw [split_three fh,zf,count,g.ten] at e
    omega
  have full : ∀ x ∈ active c f H, f ∈ S x := by
    intro t ht
    obtain ⟨tc,tn⟩ := mem_sdiff.mp ht
    by_contra nf
    have tt : t ∈ (c \ f) \ Users c S f := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨tc,fun tf => tn (mem_union_left _ tf)⟩,fun h => nf (mem_filter.mp h).2⟩
    rw [eq,mem_singleton] at tt
    exact tn (mem_union_right _ (tt.symm ▸ ph))
  exact ⟨H,g,v,w,lf,line,nh,nf,ah,bh,fh,cf,df,ch,dh,full,
    transfer g v w lf line da rem full,ca,da,rem⟩

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-!
The tight two-node cell has exactly three users on each side.  Its six users
share one auxiliary six and a second line containing at least five nodes.
-/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H J : Finset Point} {S : Point → Finset (Finset Point)}
  {p : Point}

theorem tight_quadratic {A B : Finset Point} (sub : A ⊆ d) (ld : IsLine X d)
    (sub' : B ⊆ X) (gap : Disjoint d B) (ca : A.card = 2) (cb : B.card = 1)
    (yd : p ∈ d) (ya : p ∉ A) :
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ valAt p Q ≠ 0 ∧ ∀ t ∈ A ∪ B, valAt t Q = 0 := by
  obtain ⟨r,rfl⟩ := card_eq_one.mp cb
  have rB := mem_singleton_self r
  have pair (a : ↥A) : ∃ M, IsLine X M ∧ a.val ∈ M ∧ r ∈ M :=
    line_through (ld.sub (sub a.property)) (sub' rB)
      (fun eq => disjoint_left.mp gap (sub a.property) (eq.symm ▸ rB))
  choose M hits using pair
  obtain ⟨u,hu⟩ := eqs_exist X
  let Q := ∏ a : ↥A, form (u (M a))
  refine ⟨Q,?_,?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    refine (sum_le_sum (f := fun a : ↥A => (form (u (M a))).totalDegree)
      (g := fun _ => 1) (fun a _ => form_degree _)).trans ?_
    simp [ca]
  · unfold Q
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro x _
    obtain ⟨lm,xm,ym⟩ := hits x
    intro hz
    have neq : d ≠ M x := fun eq => disjoint_right.mp gap rB (eq.symm ▸ ym)
    have eq := card_le_one.mp (ld.overlap lm neq) p
      (mem_inter.mpr ⟨yd,(hu.mem lm (ld.sub yd)).mp hz⟩) x.val
      (mem_inter.mpr ⟨sub x.property,xm⟩)
    exact ya (eq.symm ▸ x.property)
  intro t ht
  unfold Q
  rw [map_prod]
  rcases mem_union.mp ht with ha | hb
  · let x : ↥A := ⟨t,ha⟩
    exact prod_eq_zero (mem_univ x)
      ((hu.mem (hits x).1 (ld.sub (sub ha))).mpr (hits x).2.1)
  have eq := mem_singleton.mp hb
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  let x : ↥A := ⟨a,ha⟩
  exact prod_eq_zero (mem_univ x)
    ((hu.mem (hits x).1 (sub' hb)).mpr (eq.symm ▸ (hits x).2.2))

theorem tight_transfer (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (lf : IsLine X f) (lh : IsLine X H) (lj : IsLine X J)
    (size : (active d f (H ∪ J)).card = 3)
    (res : (Z \ (f ∪ (H ∪ J))).card = 1)
    (full : ∀ x ∈ active c f (H ∪ J), f ∈ S x) :
    ∀ x ∈ active d f (H ∪ J), f ∈ S x := by
  intro y hy
  obtain ⟨yd,yo⟩ := mem_sdiff.mp hy
  obtain ⟨yx,ya,yb,_,_⟩ := g.swap.outside yd
  let A := (active d f (H ∪ J)).erase y
  let B := Z \ (f ∪ (H ∪ J))
  have sub : A ⊆ d := (erase_subset y _).trans sdiff_subset
  have bs : B ⊆ X := by unfold B; rw [g.residual]; exact sdiff_subset.trans sdiff_subset
  have gap : Disjoint d B := disjoint_left.mpr fun t ht tb =>
    (g.swap.outside ht).2.2.2.2 (mem_sdiff.mp tb).1
  have ca : A.card = 2 := by unfold A; rw [card_erase_of_mem hy,size]
  obtain ⟨Q,dq,ny,hq⟩ := tight_quadratic sub g.ld bs gap ca res yd (notMem_erase _ _)
  obtain ⟨u,hu⟩ := eqs_exist X
  let R := form (u a) * form (u b) * form (u f) * form (u H) * form (u J)
  let Y := insert y (active c f (H ∪ J))
  have ys : Y ⊆ X := insert_subset yx (sdiff_subset.trans g.lc.sub)
  have cov (x) (hx : x ∈ Y) : IsCover X x (S x) := by
    rcases mem_insert.mp hx with rfl | hx
    · exact (w _ yd).1
    exact (v _ (mem_sdiff.mp hx).1).1
  have test (x) (hx : x ∈ X) : valAt x R = 0 ↔ x ∈ (a ∪ b) ∪ (f ∪ (H ∪ J)) := by
    simp only [R,map_mul,mul_eq_zero,hu.mem g.la hx,hu.mem g.lb hx,hu.mem lf hx,
      hu.mem lh hx,hu.mem lj hx,mem_union]
    tauto
  apply propagate g.gc ys cov hu lf (mem_insert_self ..)
    (fun x hx ne => full x ((mem_insert.mp hx).resolve_left ne)) (Q * R)
  · have dr : R.totalDegree ≤ 5 := by
      unfold R
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (form_degree _))
      exact (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add
          ((totalDegree_mul _ _).trans (Nat.add_le_add (form_degree _) (form_degree _)))
            (form_degree _))) (form_degree _))
    exact (totalDegree_mul _ _).trans (Nat.add_le_add dq dr)
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  · rw [map_mul]
    exact mul_ne_zero ny (fun h => (mem_union.mp ((test y yx).mp h)).elim
      (fun bad => (mem_union.mp bad).elim ya yb) yo)
  intro t ht out
  rw [map_mul,mul_eq_zero,test t ht]
  by_cases h : t ∈ (a ∪ b) ∪ (f ∪ (H ∪ J))
  · exact Or.inr h
  have off : t ∉ f ∪ (H ∪ J) := fun hn => h (mem_union_right _ hn)
  apply Or.inl
  apply hq
  by_cases td : t ∈ d
  · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => out (mem_insert.mpr (Or.inl eq)),mem_sdiff.mpr ⟨td,off⟩⟩)
  have tc : t ∉ c := fun hn => out (mem_insert_of_mem (mem_sdiff.mpr ⟨hn,off⟩))
  apply mem_union_right
  apply mem_sdiff.mpr
  refine ⟨?_,off⟩
  rw [g.residual]
  exact mem_sdiff.mpr ⟨ht,fun he => (mem_union.mp he).elim (fun hit => h (mem_union_left _ hit))
    (fun hit => (mem_union.mp hit).elim tc td)⟩

theorem TightPair.size (pair : TightPair X c Z f H J S)
    (g : Frame X a b c d Z) (cf : (c ∩ f).card = 1) :
    (active c f (H ∪ J)).card = 3 := by
  obtain ⟨lh,lj,count,gap,three,⟨p,pc,ph,_,pf⟩,q,qc,qj,qh,_,qf⟩ := pair
  have nz : 0 < (Z ∩ J).card := by
    have sub : ((Z \ f) ∩ J) \ H ⊆ Z ∩ J :=
      sdiff_subset.trans (inter_subset_inter sdiff_subset (Subset.refl _))
    have := card_le_card sub
    omega
  have ch : c ∩ H = {p} := by
    have k := g.tight_overlap lh (by omega)
    have hit := mem_inter.mpr ⟨pc,ph⟩
    ext t
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp k _ h _ hit,fun h => h.symm ▸ hit⟩
  have cj : c ∩ J = {q} := by
    have k := g.tight_overlap lj nz
    have hit := mem_inter.mpr ⟨qc,qj⟩
    ext t
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp k _ h _ hit,fun h => h.symm ▸ hit⟩
  have ne : p ≠ q := fun h => qh (h ▸ ph)
  have cnt := card_sdiff_add_card_inter c (f ∪ (H ∪ J))
  rw [g.nc,inter_union_distrib_left,inter_union_distrib_left,ch,cj,
    union_comm (c ∩ f),union_assoc,singleton_union,singleton_union,card_insert_of_notMem (by simp [ne,pf]),
    card_insert_of_notMem (by simp [qf]),cf] at cnt
  unfold active
  omega

theorem TightPair.residual (pair : TightPair X c Z f H J S)
    (g : Frame X a b c d Z) (zf : (Z ∩ f).card = 2) :
    (Z \ (f ∪ (H ∪ J))).card = 1 := by
  obtain ⟨_,_,count,gap,three,_⟩ := pair
  have eq : (Z \ f) ∩ H = Z ∩ H := by
    ext t
    rw [mem_inter,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,disjoint_left.mp gap (mem_inter.mpr h)⟩,h.2⟩⟩
  have ez : (Z \ (f ∪ (H ∪ J))) = ((Z \ f) \ H) \ J := by
    ext t; simp only [mem_sdiff,mem_union]; tauto
  have ej : ((Z \ f) \ H) ∩ J = ((Z \ f) ∩ J) \ H := by
    ext t; simp only [mem_sdiff,mem_inter]; tauto
  have r := card_sdiff_add_card_inter ((Z \ f) \ H) J
  rw [ej,three] at r
  have l := card_sdiff_add_card_inter (Z \ f) H
  rw [eq,count] at l
  have := card_sdiff_add_card_inter Z f
  have := g.ten
  rw [ez]
  omega

theorem TightPair.users (pair : TightPair X c Z f H J S)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (cf : (c ∩ f).card = 1)
    (uc : (Users c S f).card = 3) :
    Users c S f = active c f (H ∪ J) := by
  have ca := pair.size g cf
  obtain ⟨lh,lj,count,gap,three,⟨p,pc,ph,pn,_⟩,q,qc,qj,_,qn,_⟩ := pair
  have nz : 0 < (Z ∩ J).card := by
    have sub : ((Z \ f) ∩ J) \ H ⊆ Z ∩ J :=
      sdiff_subset.trans (inter_subset_inter sdiff_subset (Subset.refl _))
    have := card_le_card sub
    omega
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro t ht
  obtain ⟨tc,tf⟩ := mem_filter.mp ht
  refine mem_sdiff.mpr ⟨tc,?_⟩
  intro bad
  rcases mem_union.mp bad with te|bad
  · exact avoid_user v tc tf te
  rcases mem_union.mp bad with th|tj
  · have same := card_le_one.mp (g.tight_overlap lh (by omega)) t
      (mem_inter.mpr ⟨tc,th⟩) p (mem_inter.mpr ⟨pc,ph⟩)
    exact pn (same ▸ ht)
  have same := card_le_one.mp (g.tight_overlap lj nz) t (mem_inter.mpr ⟨tc,tj⟩) q (mem_inter.mpr ⟨qc,qj⟩)
  exact qn (same ▸ ht)

theorem Frame.tight_both (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (lf : IsLine X f) (cf : (c ∩ f).card = 1) (df : (d ∩ f).card = 1) (zf : (Z ∩ f).card = 2)
    (uc : (Users c S f).card = 3) (ud : (Users d S f).Nonempty) :
    (Users d S f).card = 3 ∧ ∃ H J, TightPair X c Z f H J S ∧ TightPair X d Z f H J S ∧
      Users c S f = active c f (H ∪ J) ∧ Users d S f = active d f (H ∪ J) := by
  obtain ⟨H,J,pair⟩ := g.tight_pair v lf zf uc
  have alt := pair.mixed g v w (card_pos.mp (by omega)) ud
  have cae := pair.users g v cf uc
  have dsize := alt.size g.swap df
  have full (x) (hx : x ∈ active c f (H ∪ J)) : f ∈ S x :=
    (mem_filter.mp (show x ∈ Users c S f by rwa [cae])).2
  have use := tight_transfer g v w lf pair.1 pair.2.1 dsize (pair.residual g zf) full
  have sub : active d f (H ∪ J) ⊆ Users d S f := fun x hx =>
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,use x hx⟩
  have dle := (g.swap.user_bound w f).1
  have dge := card_le_card sub
  have ds : (Users d S f).card = 3 := by omega
  exact ⟨ds,H,J,pair,alt,cae,alt.users g.swap w df ds⟩

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-!
A near-tight rank bound on the seven-node cell forces the two line
components to be met separately in the residual set.
-/
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e f H J A B : Finset Point} {S : Point → Finset (Finset Point)}
  {p : Point}

theorem tight_extend {n : ℕ} (sep : ∀ x ∈ A, CanSep n (A ∪ B) x)
    (pa : p ∉ A) (pb : p ∈ B) (hit : CanSep n B p) : CanSep n (A ∪ B) p := by
  obtain ⟨P,dp,np,zp⟩ := hit
  let t := fun x : ↥(A ∪ B) => if x.val ∈ A then valAt x.val P else 0
  have ok (x) (hx : t x ≠ 0) : CanSep n (A ∪ B) x.val := by
    by_cases ha : x.val ∈ A
    · exact sep _ ha
    exact (hx (if_neg ha)).elim
  obtain ⟨Q,hQ⟩ := interpolate_users t ok
  have value (x) (hx : x ∈ A ∪ B) :
      valAt x Q.val = if x ∈ A then valAt x P else 0 := congrFun hQ ⟨x,hx⟩
  refine ⟨P-Q.val,(totalDegree_sub ..).trans (max_le dp (deg_mem Q)),?_,?_⟩
  · rw [map_sub,value p (mem_union_right _ pb),if_neg pa,sub_zero]
    exact np
  intro x hx ne
  rw [map_sub,value x hx]
  by_cases ha : x ∈ A
  · rw [if_pos ha,sub_self]
  rw [if_neg ha,zp x ((mem_union.mp hx).resolve_left ha) ne,sub_self]

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e H J B : Finset Point} {S : Point → Finset (Finset Point)}
  {p q r : Point}

def spare (c : Finset Point) (S : Point → Finset (Finset Point)) (e : Finset Point) :=
  c \ (Users c S e ∪ e)

theorem Frame.spare_count (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (ce : (c ∩ e).card = 1) (uc : (Users c S e).card = 3) :
    (spare c S e).card = 2 := by
  have gap : Disjoint (c ∩ Users c S e) (c ∩ e) := by
    apply disjoint_left.mpr
    intro t ht he
    obtain ⟨tc,us⟩ := mem_inter.mp ht
    exact avoid_user v tc (mem_filter.mp us).2 (mem_inter.mp he).2
  have cnt := card_sdiff_add_card_inter c (Users c S e ∪ e)
  have sub : Users c S e ⊆ c := filter_subset _ _
  rw [inter_union_distrib_left,card_union_of_disjoint gap,inter_eq_right.mpr sub,ce,g.nc] at cnt
  unfold spare
  omega

structure Quad (X a b c d Z e : Finset Point) (S : Point → Finset (Finset Point)) : Prop where
  frame : Frame X a b c d Z
  first : Fits X a b c d S
  second : Fits X a b d c S
  le : IsLine X e
  ze : (Z ∩ e).card = 3
  cs : (spare c S e).card = 2
  ds : (spare d S e).card = 2

abbrev four (c d : Finset Point) (S : Point → Finset (Finset Point)) (e : Finset Point) :=
  spare c S e ∪ spare d S e

variable (E : Quad X a b c d Z e S)
include E

theorem Quad.size : (four c d S e).card = 4 := by
  rw [four,card_union_of_disjoint (show Disjoint (spare c S e) (spare d S e) from E.frame.cd.mono sdiff_subset sdiff_subset),E.cs,E.ds]

theorem Quad.out (hp : p ∈ four c d S e) :
    p ∈ X ∧ p ∉ a ∧ p ∉ b ∧ p ∉ Z ∧ p ∉ e ∧ e ∉ S p := by
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨pc,pn⟩ := mem_sdiff.mp hp
    obtain ⟨px,pa,pb,_,pz⟩ := E.frame.outside pc
    exact ⟨px,pa,pb,pz,fun h => pn (mem_union_right _ h),
      fun h => pn (mem_union_left _ (mem_filter.mpr ⟨pc,h⟩))⟩
  obtain ⟨pd,pn⟩ := mem_sdiff.mp hp
  obtain ⟨px,pa,pb,_,pz⟩ := E.frame.swap.outside pd
  exact ⟨px,pa,pb,pz,fun h => pn (mem_union_right _ h),
    fun h => pn (mem_union_left _ (mem_filter.mpr ⟨pd,h⟩))⟩

theorem Quad.two (lh : IsLine X H) : (four c d S e ∩ H).card ≤ 2 := by
  have g := E.frame
  by_cases hc : H = c
  · subst H
    have eq : four c d S e ∩ c = spare c S e := by
      ext t
      rw [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right fun hd => disjoint_left.mp g.cd h.2 (mem_sdiff.mp hd).1,
        fun h => ⟨Or.inl h,(mem_sdiff.mp h).1⟩⟩
    rw [eq,E.cs]
  by_cases hd : H = d
  · subst H
    have eq : four c d S e ∩ d = spare d S e := by
      ext t
      rw [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left fun hc => disjoint_right.mp g.cd h.2 (mem_sdiff.mp hc).1,
        fun h => ⟨Or.inr h,(mem_sdiff.mp h).1⟩⟩
    rw [eq,E.ds]
  have sub : four c d S e ⊆ c ∪ d := union_subset_union sdiff_subset sdiff_subset
  refine (card_le_card (inter_subset_inter_right sub)).trans ?_
  rw [union_inter_distrib_right]
  exact (card_union_le _ _).trans (Nat.add_le_add (g.lc.overlap lh (Ne.symm hc)) (g.ld.overlap lh (Ne.symm hd)))

theorem Quad.no_sep (hp : p ∈ four c d S e) :
    ¬ CanSep 4 ((Z \ e) ∪ four c d S e) p := by
  rintro ⟨P,dp,np,zp⟩
  have g := E.frame
  obtain ⟨px,pa,pb,_,pe,pn⟩ := E.out hp
  obtain ⟨u,hu⟩ := eqs_exist X
  let R := form (u a) * form (u b) * form (u e)
  let Y := insert p (Users c S e ∪ Users d S e)
  have inc : Y ⊆ c ∪ d := by
    apply insert_subset
    · exact (union_subset_union sdiff_subset sdiff_subset) hp
    exact union_subset_union (filter_subset ..) (filter_subset ..)
  have cov (x) (hx : x ∈ Y) : IsCover X x (S x) :=
    (mem_union.mp (inc hx)).elim (fun h => (E.first _ h).1) (fun h => (E.second _ h).1)
  have rest (x) (hx : x ∈ Y) (ne : x ≠ p) : e ∈ S x :=
    (mem_union.mp ((mem_insert.mp hx).resolve_left ne)).elim
      (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  have test (t) (tx : t ∈ X) : valAt t R = 0 ↔ t ∈ (a ∪ b) ∪ e := by
    simp only [R,map_mul,mul_eq_zero,hu.mem g.la tx,hu.mem g.lb tx,hu.mem E.le tx,mem_union]
  apply pn
  apply propagate g.gc (inc.trans (union_subset g.lc.sub g.ld.sub)) cov hu E.le
    (mem_insert_self ..) rest (P * R)
  · have dr : R.totalDegree ≤ 3 := (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _))) (form_degree _))
    exact (totalDegree_mul ..).trans (Nat.add_le_add dp dr)
  · exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  · rw [map_mul]
    exact mul_ne_zero np fun h => (mem_union.mp ((test p px).mp h)).elim
      (fun t => (mem_union.mp t).elim pa pb) pe
  intro t ht ty
  rw [map_mul,mul_eq_zero,test t ht]
  by_cases hit : t ∈ (a ∪ b) ∪ e
  · exact Or.inr hit
  have te : t ∉ e := fun h => hit (mem_union_right _ h)
  apply Or.inl
  apply zp t _ (fun h => ty (mem_insert.mpr (Or.inl h)))
  by_cases tc : t ∈ c
  · have tn : t ∉ Users c S e := fun h => ty (mem_insert_of_mem (mem_union_left _ h))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨tc,fun h => (mem_union.mp h).elim tn te⟩))
  by_cases td : t ∈ d
  · have tn : t ∉ Users d S e := fun h => ty (mem_insert_of_mem (mem_union_right _ h))
    exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨td,fun h => (mem_union.mp h).elim tn te⟩))
  apply mem_union_left
  apply mem_sdiff.mpr
  refine ⟨?_,te⟩
  rw [g.residual]
  exact mem_sdiff.mpr ⟨ht,fun h => (mem_union.mp h).elim (fun h => hit (mem_union_left _ h))
    (fun h => (mem_union.mp h).elim tc td)⟩

theorem Quad.across (hp : p ∈ four c d S e) (hq : q ∈ four c d S e) (ne : p ≠ q) :
    ∃ L, IsLine X L ∧ p ∉ L ∧ ∀ t ∈ four c d S e, t ≠ p → t ≠ q → t ∈ L := by
  let V := four c d S e \ {p,q}
  have ct : V.card = 2 := by
    have sub : ({p,q} : Finset Point) ⊆ four c d S e :=
      insert_subset hp (singleton_subset_iff.mpr hq)
    unfold V
    rw [card_sdiff_of_subset sub,E.size,card_pair ne]
  obtain ⟨s,t,st,eq⟩ := card_eq_two.mp ct
  have vs : s ∈ V := by rw [eq];simp
  have vt : t ∈ V := by rw [eq];simp
  obtain ⟨L,ll,sl,tl⟩ := line_through (E.out (mem_sdiff.mp vs).1).1
    (E.out (mem_sdiff.mp vt).1).1 st
  have sub : V ⊆ L := by rw [eq];exact insert_subset sl (singleton_subset_iff.mpr tl)
  refine ⟨L,ll,?_,fun r hr rp rq => sub (mem_sdiff.mpr ⟨hr,by simp [rp,rq]⟩)⟩
  intro pl
  have hit : insert p V ⊆ four c d S e ∩ L :=
    insert_subset (mem_inter.mpr ⟨hp,pl⟩) (subset_inter sdiff_subset sub)
  have k := (card_le_card hit).trans (E.two ll)
  rw [card_insert_of_notMem (by simp [V]),ct] at k
  contradiction

theorem Quad.common (hp : p ∈ four c d S e) (hq : q ∈ four c d S e)
    (P : DSpace 3) (off : P ∈ I (Z \ e) 3) (zq : valAt q P.val = 0) : valAt p P.val = 0 := by
  by_cases eq : p = q
  · exact eq.symm ▸ zq
  obtain ⟨L,ll,pn,hit⟩ := E.across hp hq eq
  obtain ⟨u,hu⟩ := eqs_exist X
  by_contra np
  apply E.no_sep hp
  refine ⟨P.val * form (u L),(totalDegree_mul ..).trans
    (Nat.add_le_add (deg_mem P) (form_degree _)),?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero np (mt (hu.mem ll (E.out hp).1).mp pn)
  intro t ht tp
  rw [map_mul,mul_eq_zero]
  rcases mem_union.mp ht with z|h
  · exact Or.inl (mem_I.mp off t z)
  by_cases tq : t = q
  · exact Or.inl (tq.symm ▸ zq)
  exact Or.inr ((hu.mem ll (E.out h).1).mpr (hit t h tp tq))

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-! A cell through one residual point and used twice on each six-point
carrier determines a cubic whose three line factors meet both carriers
in exactly the three missed labels. -/

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e H J K : Finset Point} {z : Point}
  {S : Point → Finset (Finset Point)}

theorem Frame.split_cubic (g : Frame X a b c d Z) {r : Point} (hr : r ∈ Z)
    (q : DSpace 3) (nq : valAt r q.val ≠ 0) (off : ∀ t ∈ Z, t ≠ r → valAt t q.val = 0) :
    ∃ A B D, IsLine X A ∧ IsLine X B ∧ IsLine X D ∧
      ∀ t ∈ X, (valAt t q.val = 0 ↔ t ∈ A ∪ B ∪ D) := by
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  let H := q.val
  have nh : H ≠ 0 := fun z => nq (by change valAt r H = 0;rw [z,map_zero])
  have deg : H.totalDegree = 3 := frame_deg (n := 2) g.unique nq off
  obtain ⟨u,ok⟩ := eqs_exist X
  let F := form (u a) * form (u b) * form (u c) * form (u d) * H
  have nF : F ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (form_ne_zero (ok _ g.la).1) (form_ne_zero (ok _ g.lb).1))
    (form_ne_zero (ok _ g.lc).1)) (form_ne_zero (ok _ g.ld).1)) nh
  have dF : F.totalDegree ≤ 7 := by
    unfold F
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add
        ((totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) (form_degree _)))
            (form_degree _))) (form_degree _))) deg.le)
  have zF (y) (hy : y ∈ X) (ne : y ≠ r) : valAt y F = 0 := by
    simp only [F,map_mul,mul_eq_zero,ok.mem g.la hy,ok.mem g.lb hy,ok.mem g.lc hy,ok.mem g.ld hy]
    by_cases k : y ∈ (a ∪ b) ∪ (c ∪ d)
    · simp only [mem_union] at k
      tauto
    exact Or.inr (off _ (by rw [g.residual];exact mem_sdiff.mpr ⟨hy,k⟩) ne)
  obtain ⟨L,good,cov⟩ := g.gc.2 r (sub hr)
  let P := ∏ i : Fin 7, form (L i)
  have dP : P.totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have zP (y) (hy : y ∈ X) (ne : y ≠ r) : valAt y P = 0 := by
    obtain ⟨i,hi⟩ := (cov y hy).mpr ne
    unfold P
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
  have dv : H ∣ P := (show H ∣ F from dvd_mul_left ..).trans
    (tight_separator_multiple g.gc dP dF nF zP zF)
  obtain ⟨i,K,hk⟩ := frame_div nh deg L good univ dv
  have nk : K ≠ 0 := fun z => nh (by rw [hk,z,mul_zero])
  rw [hk,totalDegree_mul_of_isDomain (form_ne_zero (good i)) nk,form_deg (good i)] at deg
  let A := lineSet X (L i)
  have la : IsLine X A := ⟨_,good i,rfl⟩
  have val (y) (hy : y ∈ Z) : valAt y q.val = 0 ↔ y ∈ A ∨ valAt y K = 0 := by
    change valAt y H = 0 ↔ _
    simp [hk,map_mul,A,lineSet,sub hy,form_through]
  have no := mt (val r hr).mpr nq
  have van (y) (hy : y ∈ Z \ A) (ne : y ≠ r) : valAt y K = 0 :=
    ((val y (mem_sdiff.mp hy).1).mp (off _ (mem_sdiff.mp hy).1 ne)).resolve_left (mem_sdiff.mp hy).2
  have ra : r ∉ A := fun h => no (Or.inl h)
  obtain ⟨B,D,lb,ld,test⟩ := g.tight_split la nk (by omega) (mem_sdiff.mpr ⟨hr,ra⟩) van
  refine ⟨A,B,D,la,lb,ld,?_⟩
  intro t ht
  change valAt t H = 0 ↔ _
  rw [hk,map_mul,mul_eq_zero,form_through,test t ht,mem_union,mem_union,mem_union]
  have atA : t ∈ A ↔ through (L i) t := by simp [A,lineSet,ht]
  rw [atA]
  tauto

structure SplitFive (X c d Z e H J K : Finset Point) (S : Point → Finset (Finset Point))
    (z : Point) : Prop where
  lh : IsLine X H
  lj : IsLine X J
  lk : IsLine X K
  off : z ∉ H ∪ J ∪ K
  cover : Z \ e ⊆ H ∪ J ∪ K
  spareC : c ∩ (H ∪ J ∪ K) = spare c S e
  spareD : d ∩ (H ∪ J ∪ K) = spare d S e
  ch : (c ∩ H).card = 1
  cj : (c ∩ J).card = 1
  ck : (c ∩ K).card = 1
  dh : (d ∩ H).card = 1
  dj : (d ∩ J).card = 1
  dk : (d ∩ K).card = 1

theorem Frame.five_half (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (ze : (Z ∩ e).card = 1) (ce : (c ∩ e).card = 1) (cc : (Users c S e).card = 2)
    (hz : z ∈ Z ∩ e) (q : DSpace 3) (nz : valAt z q.val ≠ 0)
    (off : ∀ t ∈ Z, t ≠ z → valAt t q.val = 0)
    (lh : IsLine X H) (lj : IsLine X J) (lk : IsLine X K)
    (van : ∀ t ∈ X, valAt t q.val = 0 ↔ t ∈ H ∪ J ∪ K) :
    c ∩ (H ∪ J ∪ K) = spare c S e ∧
    (c ∩ H).card = 1 ∧ (c ∩ J).card = 1 ∧ (c ∩ K).card = 1 := by
  have size : (spare c S e).card = 3 := by
    have gap : Disjoint (c ∩ Users c S e) (c ∩ e) := by
      apply disjoint_left.mpr
      intro t ht he
      obtain ⟨tc,us⟩ := mem_inter.mp ht
      exact avoid_user v tc (mem_filter.mp us).2 (mem_inter.mp he).2
    have cnt := card_sdiff_add_card_inter c (Users c S e ∪ e)
    have sub : Users c S e ⊆ c := filter_subset _ _
    rw [inter_union_distrib_left,card_union_of_disjoint gap,inter_eq_right.mpr sub,ce,g.nc] at cnt
    unfold spare
    omega
  have zq : q ∈ I (Z \ e) 3 := mem_I.mpr fun t ht =>
    off t (mem_sdiff.mp ht).1 (fun eq => (mem_sdiff.mp ht).2 (eq.symm ▸ (mem_inter.mp hz).2))
  have use := (g.user_bound v e).2 (by omega) q zq
  have sub : spare c S e ⊆ c ∩ (H ∪ J ∪ K) := by
    intro t ht
    obtain ⟨tc,tn⟩ := mem_sdiff.mp ht
    exact mem_inter.mpr ⟨tc,(van t (g.lc.sub tc)).mp
      (use t tc (fun h => tn (mem_union_right _ h)) (fun h => tn (mem_union_left _ h)))⟩
  have bound : (c ∩ (H ∪ J ∪ K)).card ≤ 3 := by
    apply g.cubic (mem_inter.mp hz).1 nz off inter_subset_left
    exact fun t ht => (van t (g.lc.sub (mem_inter.mp ht).1)).mpr (mem_inter.mp ht).2
  have hit : (c ∩ (H ∪ J ∪ K)).card = 3 := le_antisymm bound (size.symm.trans_le (card_le_card sub))
  have small (M) (lm : IsLine X M) (inc : M ⊆ H ∪ J ∪ K) : (c ∩ M).card ≤ 1 := by
    apply g.lc.overlap lm
    intro eq
    have all : c ⊆ H ∪ J ∪ K := eq.symm ▸ inc
    rw [inter_eq_left.mpr all,g.nc] at hit
    contradiction
  have ah := small H lh (subset_union_left.trans subset_union_left)
  have aj := small J lj (subset_union_right.trans subset_union_left)
  have ak := small K lk subset_union_right
  refine ⟨(eq_of_subset_of_card_le sub (by omega)).symm,?_⟩
  rw [inter_union_distrib_left,inter_union_distrib_left] at hit
  have := card_union_le (c ∩ H) (c ∩ J)
  have := card_union_le ((c ∩ H) ∪ (c ∩ J)) (c ∩ K)
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p : Point}

theorem reduced_sample {T : Finset (Finset Point)} (cov : IsCover X x T)
    (la : IsLine X a) (na : a.card=7) (xa : x ∉ a) (an : a ∉ T)
    (ff : f ∈ T) (ll : L ∈ T) (ne : L ≠ f) (pa : p ∈ a) (pl : p ∈ L) :
    ∃ F : Curve, F.totalDegree ≤ 5 ∧ valAt p F = 1 ∧
      (∀ t ∈ X, t ∉ f → t ∉ L → (valAt t F = 0 ↔ t ≠ x)) := by
  obtain ⟨_,_,_,ua⟩ := unique_hit cov la na xa an ll
  let B := (T.erase L).erase f
  obtain ⟨u,hu⟩ := eqs_exist X
  have sub : B ⊆ T.erase L := erase_subset ..
  have lines : ∀ t ∈ B, IsLine X t := fun t ht => cov.2.1 t (mem_of_mem_erase (sub ht))
  let P := lp u B
  have nz : valAt p P ≠ 0 := by
    intro h
    apply (ua p pa).mpr pl
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp ((hu.zero lines (la.sub pa)).mp h)
    exact mem_biUnion.mpr ⟨k,sub hk,pk⟩
  let F := C (valAt p P)⁻¹ * P
  refine ⟨F,?_,?_,?_⟩
  · have dp : P.totalDegree = 5 := by
      have step : f ∈ T.erase L := mem_erase.mpr ⟨ne.symm,ff⟩
      unfold P lp
      rw [partner_product (fun t ht => (hu t (lines t ht)).1)]
      unfold B
      rw [card_erase_of_mem step,card_erase_of_mem ll,cov.1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,dp])
  · simp only [F,map_mul,valAt,aeval_C]
    exact inv_mul_cancel₀ nz
  intro t ht tf tl
  simp only [F,map_mul,valAt,aeval_C]
  change (valAt p P)⁻¹ * valAt t P = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (inv_ne_zero nz),hu.zero lines ht,← erased cov ht tl]
  constructor
  · intro h
    obtain ⟨k,hk,tk⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨k,sub hk,tk⟩
  intro h
  obtain ⟨k,hk,tk⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨fun e => tf (e ▸ (show t ∈ k from tk)),hk⟩,tk⟩

theorem Eight.any (E : Eight X a b c d Z S f H)
    (hy : y ∈ active c f H ∪ active d f H) :
    IsCover X y (S y) ∧ a ∉ S y ∧ y ∉ a ∧ y ∉ b ∧ y ∉ H ∧ f ∈ S y := by
  rcases mem_union.mp hy with h|h
  · have yc := (mem_sdiff.mp h).1
    obtain ⟨_,ya,yb,_,_⟩ := E.frame.outside yc
    exact ⟨(E.first y yc).1,(E.first y yc).2.1,ya,yb,
      fun q => (mem_sdiff.mp h).2 (mem_union_right _ q),E.usersC y h⟩
  have yd := (mem_sdiff.mp h).1
  obtain ⟨_,ya,yb,_,_⟩ := E.frame.swap.outside yd
  exact ⟨(E.second y yd).1,(E.second y yd).2.1,ya,yb,
    fun q => (mem_sdiff.mp h).2 (mem_union_right _ q),E.usersD y h⟩

set_option maxHeartbeats 1100000 in
theorem Eight.joint (E : Eight X a b c d Z S f H)
    (hx : x ∈ active c f H) (hy : y ∈ active c f H ∪ active d f H) (xy : x ≠ y)
    (lx : L ∈ (S x).erase f) (ly : L ∈ (S y).erase f) :
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ valAt x Q ≠ 0 ∧
    ∀ t ∈ X, t ∉ a → t ∉ b → t ∉ f → t ∉ H → t ∉ L → t ≠ x → t ≠ y → valAt t Q = 0 := by
  have g := E.frame
  obtain ⟨xc,xo⟩ := mem_sdiff.mp hx
  obtain ⟨xX,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨fx,an,bn,_⟩ := E.first x xc
  obtain ⟨fy,ay,ya,yb,yh,yf⟩ := E.any hy
  obtain ⟨ne,lx'⟩ := mem_erase.mp lx
  obtain ⟨p,pa,pl,_⟩ := unique_hit fx g.la g.na xa an lx'
  obtain ⟨P,dp,p1,pp⟩ := reduced_sample fx g.la g.na xa an (E.usersC x hx) lx' ne pa pl
  obtain ⟨R,dr,r1,rr⟩ := reduced_sample fy g.la g.na ya ay yf (mem_erase.mp ly).2 ne pa pl
  have ll := fx.2.1 _ lx'
  have skips (u : Finset Point) (lu : IsLine X u) (nu : u.card=7) (avoid : u ∉ S x) :
      4 < (u \ (f ∪ L)).card := by
    have lf := lu.overlap E.lf (fun e => avoid (e.symm ▸ E.usersC x hx))
    have hl := lu.overlap ll (fun e => avoid (e.symm ▸ lx'))
    have n := card_sdiff_add_card_inter u (f ∪ L)
    rw [inter_union_distrib_left] at n
    have q := card_union_le (u ∩ f) (u ∩ L)
    omega
  have vz (t) (tX : t ∈ X) (tn : t ∉ f ∪ L) (tx : t ≠ x) (ty : t ≠ y) :
      valAt t (P - R) = 0 := by
    have tf : t ∉ f := fun h => tn (mem_union_left _ h)
    have tl : t ∉ L := fun h => tn (mem_union_right _ h)
    rw [map_sub,(pp t tX tf tl).mpr tx,(rr t tX tf tl).mpr ty,sub_self]
  have np : p ∉ a \ (f ∪ L) := fun h => (mem_sdiff.mp h).2 (mem_union_right _ pl)
  have sa : 5 < (insert p (a \ (f ∪ L))).card := by
    rw [card_insert_of_notMem np]
    have := skips a g.la g.na an
    omega
  have za (t) (ht : t ∈ insert p (a \ (f ∪ L))) : valAt t (P - R) = 0 := by
    rcases mem_insert.mp ht with rfl | h
    · rw [map_sub,p1,r1,sub_self]
    obtain ⟨ta,tn⟩ := mem_sdiff.mp h
    exact vz t (g.la.sub ta) tn (fun e => xa (e ▸ ta)) (fun e => ya (e ▸ ta))
  obtain ⟨_,A,da,oa⟩ := peel (n := 4) g.la (insert_subset pa sdiff_subset)
    ((totalDegree_sub _ _).trans (max_le dp dr)) sa za
  have zb (t) (ht : t ∈ b \ (f ∪ L)) : valAt t A = 0 := by
    obtain ⟨tb,tn⟩ := mem_sdiff.mp ht
    exact (oa _ (g.lb.sub tb) (disjoint_right.mp g.ab tb)).mpr
      (vz t (g.lb.sub tb) tn (fun e => xb (e ▸ tb)) (fun e => yb (e ▸ tb)))
  obtain ⟨_,B,db,ob⟩ := peel (n := 3) g.lb sdiff_subset da (skips b g.lb g.nb bn) zb
  have sh : 3 < (H \ L).card := by
    have h := E.lh.overlap ll (fun e => disjoint_left.mp E.ah pa (e.symm ▸ pl))
    have t := card_sdiff_add_card_inter H L
    have := E.nh
    omega
  have xh : x ∉ H := fun h => xo (mem_union_right _ h)
  have zh (t) (ht : t ∈ H \ L) : valAt t B = 0 := by
    obtain ⟨th,tn⟩ := mem_sdiff.mp ht
    have tx := E.lh.sub th
    rw [ob _ tx (disjoint_right.mp E.bh th),oa _ tx (disjoint_right.mp E.ah th)]
    exact vz t tx (fun h => (mem_union.mp h).elim (disjoint_right.mp E.fh th) tn)
      (fun e => xh (e ▸ th)) (fun e => yh (e ▸ th))
  obtain ⟨_,Q,dq,oq⟩ := peel (n := 2) E.lh sdiff_subset db sh zh
  refine ⟨Q,dq,?_,?_⟩
  · have xf : x ∉ f := fun h => xo (mem_union_left _ h)
    have xl := avoid_user E.first xc lx'
    rw [Ne,oq _ xX xh,ob _ xX xb,oa _ xX xa,map_sub,(rr x xX xf xl).mpr xy,sub_zero]
    exact fun h => (pp x xX xf xl).mp h rfl
  intro t tx ta tb tf th tl tX tY
  rw [oq _ tx th,ob _ tx tb,oa _ tx ta]
  exact vz t tx (fun h => (mem_union.mp h).elim tf tl) tX tY

theorem Eight.share (E : Eight X a b c d Z S f H)
    (hx : x ∈ active c f H) (hy : y ∈ active c f H ∪ active d f H) (xy : x ≠ y)
    (lx : L ∈ (S x).erase f) (ly : L ∈ (S y).erase f) : (active c f H ∩ L).Nonempty := by
  obtain ⟨Q,dq,nq,o⟩ := E.joint hx hy xy lx ly
  have g := E.frame
  have xc := (mem_sdiff.mp hx).1
  have xX := g.lc.sub xc
  by_contra em
  have noL (t) (ht : t ∈ active c f H) : t ∉ L :=
    fun h => em ⟨t,mem_inter.mpr ⟨ht,h⟩⟩
  have vanish (t) (ht : t ∈ active c f H) (tx : t ≠ x) (ty : t ≠ y) : valAt t Q = 0 := by
    obtain ⟨tc,tn⟩ := mem_sdiff.mp ht
    obtain ⟨tz,ta,tb,_,_⟩ := g.outside tc
    exact o t tz ta tb (fun h => tn (mem_union_left _ h)) (fun h => tn (mem_union_right _ h))
      (noL t ht) tx ty
  rcases mem_union.mp hy with yc | yd
  · have many : 2 < (active d f H \ L).card := by
      have lt := (E.first x xc)
      have ll := lt.1.2.1 _ (mem_erase.mp lx).2
      have low := g.ld.overlap ll (fun e => lt.2.2.2 (e.symm ▸ (mem_erase.mp lx).2))
      have sm := card_le_card (show active d f H ∩ L ⊆ d ∩ L from inter_subset_inter sdiff_subset (Subset.refl _))
      have cnt := card_sdiff_add_card_inter (active d f H) L
      have := E.dsize
      omega
    have off (t) (ht : t ∈ active d f H \ L) : valAt t Q = 0 := by
      obtain ⟨td,tl⟩ := mem_sdiff.mp ht
      obtain ⟨td,tn⟩ := mem_sdiff.mp td
      obtain ⟨tz,ta,tb,tc,_⟩ := g.swap.outside td
      exact o t tz ta tb (fun h => tn (mem_union_left _ h)) (fun h => tn (mem_union_right _ h))
        tl (fun h => tc (h.symm ▸ xc)) (fun h => tc (h.symm ▸ (mem_sdiff.mp yc).1))
    obtain ⟨_,P,dp,ep⟩ := peel (n := 1) g.ld (sdiff_subset.trans sdiff_subset) dq many off
    have cnt : 1 < (active c f H \ {x,y}).card := by
      have t := card_sdiff_add_card_inter (active c f H) {x,y}
      have n := card_le_card (show active c f H ∩ {x,y} ⊆ {x,y} from inter_subset_right)
      rw [card_pair xy] at n
      have := E.csize
      omega
    have van (t) (ht : t ∈ active c f H \ {x,y}) : valAt t P = 0 := by
      obtain ⟨h,n⟩ := mem_sdiff.mp ht
      obtain ⟨tx,_,_,td,_⟩ := g.outside (mem_sdiff.mp h).1
      simp only [mem_insert,mem_singleton,not_or] at n
      exact (ep _ tx td).mpr (vanish _ h n.1 n.2)
    exact nq ((ep _ xX (disjoint_left.mp g.cd xc)).mp
      ((peel (n := 0) g.lc (sdiff_subset.trans sdiff_subset) dp cnt van).1 _ xc))
  have cnt : 2 < ((active c f H).erase x).card := by rw [card_erase_of_mem hx,E.csize];decide
  have van (t) (ht : t ∈ (active c f H).erase x) : valAt t Q = 0 := by
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    exact vanish _ h ne (fun eq => disjoint_left.mp g.cd (mem_sdiff.mp h).1 (eq.symm ▸ (mem_sdiff.mp yd).1))
  exact nq ((peel (n := 1) g.lc ((erase_subset _ _).trans sdiff_subset) dq cnt van).1 _ xc)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p : Point}

abbrev family (c d f H : Finset Point) := active c f H ∪ active d f H
def rows (S : Point → Finset (Finset Point)) (f : Finset Point) (x : Point) := (S x).erase f
def deck (S : Point → Finset (Finset Point)) (c d f H : Finset Point) :=
  (family c d f H).biUnion (rows S f)

theorem Eight.no_own (E : Eight X a b c d Z S f H) (hx : x ∈ active c f H)
    (hy : y ∈ family c d f H) (xy : x ≠ y) (lx : L ∈ rows S f x)
    (ly : L ∈ rows S f y) (pc : p ∈ c) (ph : p ∈ H) : p ∉ L := by
  intro pl
  obtain ⟨t,ht⟩ := E.share hx hy xy lx ly
  obtain ⟨tc,tl⟩ := mem_inter.mp ht
  have th : t ∉ H := fun h => (mem_sdiff.mp tc).2 (mem_union_right _ h)
  have lc := E.frame.lc
  have fx := E.first _ (mem_sdiff.mp hx).1
  have ne : c ≠ L := fun e => avoid_user E.first (mem_sdiff.mp hx).1 (mem_erase.mp lx).2
    (e ▸ (mem_sdiff.mp hx).1)
  have eq := card_le_one.mp (lc.overlap (fx.1.2.1 _ (mem_erase.mp lx).2) ne)
    p (mem_inter.mpr ⟨pc,pl⟩) t (mem_inter.mpr ⟨(mem_sdiff.mp tc).1,tl⟩)
  exact th (eq ▸ ph)

theorem Eight.not_all (E : Eight X a b c d Z S f H) (L : Finset Point) :
    ¬ ∀ x ∈ active c f H, L ∈ rows S f x := by
  intro all
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (active c f H).card by rw [E.csize];decide)
  obtain ⟨t,ht⟩ := E.share hx (mem_union_left _ hy) xy (all _ hx) (all _ hy)
  obtain ⟨tc,tl⟩ := mem_inter.mp ht
  exact avoid_user E.first (mem_sdiff.mp tc).1 (mem_erase.mp (all _ tc)).2 tl

theorem Eight.demand (E : Eight X a b c d Z S f H) (hx : x ∈ family c d f H) :
    (rows S f x).card = 6 ∧ a \ f ⊆ (rows S f x).biUnion id ∧
      b \ f ⊆ (rows S f x).biUnion id ∧ H ⊆ (rows S f x).biUnion id := by
  obtain ⟨cov,_,xa,xb,xh,fx⟩ := E.any hx
  refine ⟨?_,?_,?_,?_⟩
  · unfold rows
    rw [card_erase_of_mem fx,cov.1]
  · intro t ht
    obtain ⟨ta,tf⟩ := mem_sdiff.mp ht
    exact (erased cov (E.frame.la.sub ta) tf).mpr (fun e => xa (e ▸ ta))
  · intro t ht
    obtain ⟨tb,tf⟩ := mem_sdiff.mp ht
    exact (erased cov (E.frame.lb.sub tb) tf).mpr (fun e => xb (e ▸ tb))
  intro t ht
  exact (erased cov (E.lh.sub ht) (disjoint_right.mp E.fh ht)).mpr (fun e => xh (e ▸ ht))

theorem Eight.touch (E : Eight X a b c d Z S f H) (hx : x ∈ family c d f H)
    (lx : L ∈ rows S f x) {R A : Finset Point} (inc : A ⊆ R) (lr : IsLine X R)
    (rc : A.card = 6) (avoid : R ∉ S x) (cov : A ⊆ (rows S f x).biUnion id) :
    (L ∩ A).Nonempty := by
  by_contra empty
  have sz := (E.demand hx).1
  let Q := (rows S f x).erase L
  have tgt : A ⊆ Q.biUnion (fun K => R ∩ K) := by
    intro t ht
    obtain ⟨M,hm,tm⟩ := mem_biUnion.mp (cov ht)
    have ne : M ≠ L := fun e => empty ⟨t,mem_inter.mpr ⟨e ▸ (show t ∈ M from tm),ht⟩⟩
    exact mem_biUnion.mpr ⟨M,mem_erase.mpr ⟨ne,hm⟩,mem_inter.mpr ⟨inc ht,tm⟩⟩
  have limit : ∀ M ∈ Q, (R ∩ M).card ≤ 1 := by
    intro M hm
    have sm := mem_of_mem_erase (mem_of_mem_erase hm)
    exact lr.overlap ((E.any hx).1.2.1 _ sm) (fun e => avoid (e.symm ▸ sm))
  have n := (card_le_card tgt).trans (card_biUnion_le_card_mul Q _ 1 limit)
  unfold Q at n
  rw [card_erase_of_mem lx,sz,rc] at n
  omega

theorem Eight.left_size (E : Eight X a b c d Z S f H) : (a \ f).card = 6 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (active c f H).card by rw [E.csize];decide)
  obtain ⟨cov,an,xa,_,_,fx⟩ := E.any (mem_union_left _ hx)
  obtain ⟨t,ta,tf,_⟩ := unique_hit cov E.frame.la E.frame.na xa an fx
  have hi := card_sdiff_add_card_inter a f
  have n := E.frame.la.overlap E.lf (fun e => an (e.symm ▸ fx))
  have low := card_pos.mpr (show (a ∩ f).Nonempty from ⟨t,mem_inter.mpr ⟨ta,tf⟩⟩)
  have := E.frame.na
  omega

theorem Eight.right_info (E : Eight X a b c d Z S f H) :
    ∀ x ∈ family c d f H, b ∉ S x := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact (E.first _ (mem_sdiff.mp h).1).2.2.1
  exact (E.second _ (mem_sdiff.mp h).1).2.2.1

theorem Eight.right_size (E : Eight X a b c d Z S f H) : (b \ f).card = 6 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (active c f H).card by rw [E.csize];decide)
  obtain ⟨cov,_,_,xb,_,fx⟩ := E.any (mem_union_left _ hx)
  have bn := E.right_info x (mem_union_left _ hx)
  obtain ⟨t,tb,tf,_⟩ := unique_hit cov E.frame.lb E.frame.nb xb bn fx
  have hi := card_sdiff_add_card_inter b f
  have n := E.frame.lb.overlap E.lf (fun e => bn (e.symm ▸ fx))
  have low := card_pos.mpr (show (b ∩ f).Nonempty from ⟨t,mem_inter.mpr ⟨tb,tf⟩⟩)
  have := E.frame.nb
  omega

theorem Eight.hits (E : Eight X a b c d Z S f H)
    (l : Finset Point) (hl : l ∈ deck S c d f H) :
    IsLine X l ∧ (l ∩ (a \ f)).Nonempty ∧ (l ∩ (b \ f)).Nonempty ∧ (l ∩ H).Nonempty := by
  obtain ⟨t,ht,lt⟩ := mem_biUnion.mp hl
  obtain ⟨_,ca,cb,ch⟩ := E.demand ht
  obtain ⟨cov,an,xa,_,_,_⟩ := E.any ht
  have no : H ∉ S t := by
    intro bad
    obtain ⟨z,za,zh,_⟩ := unique_hit cov E.frame.la E.frame.na xa an bad
    exact disjoint_left.mp E.ah za zh
  exact ⟨cov.2.1 l (mem_erase.mp lt).2,
    E.touch ht lt sdiff_subset E.frame.la E.left_size an ca,
    E.touch ht lt sdiff_subset E.frame.lb E.right_size (E.right_info _ ht) cb,
    E.touch ht lt (Subset.refl _) E.lh E.nh no ch⟩

theorem Eight.full (E : Eight X a b c d Z S f H)
    (pc : p ∈ c) (ph : p ∈ H) :
    ((deck S c d f H).filter fun l => p ∈ l).card = 6 := by
  let L := (deck S c d f H).filter fun l => p ∈ l
  have bound : L.card ≤ 6 := by
    have pick (l) (hl : l ∈ L) : ∃ t ∈ a \ f, t ∈ l := by
      obtain ⟨t,ht⟩ := (E.hits l (mem_filter.mp hl).1).2.1
      exact ⟨t,(mem_inter.mp ht).2,(mem_inter.mp ht).1⟩
    choose! k hk lk using pick
    have sub : L.image k ⊆ a \ f := by
      intro t ht
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
      exact hk _ hl
    have inj : Set.InjOn k ↑L := by
      intro i hi j hj eq
      obtain ⟨it,ip⟩ := mem_filter.mp hi
      obtain ⟨jt,jp⟩ := mem_filter.mp hj
      by_contra ne
      have one := (E.hits _ it).1.overlap (E.hits _ jt).1 ne
      have tp := card_le_one.mp one (k i) (mem_inter.mpr ⟨lk i hi,eq.symm ▸ lk j hj⟩)
        p (mem_inter.mpr ⟨ip,jp⟩)
      exact disjoint_left.mp E.ah (mem_sdiff.mp (hk i hi)).1 (tp.symm ▸ ph)
    have n := card_le_card sub
    rw [card_image_iff.mpr inj,E.left_size] at n
    exact n
  have pick (x) (hx : x ∈ family c d f H) : ∃ K ∈ rows S f x, p ∈ K :=
    mem_biUnion.mp ((E.demand hx).2.2.2 ph)
  choose! k hk kp using pick
  have all (x) (hx : x ∈ family c d f H) : k x ∈ L :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hk x hx⟩,kp x hx⟩
  have disj (x) (hx : x ∈ active c f H) (y) (hy : y ∈ family c d f H)
      (eq : k x = k y) : x = y := by
    by_contra ne
    have m := mem_union_left (active d f H) hx
    exact E.no_own hx hy ne (hk x m) (eq.symm ▸ hk y hy) pc ph (kp x m)
  let C := (active c f H).image k
  let D := (active d f H).image k
  have inj : Set.InjOn k ↑(active c f H) :=
    fun x hx y hy => disj x hx y (mem_union_left _ hy)
  have size : C.card = 4 := by unfold C;rw [card_image_iff.mpr inj,E.csize]
  have dist : Disjoint C D := by
    apply disjoint_left.mpr
    intro l hl hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,eq⟩ := mem_image.mp hr
    have e := disj x hx y (mem_union_right _ hy) eq.symm
    exact disjoint_left.mp E.frame.cd (mem_sdiff.mp hx).1 (e.symm ▸ (mem_sdiff.mp hy).1)
  have two : 1 < D.card := by
    by_contra! few
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (active d f H).card by rw [E.dsize];decide)
    apply E.swap.not_all (k y)
    intro x hx
    have eq := card_le_one.mp few (k y) (mem_image_of_mem _ hy) (k x) (mem_image_of_mem _ hx)
    rw [eq]
    exact hk x (mem_union_right _ hx)
  have sub : C ∪ D ⊆ L := by
    intro l hl
    rcases mem_union.mp hl with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact all x (mem_union_left _ hx)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact all x (mem_union_right _ hx)
  have n := card_le_card sub
  rw [card_union_of_disjoint dist,size] at n
  change L.card = 6
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {z : Point}

set_option maxHeartbeats 1300000 in
theorem Frame.second_hit (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (xc : x ∈ c) (yc : y ∈ c) (xy : x ≠ y) (xf : f ∈ S x) (yf : f ∈ S y)
    (lx : L ∈ (S x).erase f) (ly : L ∈ (S y).erase f) :
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ valAt x Q ≠ 0 ∧
      ∀ t ∈ Z, t ∉ f → t ∉ L → valAt t Q = 0 := by
  obtain ⟨xX,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨fx,an,bn,dn⟩ := v x xc
  obtain ⟨fy,ay,_⟩ := v y yc
  obtain ⟨_,ya,yb,_⟩ := g.outside yc
  obtain ⟨ne,lx'⟩ := mem_erase.mp lx
  obtain ⟨p,pa,pl,_⟩ := unique_hit fx g.la g.na xa an lx'
  obtain ⟨P,dp,p1,pp⟩ := reduced_sample fx g.la g.na xa an (xf) lx' ne pa pl
  obtain ⟨R,dr,r1,rr⟩ := reduced_sample fy g.la g.na ya ay yf (mem_erase.mp ly).2 ne pa pl
  have ll := fx.2.1 _ lx'
  have skips (u : Finset Point) (lu : IsLine X u) (nu : u.card=7) (avoid : u ∉ S x) :
      4 < (u \ (f ∪ L)).card := by
    have lf := lu.overlap (fx.2.1 _ xf) (fun e => avoid (e.symm ▸ xf))
    have hl := lu.overlap ll (fun e => avoid (e.symm ▸ lx'))
    have n := card_sdiff_add_card_inter u (f ∪ L)
    rw [inter_union_distrib_left] at n
    have q := card_union_le (u ∩ f) (u ∩ L)
    omega
  have vz (t) (tX : t ∈ X) (tn : t ∉ f ∪ L) (tx : t ≠ x) (ty : t ≠ y) :
      valAt t (P - R) = 0 := by
    have tf : t ∉ f := fun h => tn (mem_union_left _ h)
    have tl : t ∉ L := fun h => tn (mem_union_right _ h)
    rw [map_sub,(pp t tX tf tl).mpr tx,(rr t tX tf tl).mpr ty,sub_self]
  have np : p ∉ a \ (f ∪ L) := fun h => (mem_sdiff.mp h).2 (mem_union_right _ pl)
  have sa : 5 < (insert p (a \ (f ∪ L))).card := by
    rw [card_insert_of_notMem np]
    have := skips a g.la g.na an
    omega
  have za (t) (ht : t ∈ insert p (a \ (f ∪ L))) : valAt t (P - R) = 0 := by
    rcases mem_insert.mp ht with rfl | h
    · rw [map_sub,p1,r1,sub_self]
    obtain ⟨ta,tn⟩ := mem_sdiff.mp h
    exact vz t (g.la.sub ta) tn (fun e => xa (e ▸ ta)) (fun e => ya (e ▸ ta))
  obtain ⟨_,A,da,oa⟩ := peel (n := 4) g.la (insert_subset pa sdiff_subset)
    ((totalDegree_sub _ _).trans (max_le dp dr)) sa za
  have zb (t) (ht : t ∈ b \ (f ∪ L)) : valAt t A = 0 := by
    obtain ⟨tb,tn⟩ := mem_sdiff.mp ht
    exact (oa _ (g.lb.sub tb) (disjoint_right.mp g.ab tb)).mpr
      (vz t (g.lb.sub tb) tn (fun e => xb (e ▸ tb)) (fun e => yb (e ▸ tb)))
  obtain ⟨_,B,db,ob⟩ := peel (n := 3) g.lb sdiff_subset da (skips b g.lb g.nb bn) zb
  have many : 3 < (d \ (f ∪ L)).card := by
    have df := g.ld.overlap (fx.2.1 _ xf) (fun h => dn (h.symm ▸ xf))
    have dl := g.ld.overlap ll (fun h => dn (h.symm ▸ lx'))
    have cnt := card_sdiff_add_card_inter d (f ∪ L)
    rw [inter_union_distrib_left] at cnt
    have := card_union_le (d ∩ f) (d ∩ L)
    have := g.nd
    omega
  have vd (t) (ht : t ∈ d \ (f ∪ L)) : valAt t B = 0 := by
    obtain ⟨td,tn⟩ := mem_sdiff.mp ht
    obtain ⟨tx,ta,tb,tc,_⟩ := g.swap.outside td
    rw [ob _ tx tb,oa _ tx ta]
    exact vz _ tx tn (fun h => tc (h.symm ▸ xc)) (fun h => tc (h.symm ▸ yc))
  obtain ⟨_,Q,dq,oq⟩ := peel (n := 2) g.ld sdiff_subset db many vd
  refine ⟨Q,dq,?_,?_⟩
  · have xo := avoid_user v xc xf
    have xl := avoid_user v xc lx'
    rw [Ne,oq _ xX (g.outside xc).2.2.2.1,ob _ xX xb,oa _ xX xa,map_sub,
      (rr x xX xo xl).mpr xy,sub_zero]
    exact fun h => (pp x xX xo xl).mp h rfl
  intro t tz tf tl
  have nx : t ≠ x := fun h => (g.outside xc).2.2.2.2 (h ▸ tz)
  have ny : t ≠ y := fun h => (g.outside yc).2.2.2.2 (h ▸ tz)
  rw [g.residual] at tz
  obtain ⟨tx,tn⟩ := mem_sdiff.mp tz
  simp only [mem_union,not_or] at tn
  rw [oq _ tx tn.2.2,ob _ tx tn.1.2,oa _ tx tn.1.1]
  exact vz _ tx (fun h => (mem_union.mp h).elim tf tl) nx ny

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {J : Finset Point} {z : Point}

theorem Frame.spare_three (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (ce : (c ∩ f).card = 1) (cc : (Users c S f).card = 2) :
    (spare c S f).card = 3 := by
    have gap : Disjoint (c ∩ Users c S f) (c ∩ f) := by
      apply disjoint_left.mpr
      intro t ht he
      obtain ⟨tc,us⟩ := mem_inter.mp ht
      exact avoid_user v tc (mem_filter.mp us).2 (mem_inter.mp he).2
    have cnt := card_sdiff_add_card_inter c (Users c S f ∪ f)
    have sub : Users c S f ⊆ c := filter_subset _ _
    rw [inter_union_distrib_left,card_union_of_disjoint gap,inter_eq_right.mpr sub,ce,g.nc] at cnt
    unfold spare
    omega

def rem15 (c d Z f : Finset Point) (S : Point → Finset (Finset Point)) :=
  (Z \ f) ∪ (spare c S f ∪ spare d S f)

theorem Frame.size15 (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (ze : (Z ∩ f).card = 1) (ce : (c ∩ f).card = 1) (de : (d ∩ f).card = 1)
    (cc : (Users c S f).card = 2) (dd : (Users d S f).card = 2) :
    (rem15 c d Z f S).card = 15 := by
  have gap : Disjoint (Z \ f) (spare c S f ∪ spare d S f) := by
    apply disjoint_left.mpr
    intro t ht hu
    have tz := (mem_sdiff.mp ht).1
    rcases mem_union.mp hu with h|h
    · exact (g.outside (mem_sdiff.mp h).1).2.2.2.2 tz
    exact (g.swap.outside (mem_sdiff.mp h).1).2.2.2.2 tz
  have t := card_sdiff_add_card_inter Z f
  rw [g.ten,ze] at t
  unfold rem15
  rw [card_union_of_disjoint gap,
    card_union_of_disjoint (g.cd.mono (show spare c S f ⊆ c from sdiff_subset)
      (show spare d S f ⊆ d from sdiff_subset)),g.spare_three v ce cc,g.swap.spare_three w de dd]
  omega

theorem Frame.rem15_off (g : Frame X a b c d Z) (xc : x ∈ c) (fx : f ∈ S x)
    (ht : p ∈ rem15 c d Z f S) :
    p ∈ X ∧ p ∉ a ∧ p ∉ b ∧ p ∉ f ∧ p ≠ x := by
  rcases mem_union.mp ht with h|h
  · obtain ⟨pz,pf⟩ := mem_sdiff.mp h
    have px : p ≠ x := fun e => (g.outside xc).2.2.2.2 (e ▸ pz)
    rw [g.residual] at pz
    obtain ⟨pt,pn⟩ := mem_sdiff.mp pz
    simp only [mem_union,not_or] at pn
    exact ⟨pt,pn.1.1,pn.1.2,pf,px⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨pc,pn⟩ := mem_sdiff.mp h
    obtain ⟨pt,pa,pb,_⟩ := g.outside pc
    exact ⟨pt,pa,pb,fun e => pn (mem_union_right _ e),fun e =>
      pn (mem_union_left _ (mem_filter.mpr ⟨pc,e.symm ▸ fx⟩))⟩
  obtain ⟨pd,pn⟩ := mem_sdiff.mp h
  obtain ⟨pt,pa,pb,pc,_⟩ := g.swap.outside pd
  exact ⟨pt,pa,pb,fun e => pn (mem_union_right _ e),fun e => pc (e.symm ▸ xc)⟩

theorem Frame.row_slots (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (xc : x ∈ c) (fx : f ∈ S x) (lx : L ∈ S x) :
    (L ∩ rem15 c d Z f S).card + 2 ≤ L.card := by
  obtain ⟨cov,an,bn,_⟩ := v _ xc
  obtain ⟨_,xa,xb,_⟩ := g.outside xc
  obtain ⟨i,ia,il,_⟩ := unique_hit cov g.la g.na xa an lx
  obtain ⟨j,jb,jl,_⟩ := unique_hit cov g.lb g.nb xb bn lx
  let R := L ∩ rem15 c d Z f S
  have ni : i ∉ R := fun h => (g.rem15_off xc fx (mem_inter.mp h).2).2.1 ia
  have nj : j ∉ R := fun h => (g.rem15_off xc fx (mem_inter.mp h).2).2.2.1 jb
  have ij : i ≠ j := fun h => disjoint_left.mp g.ab ia (h.symm ▸ jb)
  have sub : insert i (insert j R) ⊆ L := insert_subset il (insert_subset jl inter_subset_left)
  have := card_le_card sub
  rw [card_insert_of_notMem (by simp [ij,ni]),card_insert_of_notMem nj] at this
  exact this

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e H J B : Finset Point} {S : Point → Finset (Finset Point)}
  {p q r : Point} (E : Quad X a b c d Z e S)
include E

theorem Quad.seven : (Z \ e).card = 7 := by
  have cnt := card_sdiff_add_card_inter Z e
  rw [E.frame.ten,E.ze] at cnt
  omega

theorem Quad.attain (hp : p ∈ four c d S e) :
    ∃ P : DSpace 3, P ∈ I (Z \ e) 3 ∧ valAt p P.val ≠ 0 := by
  by_contra! zero
  have g := E.frame
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have force (t) (ht : t ∈ four c d S e) :
      ∃ L, IsLine X L ∧ t ∈ L ∧ ((Z \ e) ∩ L).card = 4 := by
    obtain ⟨tx,_,_,tz,te,_⟩ := E.out ht
    obtain ⟨L,ll,tl,num,gap⟩ := tight_line g.unique g.ten sub E.le E.ze tx tz te
      (fun P hP => E.common ht hp P hP (zero P hP))
    have eq : (Z \ e) ∩ L = Z ∩ L := by
      ext y
      rw [mem_inter,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,disjoint_left.mp gap (mem_inter.mpr h)⟩,h.2⟩⟩
    exact ⟨L,ll,tl,eq.symm ▸ num⟩
  obtain ⟨L,ll,_,cl⟩ := force _ hp
  have bad : ¬ four c d S e ⊆ L := by
    intro hl
    have h := E.two ll
    rw [inter_eq_left.mpr hl,E.size] at h
    contradiction
  obtain ⟨t,ht,tl⟩ := not_subset.mp bad
  obtain ⟨J,lj,tj,cj⟩ := force _ ht
  have cap := ll.overlap lj (fun eq => tl (eq.symm ▸ tj))
  have n := LinearMap.finrank_le_finrank_of_injective (restrict_away (d := 0)
    (restrict_away (d := 1) (restrict_away (d := 2) g.unique E.le) ll) lj)
  rw [dim_space,Module.finrank_pi,Fintype.card_coe] at n
  have a := card_sdiff_add_card_inter (Z \ e) L
  have b := card_sdiff_add_card_inter ((Z \ e) \ L) J
  have h := card_sdiff_add_card_inter ((Z \ e) ∩ J) L
  have eq : ((Z \ e) \ L) ∩ J = ((Z \ e) ∩ J) \ L := by
    ext z; simp only [mem_inter,mem_sdiff];tauto
  rw [eq] at b
  have le : (((Z \ e) ∩ J) ∩ L).card ≤ 1 := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter_left inter_subset_right)).trans cap
  have := E.seven
  omega

theorem Quad.hit_bound (lh : IsLine X H) (hp : p ∈ four c d S e) (ph : p ∈ H) :
    ((Z \ e) ∩ H).card ≤ 3 := by
  obtain ⟨P,hP,nP⟩ := E.attain hp
  by_contra! big
  have all := (peel (n := 2) lh inter_subset_right (deg_mem P) big
    (fun t ht => mem_I.mp hP t (mem_inter.mp ht).1)).1
  exact nP (all p ph)

theorem Quad.rank :
    finrank ℝ (I ((Z \ e) ∪ four c d S e) 4) ≤ 5 := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (four c d S e).card by rw [E.size];decide)
  let A := (four c d S e).erase r
  let V := A ∪ (Z \ e)
  have out : Disjoint A (Z \ e) := disjoint_left.mpr fun _ ha hz =>
    (E.out (mem_erase.mp ha).2).2.2.2.1 (mem_sdiff.mp hz).1
  have sep (p) (hp : p ∈ A) : CanSep 4 V p := by
    obtain ⟨ne,h⟩ := mem_erase.mp hp
    obtain ⟨P,hP,nP⟩ := E.attain h
    obtain ⟨L,ll,pn,hit⟩ := E.across h hr ne
    obtain ⟨u,hu⟩ := eqs_exist X
    refine ⟨P.val * form (u L),(totalDegree_mul ..).trans
      (Nat.add_le_add (deg_mem P) (form_degree _)),?_,?_⟩
    · rw [map_mul]
      exact mul_ne_zero nP (mt (hu.mem ll (E.out h).1).mp pn)
    intro t ht tp
    rw [map_mul,mul_eq_zero]
    rcases mem_union.mp ht with h|z
    · obtain ⟨tr,tf⟩ := mem_erase.mp h
      exact Or.inr ((hu.mem ll (E.out tf).1).mpr (hit t tf tp tr))
    exact Or.inl (mem_I.mp hP t z)
  have surj : Function.Surjective (samples V 4) := by
    intro v
    apply interpolate_users
    intro t _
    rcases mem_union.mp t.property with h|z
    · exact sep _ h
    obtain ⟨P,nP,vP⟩ := E.frame.basis (mem_sdiff.mp z).1
    exact tight_extend sep (disjoint_right.mp out z) z
      ⟨P.val,(deg_mem P).trans (by decide),nP,fun y hy => vP y (mem_sdiff.mp hy).1⟩
  have sz : V.card = 10 := by
    unfold V
    rw [card_union_of_disjoint out,E.seven]
    unfold A
    rw [card_erase_of_mem hr,E.size]
  have rank := (samples V 4).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi,Fintype.card_coe,sz,dim_space] at rank
  have sub : I ((Z \ e) ∪ four c d S e) 4 ≤ I V 4 := by
    intro P hp
    apply mem_I.mpr
    intro t ht
    apply mem_I.mp hp
    exact (mem_union.mp ht).elim (fun h => mem_union_right _ (mem_erase.mp h).2) (mem_union_left _)
  refine (Submodule.finrank_mono sub).trans ?_
  change finrank ℝ (LinearMap.ker (samples V 4)) ≤ 5
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z e H J : Finset Point} {S : Point → Finset (Finset Point)}
  (E : Quad X a b c d Z e S)
include E

theorem Quad.pencil :
    ∃ (P Q : DSpace 3) (x : Point), valAt x P.val ≠ 0 ∧ valAt x Q.val = 0 ∧ Q.val ≠ 0 ∧
      P ∈ I ((Z \ e) ∪ four c d S e) 3 ∧ Q ∈ I ((Z \ e) ∪ four c d S e) 3 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (four c d S e).card by rw [E.size];decide)
  let T := insert p (Z \ e)
  let K := I T 3
  have dim : 2 ≤ finrank ℝ K := by
    have size : T.card = 8 := by
      have miss : p ∉ Z \ e := fun h => (E.out hp).2.2.2.1 (mem_sdiff.mp h).1
      unfold T
      rw [card_insert_of_notMem miss,E.seven]
    have rank := (samples T 3).finrank_range_add_finrank_ker
    have bd := (LinearMap.range (samples T 3)).finrank_le
    rw [Module.finrank_pi,Fintype.card_coe,size] at bd
    rw [dim_space] at rank
    change 2 ≤ finrank ℝ (LinearMap.ker (samples T 3))
    omega
  have inside : K ≤ I ((Z \ e) ∪ four c d S e) 3 := by
    intro P hP
    have spec := mem_I.mp (show P ∈ I T 3 from hP)
    have z : P ∈ I (Z \ e) 3 := mem_I.mpr fun t ht => spec t (mem_insert_of_mem ht)
    apply mem_I.mpr
    intro t ht
    exact (mem_union.mp ht).elim (mem_I.mp z t) (fun h => E.common h hp P z (spec p (mem_insert_self ..)))
  have inst : Nontrivial ↥K := finrank_pos_iff.mp (show 0 < finrank ℝ K by omega)
  obtain ⟨P,nP⟩ := exists_ne (0 : ↥K)
  have nz : ∃ x ∈ Z, valAt x P.val.val ≠ 0 := by
    by_contra! van
    apply nP
    apply Subtype.ext
    apply E.frame.unique
    change samples Z 3 P.val = samples Z 3 0
    rw [map_zero]
    exact funext fun x => van x.val x.property
  obtain ⟨x,_,nx⟩ := nz
  let L := (samples {x} 3).comp K.subtype
  have ni : ¬ Function.Injective L := by
    intro h
    have bd := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Fintype.card_coe,card_singleton] at bd
    omega
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨A,B,hAB,ne⟩ := ni
  let Q : ↥K := A - B
  have hQ : valAt x Q.val.val = 0 := by
    change valAt x (A.val.val - B.val.val) = 0
    rw [map_sub,sub_eq_zero]
    exact congrFun hAB ⟨x,mem_singleton_self _⟩
  have nQ : Q ≠ 0 := sub_ne_zero.mpr ne
  refine ⟨P.val,Q.val,x,nx,hQ,?_,inside P.property,inside Q.property⟩
  exact fun z => nQ (Subtype.ext (Subtype.ext z))

theorem Quad.conic :
    ∃ (P : Curve) (r : Point), P ≠ 0 ∧ P.totalDegree = 2 ∧ r ∈ Z \ e ∧
      valAt r P ≠ 0 ∧ (∀ t ∈ Z \ e, t ≠ r → valAt t P = 0) ∧
      (∀ t ∈ four c d S e, valAt t P = 0) := by
  obtain ⟨P,Q,x,nx,qx,nQ,hP,hQ⟩ := E.pencil
  have nP : P.val ≠ 0 := fun z => nx (by rw [z,map_zero])
  have inj := restrict_away (d := 2) E.frame.unique E.le
  have nonzero (F : Curve) (nz : F ≠ 0) (small : F.totalDegree ≤ 2) :
      ∃ t ∈ Z \ e, valAt t F ≠ 0 := by
    by_contra! noth
    let G : DSpace 2 := ⟨F,(mem_restrictTotalDegree _ _ _).mpr small⟩
    have eq : G = 0 := by
      apply inj
      rw [map_zero]
      exact funext fun t => noth t.val t.property
    exact nz (congrArg Subtype.val eq)
  have dq : Q.val.totalDegree = 3 := by
    have dQ := deg_mem Q
    by_contra wrong
    obtain ⟨t,ht,n⟩ := nonzero Q.val nQ (by omega)
    exact n (mem_I.mp hQ t (mem_union_left _ ht))
  obtain ⟨A,B,nA,_,dA,dB,rel⟩ := tight_cubic_relation nP nQ (deg_mem P) dq.le
    (mem_I.mp hP) (mem_I.mp hQ) E.rank
  obtain ⟨F,nF,dF,one⟩ := tight_conic_base nQ dq nx qx nA dA dB rel (mem_I.mp hP) (mem_I.mp hQ)
  obtain ⟨r,hr,nr⟩ := nonzero F nF dF.le
  have zero (t) (ht : t ∈ (Z \ e) ∪ four c d S e) (tr : t ≠ r) : valAt t F = 0 := by
    by_contra bad
    exact tr (card_le_one.mp one t (mem_filter.mpr ⟨ht,bad⟩)
      r (mem_filter.mpr ⟨mem_union_left _ hr,nr⟩))
  exact ⟨F,r,nF,dF,hr,nr,fun t ht => zero t (mem_union_left _ ht),
    fun t ht => zero t (mem_union_right _ ht) (fun eq =>
      (E.out ht).2.2.2.1 (eq.symm ▸ (mem_sdiff.mp hr).1))⟩

theorem Quad.shape :
    ∃ H J, IsLine X H ∧ IsLine X J ∧ ((Z \ e) ∩ H).card = 3 ∧
      ((Z \ e) ∩ J).card = 3 ∧ Disjoint ((Z \ e) ∩ H) J ∧
      (Z \ (e ∪ (H ∪ J))).card = 1 ∧ four c d S e ⊆ H ∪ J := by
  obtain ⟨P,r,np,dp,hr,nr,off,zero⟩ := E.conic
  obtain ⟨H,J,lh,lj,test⟩ := E.frame.tight_split E.le np dp hr off
  have sub : four c d S e ⊆ H ∪ J := fun t ht => (test t (E.out ht).1).mp (zero t ht)
  have eq : (Z \ e) ∩ (H ∪ J) = (Z \ e).erase r := by
    ext t
    by_cases ht : t ∈ Z \ e
    · have tz := (mem_sdiff.mp ht).1
      rw [E.frame.residual] at tz
      rw [mem_inter,mem_erase,← test t (mem_sdiff.mp tz).1]
      exact ⟨fun h => ⟨fun same => nr (same ▸ h.2),ht⟩,fun h => ⟨ht,off _ ht h.1⟩⟩
    simp [ht]
  have six : ((Z \ e) ∩ (H ∪ J)).card = 6 := by rw [eq,card_erase_of_mem hr,E.seven]
  have meet : (four c d S e ∩ H).card + (four c d S e ∩ J).card ≥ 4 := by
    have cnt := card_union_le (four c d S e ∩ H) (four c d S e ∩ J)
    rw [← inter_union_distrib_left,inter_eq_left.mpr sub,E.size] at cnt
    exact cnt
  have := E.two lh
  have := E.two lj
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (four c d S e ∩ H).card by omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (four c d S e ∩ J).card by omega)
  have bh := E.hit_bound lh (mem_inter.mp hp).1 (mem_inter.mp hp).2
  have bj := E.hit_bound lj (mem_inter.mp hq).1 (mem_inter.mp hq).2
  have cnt := card_union_add_card_inter ((Z \ e) ∩ H) ((Z \ e) ∩ J)
  rw [← inter_union_distrib_left,six] at cnt
  refine ⟨H,J,lh,lj,by omega,by omega,?_,?_,sub⟩
  · have emp : ((Z \ e) ∩ H) ∩ ((Z \ e) ∩ J) = ∅ := card_eq_zero.mp (by omega)
    have dis := disjoint_iff_inter_eq_empty.mpr emp
    exact disjoint_left.mpr fun t ht tj =>
      disjoint_left.mp dis ht (mem_inter.mpr ⟨(mem_inter.mp ht).1,tj⟩)
  have size := card_sdiff_add_card_inter (Z \ e) (H ∪ J)
  have diff : Z \ (e ∪ (H ∪ J)) = (Z \ e) \ (H ∪ J) := by
    ext t; simp only [mem_sdiff,mem_union];tauto
  rw [diff]
  rw [six,E.seven] at size
  omega

omit E
theorem Frame.seven_half (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (lh : IsLine X H) (lj : IsLine X J)
    (zh : ((Z \ e) ∩ H).card = 3) (zj : ((Z \ e) ∩ J).card = 3)
    (cs : (spare c S e).card = 2) (sub : spare c S e ⊆ H ∪ J) :
    (c ∩ H).card = 1 ∧ (c ∩ J).card = 1 ∧ Disjoint (c ∩ H) J ∧
    Disjoint (c ∩ (H ∪ J)) e ∧ Users c S e = active c e (H ∪ J) := by
  have overlap (L) (ll : IsLine X L) (three : ((Z \ e) ∩ L).card = 3) : (c ∩ L).card ≤ 1 := by
    apply g.tight_overlap ll
    have b := card_le_card (show (Z \ e) ∩ L ⊆ Z ∩ L from inter_subset_inter_right sdiff_subset)
    omega
  have bh := overlap H lh zh
  have bj := overlap J lj zj
  have inc : spare c S e ⊆ c ∩ (H ∪ J) := subset_inter sdiff_subset sub
  have lo := card_le_card inc
  have cnt := card_union_add_card_inter (c ∩ H) (c ∩ J)
  rw [← inter_union_distrib_left] at cnt
  have eq := eq_of_subset_of_card_le inc (by omega)
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · have emp : (c ∩ H) ∩ (c ∩ J) = ∅ := card_eq_zero.mp (by omega)
    have dis := disjoint_iff_inter_eq_empty.mpr emp
    exact disjoint_left.mpr fun t ht tj =>
      disjoint_left.mp dis ht (mem_inter.mpr ⟨(mem_inter.mp ht).1,tj⟩)
  · rw [← eq]
    exact disjoint_left.mpr fun t ht te => (mem_sdiff.mp ht).2 (mem_union_right _ te)
  ext t
  constructor
  · intro ht
    obtain ⟨tc,et⟩ := mem_filter.mp ht
    apply mem_sdiff.mpr
    refine ⟨tc,fun h => (mem_union.mp h).elim (avoid_user v tc et) ?_⟩
    intro tj
    have bad : t ∈ spare c S e := by rw [eq]; exact mem_inter.mpr ⟨tc,tj⟩
    exact (mem_sdiff.mp bad).2 (mem_union_left _ ht)
  intro ht
  obtain ⟨tc,tn⟩ := mem_sdiff.mp ht
  by_contra no
  exact tn (mem_union_right _ (sub (mem_sdiff.mpr ⟨tc,fun h => (mem_union.mp h).elim no
    (fun te => tn (mem_union_left _ te))⟩)))

structure SplitSeven (X c d Z e H J : Finset Point) (S : Point → Finset (Finset Point)) : Prop where
  lh : IsLine X H
  lj : IsLine X J
  zh : ((Z \ e) ∩ H).card = 3
  zj : ((Z \ e) ∩ J).card = 3
  gap : Disjoint ((Z \ e) ∩ H) J
  rem : (Z \ (e ∪ (H ∪ J))).card = 1
  ch : (c ∩ H).card = 1
  cj : (c ∩ J).card = 1
  dh : (d ∩ H).card = 1
  dj : (d ∩ J).card = 1
  cgap : Disjoint (c ∩ H) J
  dgap : Disjoint (d ∩ H) J
  coff : Disjoint (c ∩ (H ∪ J)) e
  doff : Disjoint (d ∩ (H ∪ J)) e
  uc : Users c S e = active c e (H ∪ J)
  ud : Users d S e = active d e (H ∪ J)

theorem Frame.split_seven (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (le : IsLine X e) (ce : (c ∩ e).card = 1) (de : (d ∩ e).card = 1) (ze : (Z ∩ e).card = 3)
    (uc : (Users c S e).card = 3) (ud : (Users d S e).card = 3) :
    ∃ H J, SplitSeven X c d Z e H J S := by
  have E : Quad X a b c d Z e S :=
    ⟨g,v,w,le,ze,g.spare_count v ce uc,g.swap.spare_count w de ud⟩
  obtain ⟨H,J,lh,lj,zh,zj,gap,rem,sub⟩ := E.shape
  obtain ⟨ch,cj,cgap,coff,cu⟩ := g.seven_half v lh lj zh zj E.cs (subset_union_left.trans sub)
  obtain ⟨dh,dj,dgap,doff,du⟩ := g.swap.seven_half w lh lj zh zj E.ds (subset_union_right.trans sub)
  exact ⟨H,J,lh,lj,zh,zj,gap,rem,ch,cj,dh,dj,cgap,dgap,coff,doff,cu,du⟩

structure Trap (X Z H J F G K L : Finset Point)
    (z w r u v t i j k : Point) : Prop where
  lh : IsLine X H
  lj : IsLine X J
  lf : IsLine X F
  lg : IsLine X G
  lk : IsLine X K
  ll : IsLine X L
  hsize : (Z ∩ H).card = 4
  zm : z ∈ Z \ (H ∪ J)
  wm : w ∈ Z \ (H ∪ J)
  rm : r ∈ Z \ (H ∪ J)
  um : u ∈ (Z \ H) ∩ J
  vm : v ∈ (Z \ H) ∩ J
  tm : t ∈ (Z \ H) ∩ J
  im : i ∈ Z ∩ H
  jm : j ∈ Z ∩ H
  km : k ∈ Z ∩ H
  zw : z ≠ w
  zr : z ≠ r
  wr : w ≠ r
  uv : u ≠ v
  ut : u ≠ t
  vt : v ≠ t
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  lineF : z ∈ F ∧ w ∈ F ∧ Disjoint (Z ∩ F) (H ∪ J)
  lineG : z ∈ G ∧ u ∈ G ∧ i ∈ G
  lineK : w ∈ K ∧ v ∈ K ∧ j ∈ K
  lineL : r ∈ L ∧ t ∈ L ∧ k ∈ L

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

def jet (t p q r : Point) : DSpace 2 →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun F := ![valAt t F.val,valAt t (pderiv 0 F.val),valAt t (pderiv 1 F.val),
    valAt p F.val,valAt q F.val,valAt r F.val]
  map_add' F G := by ext i; fin_cases i <;> simp
  map_smul' u F := by ext i; fin_cases i <;> simp [map_smul]

def Doubled (t : Point) (P : Curve) : Prop :=
  valAt t P = 0 ∧ ∀ i, valAt t (pderiv i P) = 0

variable {t q : Point} {P Q : Curve}

theorem double_product (h : valAt t P = 0) (k : valAt t Q = 0) :
    Doubled t (P * Q) := by
  simp [Doubled,h,k]

theorem Doubled.mul (h : Doubled t Q) (P : Curve) : Doubled t (P * Q) := by
  simp [Doubled,h.1,h.2]

theorem Doubled.strip (h : Doubled t (P * Q)) (nz : valAt t P ≠ 0) : Doubled t Q := by
  have z := (mul_eq_zero.mp ((map_mul _ _ _).symm.trans h.1)).resolve_left nz
  refine ⟨z,fun i => ?_⟩
  have hh := h.2 i
  rw [pderiv_mul,map_add,map_mul,map_mul,z,mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left nz

theorem Doubled.sub (h : Doubled t P) (k : Doubled t Q) : Doubled t (P - Q) := by
  simp [Doubled,h.1,k.1,h.2,k.2]

set_option maxHeartbeats 1600000 in
theorem jet_inj (tx : t ∈ X) (px : p ∈ X) (qx : q ∈ X) (rx : r ∈ X)
    (ll : IsLine X L) (lk : IsLine X K) (lm : IsLine X M)
    (tl : t ∈ L) (tk : t ∈ K) (tm : t ∈ M)
    (pl : p ∈ L) (pk : p ∉ K) (pm : p ∉ M)
    (ql : q ∉ L) (qk : q ∈ K) (qm : q ∉ M)
    (rl : r ∉ L) (rk : r ∉ K) (rm : r ∈ M) :
    Function.Injective (jet t p q r) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
  swap
  · rw [dim_space,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨u,h⟩ := eqs_exist X
  let A := form (u L)
  let B := form (u K)
  let D := form (u M)
  have at0 : valAt t A = 0 := (h.mem ll tx).mpr tl
  have bt0 : valAt t B = 0 := (h.mem lk tx).mpr tk
  have dt0 : valAt t D = 0 := (h.mem lm tx).mpr tm
  have ap : valAt p A = 0 := (h.mem ll px).mpr pl
  have bq : valAt q B = 0 := (h.mem lk qx).mpr qk
  have dr : valAt r D = 0 := (h.mem lm rx).mpr rm
  have bp : valAt p B ≠ 0 := mt (h.mem lk px).mp pk
  have dp : valAt p D ≠ 0 := mt (h.mem lm px).mp pm
  have aq : valAt q A ≠ 0 := mt (h.mem ll qx).mp ql
  have dq : valAt q D ≠ 0 := mt (h.mem lm qx).mp qm
  have ar : valAt r A ≠ 0 := mt (h.mem ll rx).mp rl
  have br : valAt r B ≠ 0 := mt (h.mem lk rx).mp rk
  intro w
  let F := form (w 1,w 2,w 0 - w 1*t.1 - w 2*t.2)
  let i := (w 3 - valAt p F) / (valAt p B * valAt p D)
  let j := (w 4 - valAt q F) / (valAt q A * valAt q D)
  let k := (w 5 - valAt r F) / (valAt r A * valAt r B)
  let R := i • (B * D) + j • (A * D) + k • (A * B)
  have small (m n : Equation) (a : ℝ) : (a • (form m * form n)).totalDegree ≤ 2 :=
    (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans
      (Nat.add_le_add (form_degree _) (form_degree _)))
  have deg : R.totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (small _ _ _) (small _ _ _))) (small _ _ _))
  have dd : Doubled t R := by
    simp [Doubled,R,map_smul,at0,bt0,dt0]
  have ft : valAt t F = w 0 := by simp [F,form,valAt]
  have f0 : valAt t (pderiv 0 F) = w 1 := by
    simp [F,form,pderiv_X,valAt]
  have f1 : valAt t (pderiv 1 F) = w 2 := by
    simp [F,form,pderiv_X,valAt]
  refine ⟨⟨F+R,(mem_restrictTotalDegree _ _ _).mpr ((totalDegree_add _ _).trans
    (max_le ((form_degree _).trans (by decide)) deg))⟩,?_⟩
  ext a
  fin_cases a
  · change valAt t (F+R) = w 0
    rw [map_add,dd.1,add_zero,ft]
  · change valAt t (pderiv 0 (F+R)) = w 1
    rw [map_add,map_add,dd.2,add_zero,f0]
  · change valAt t (pderiv 1 (F+R)) = w 2
    rw [map_add,map_add,dd.2,add_zero,f1]
  · change valAt p (F+R) = w 3
    simp only [R,map_add,map_smul,map_mul,ap,smul_eq_mul,zero_mul,mul_zero,add_zero,i,
      div_mul_cancel₀ _ (mul_ne_zero bp dp)]
    ring
  · change valAt q (F+R) = w 4
    simp only [R,map_add,map_smul,map_mul,bq,smul_eq_mul,zero_mul,mul_zero,add_zero,zero_add,j,
      div_mul_cancel₀ _ (mul_ne_zero aq dq)]
    ring
  change valAt r (F+R) = w 5
  simp only [R,map_add,map_smul,map_mul,dr,smul_eq_mul,mul_zero,zero_add,k,
    div_mul_cancel₀ _ (mul_ne_zero ar br)]
  ring

def Multiple (T : Finset (Finset Point)) (L : Finset Point) (t : Point) : Prop :=
  ∃ K M, K ∈ T.erase L ∧ M ∈ T.erase L ∧ K ≠ M ∧ t ∈ K ∧ t ∈ M

variable {A : Finset Point} {T : Finset (Finset Point)}
theorem jet_sample (cover : IsCover A x T) (ha : IsLine A a) (sa : a.card = 7)
    (xa : x ∉ a) (na : a ∉ T) (ls : L ∈ T) (pa : p ∈ a) (pl : p ∈ L) (tx : t ∈ A)
    (double : Multiple T L t) :
    ∃ F : Curve, F.totalDegree ≤ 6 ∧ valAt p F = 1 ∧
    (∀ z ∈ a, z ≠ p → valAt z F = 0) ∧
    (∀ z ∈ A, valAt z F = 0 ↔ z ∈ (T.erase L).biUnion id) ∧ Doubled t F := by
  obtain ⟨_,_,_,ua⟩ := unique_hit cover ha sa xa na ls
  have line := cover.2.1 L ls
  obtain ⟨u,hu⟩ := eqs_exist A
  have lines : ∀ t ∈ T.erase L, IsLine A t := fun t ht => cover.2.1 t (mem_of_mem_erase ht)
  let P := lp u (T.erase L)
  have nz : valAt p P ≠ 0 := fun z => (ua p pa).mpr pl ((hu.zero lines (ha.sub pa)).mp z)
  let F := C (valAt p P)⁻¹ * P
  have test (z) (hz : z ∈ A) : valAt z F = 0 ↔ z ∈ (T.erase L).biUnion id := by
    simp only [F,map_mul,valAt,aeval_C]
    change (valAt p P)⁻¹ * valAt z P = 0 ↔ _
    rw [mul_eq_zero,or_iff_right (inv_ne_zero nz)]
    exact hu.zero lines hz
  refine ⟨F,?_,?_,?_,test,?_⟩
  · have dp : P.totalDegree = 6 := by
      unfold P lp
      rw [partner_product (fun t ht => (hu t (lines t ht)).1),card_erase_of_mem ls,cover.1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,dp])
  · simp only [F,map_mul,valAt,aeval_C]
    exact inv_mul_cancel₀ nz
  · intro z za zp
    apply (test z (ha.sub za)).mpr
    by_contra zn
    exact zp (card_le_one.mp (ha.overlap line (fun eq => na (eq.symm ▸ ls)))
      z (mem_inter.mpr ⟨za,(ua z za).mp zn⟩) p (mem_inter.mpr ⟨pa,pl⟩))

  obtain ⟨K,M,kn,mn,ne,tk,tm⟩ := double
  apply Doubled.mul
  unfold P lp
  rw [← mul_prod_erase _ _ kn]
  apply double_product ((hu.mem (lines _ kn) tx).mpr tk)
  rw [map_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨ne.symm,mn⟩) ((hu.mem (lines _ mn) tx).mpr tm)

theorem jet_peel {R : Finset Point} {F : Curve} {n : ℕ} (tx : t ∈ A) (tn : t ∉ a) (zf : Doubled t F) (line : IsLine A a) (sub : R ⊆ a)
    (deg : F.totalDegree ≤ n+1) (sz : n+1 < R.card) (zero : ∀ y ∈ R, valAt y F = 0) :
    (∀ y ∈ a, valAt y F = 0) ∧ ∃ G : Curve, G.totalDegree ≤ n ∧ Doubled t G ∧
    ∀ y ∈ A, y ∉ a → (valAt y G = 0 ↔ valAt y F = 0) := by
  obtain ⟨u,hu,rfl⟩ := line
  obtain ⟨G,rfl⟩ := line_dvd_zeros hu deg sz (fun y hy => (mem_filter.mp (sub hy)).2) zero
  constructor
  · intro y hy
    rw [map_mul, (form_through u y).mpr (mem_filter.mp hy).2,zero_mul]
  refine ⟨G,?_,zf.strip (fun z => tn (mem_filter.mpr ⟨tx,(form_through u t).mp z⟩)),?_⟩
  · by_cases z : G = 0
    · simp [z]
    rw [totalDegree_mul_of_isDomain (form_ne_zero hu) z,form_deg hu] at deg
    omega
  · intro y hy hn
    have nz : valAt y (form u) ≠ 0 :=
      fun h => hn (mem_filter.mpr ⟨hy,(form_through u y).mp h⟩)
    rw [map_mul,mul_eq_zero,or_iff_right nz]

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {A a L M J : Finset Point} {S T : Finset (Finset Point)}
  {u : Finset Point → Equation} {x y p s t : Point}

theorem pencil_sample (hu : Eqs A u) (cover : IsCover A x S) (ha : IsLine A a) (sa : a.card = 7)
    (xa : x ∉ a) (na : a ∉ S) (ls : L ∈ S) (pa : p ∈ a) (pl : p ∈ L) :
    ∃ r : ℝ, r ≠ 0 ∧
    let F := C r * lp u (S.erase L)
    F.totalDegree ≤ 6 ∧ valAt p F = 1 ∧
    (∀ z ∈ a, z ≠ p → valAt z F = 0) ∧
    (∀ z ∈ A, valAt z F = 0 ↔ z ∈ (S.erase L).biUnion id) := by
  obtain ⟨_,_,_,ua⟩ := unique_hit cover ha sa xa na ls
  have line := cover.2.1 L ls
  have lines : ∀ t ∈ S.erase L, IsLine A t := fun t ht => cover.2.1 t (mem_of_mem_erase ht)
  let P := lp u (S.erase L)
  have nz : valAt p P ≠ 0 := fun z => (ua p pa).mpr pl ((hu.zero lines (ha.sub pa)).mp z)
  let F := C (valAt p P)⁻¹ * P
  have test (z) (hz : z ∈ A) : valAt z F = 0 ↔ z ∈ (S.erase L).biUnion id := by
    simp only [F,map_mul,valAt,aeval_C]
    change (valAt p P)⁻¹ * valAt z P = 0 ↔ _
    rw [mul_eq_zero,or_iff_right (inv_ne_zero nz)]
    exact hu.zero lines hz
  refine ⟨(valAt p P)⁻¹,inv_ne_zero nz,?_,?_,?_,test⟩
  · change F.totalDegree ≤ 6
    have dp : P.totalDegree = 6 := by
      unfold P lp
      rw [partner_product (fun t ht => (hu t (lines t ht)).1),card_erase_of_mem ls,cover.1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,dp])
  · change valAt p F = 1
    simp only [F,map_mul,valAt,aeval_C]
    exact inv_mul_cancel₀ nz
  · intro z za zp
    apply (test z (ha.sub za)).mpr
    by_contra zn
    exact zp (card_le_one.mp (ha.overlap line (fun eq => na (eq.symm ▸ ls)))
      z (mem_inter.mpr ⟨za,(ua z za).mp zn⟩) p (mem_inter.mpr ⟨pa,pl⟩))

theorem pencil_peel {R : Finset Point} {F : Curve} {n : ℕ} (line : IsLine A a) (sub : R ⊆ a)
    (deg : F.totalDegree ≤ n+1) (sz : n+1 < R.card) (zero : ∀ y ∈ R, valAt y F = 0) :
    ∃ G : Curve, G.totalDegree ≤ n ∧ (∀ y, valAt y G = 0 → valAt y F = 0) ∧
    ∀ y ∈ A, y ∉ a → (valAt y G = 0 ↔ valAt y F = 0) := by
  obtain ⟨u,hu,rfl⟩ := line
  obtain ⟨G,rfl⟩ := line_dvd_zeros hu deg sz (fun y hy => (mem_filter.mp (sub hy)).2) zero
  refine ⟨G,?_,?_,?_⟩
  · by_cases z : G = 0
    · simp [z]
    rw [totalDegree_mul_of_isDomain (form_ne_zero hu) z,form_deg hu] at deg
    omega
  · intro y hy
    rw [map_mul,hy,mul_zero]
  intro y hy hn
  have nz : valAt y (form u) ≠ 0 :=
    fun h => hn (mem_filter.mpr ⟨hy,(form_through u y).mp h⟩)
  rw [map_mul,mul_eq_zero,or_iff_right nz]

def skew (s t : Point) (z : ℝ) : Point :=
  ((s.1 + z * t.1) / (1+z),(s.2 + z * t.2) / (1+z))

theorem skew_apply (v : Equation) (z : ℝ) (nz : 1 + z ≠ 0) :
    valAt s (form v) + z * valAt t (form v) =
      (1+z)*valAt (skew s t z) (form v) := by
  simp only [form,valAt,map_add,map_mul,aeval_C,aeval_X,skew]
  simp
  field_simp
  ring

def project (u : Finset Point → Equation) (S : Finset (Finset Point)) (r : ℝ)
    (s t : Point) (z : ℝ) : ℝ :=
  r * ∏ M ∈ S, (valAt s (form (u M)) + z * valAt t (form (u M)))

theorem project_eq (u : Finset Point → Equation) (S : Finset (Finset Point)) (r : ℝ)
    (s t : Point) (z : ℝ) (nz : 1 + z ≠ 0) :
    project u S r s t z =
      (1+z)^S.card * valAt (skew s t z) (C r * lp u S) := by
  unfold project lp
  simp_rw [skew_apply _ z nz]
  rw [prod_mul_distrib, prod_const, map_mul,map_prod]
  simp [valAt]
  ring

theorem common_project {r q : ℝ}
    (size : S.card = T.card)
    (agree : ∀ z : ℝ, 1 + z ≠ 0 →
      valAt (skew s t z) (C r * lp u S) = valAt (skew s t z) (C q * lp u T)) (z : ℝ) :
    project u S r s t z = project u T q s t z := by
  have eq : Set.EqOn (project u S r s t) (project u T q s t) ({-1}ᶜ : Set ℝ) := by
    intro w hw
    have nz : 1 + w ≠ 0 := by
      change w ≠ -1 at hw
      intro e
      apply hw
      linarith
    rw [project_eq _ _ _ _ _ _ nz,project_eq _ _ _ _ _ _ nz,size,agree w nz]
  have ct (V : Finset (Finset Point)) (b : ℝ) : Continuous (project u V b s t) := by
    unfold project
    fun_prop
  exact eq.closure (ct S r) (ct T q) ((dense_compl_singleton (-1 : ℝ)) z)

theorem through_skew {v : Equation} (hs : through v s) (ht : through v t)
    (z : ℝ) (nz : 1 + z ≠ 0) : through v (skew s t z) := by
  apply (form_through _ _).mp
  apply (mul_eq_zero.mp (show (1+z)*valAt (skew s t z) (form v) = 0 from ?_)).resolve_left nz
  rw [← skew_apply _ z nz,(form_through v s).mpr hs,(form_through v t).mpr ht,mul_zero,add_zero]

theorem projected_hit {r q : ℝ} (nq : q ≠ 0) {z : ℝ}
    (eq : project u S r s t z = project u T q s t z)
    (l : L ∈ S) (root : valAt s (form (u L)) + z * valAt t (form (u L)) = 0) :
    ∃ M ∈ T, valAt s (form (u M)) + z * valAt t (form (u M)) = 0 := by
  unfold project at eq
  rw [prod_eq_zero l root,mul_zero] at eq
  exact prod_eq_zero_iff.mp ((mul_eq_zero.mp eq.symm).resolve_left nq)

theorem projected_unique (hu : Eqs A u)
    (lj : IsLine A J) (ls : s ∈ J) (lt : t ∈ J) (st : s ≠ t)
    (pa : p ∈ A) (pj : p ∉ J)
    (ll : IsLine A L) (lm : IsLine A M) (pl : p ∈ L) (pm : p ∈ M)
    (nl : t ∉ L) (nm : t ∉ M) {z : ℝ}
    (h : valAt s (form (u L)) + z * valAt t (form (u L)) = 0)
    (k : valAt s (form (u M)) + z * valAt t (form (u M)) = 0) : L = M := by
  let r := valAt t (form (u L))
  let q := valAt t (form (u M))
  have nr : r ≠ 0 := fun n => nl ((hu.mem ll (lj.sub lt)).mp n)
  have nq : q ≠ 0 := fun n => nm ((hu.mem lm (lj.sub lt)).mp n)
  let v : Equation := (q * (u L).1 - r * (u M).1,
    q * (u L).2.1 - r * (u M).2.1,q * (u L).2.2 - r * (u M).2.2)
  have test (x) : through v x ↔
      q * valAt x (form (u L)) - r * valAt x (form (u M)) = 0 := by
    simp [through,v,form,valAt]
    ring_nf
  have vo : through v p := by
    rw [test, (hu.mem ll pa).mpr pl, (hu.mem lm pa).mpr pm]
    ring
  have vt : through v t := by
    rw [test]
    change q * r - r * q = 0
    ring
  have vs : through v s := by
    rw [test]
    change _ + z * r = 0 at h
    change _ + z * q = 0 at k
    linear_combination q * h - r * k
  have all (x) : through v x := by
    by_cases pro : proper v
    · have line : IsLine A (lineSet A v) := ⟨v,pro,rfl⟩
      have ne : J ≠ lineSet A v := fun eq => pj (eq.symm ▸ (show p ∈ lineSet A v from
        mem_filter.mpr ⟨pa,vo⟩))
      have both (y) (yj : y ∈ J) (yz : through v y) : y ∈ J ∩ lineSet A v :=
        mem_inter.mpr ⟨yj,mem_filter.mpr ⟨lj.sub yj,yz⟩⟩
      exact (st (card_le_one.mp (lj.overlap line ne) _ (both s ls vs) _ (both t lt vt))).elim
    unfold proper at pro
    push Not at pro
    simpa only [through,pro.1,pro.2,zero_mul,zero_add] using vo
  ext x
  by_cases xa : x ∈ A
  · have e := (test x).mp (all x)
    rw [← hu.mem ll xa,← hu.mem lm xa]
    constructor
    · intro w
      rw [w,mul_zero,zero_sub,neg_eq_zero] at e
      exact (mul_eq_zero.mp e).resolve_left nr
    intro w
    rw [w,mul_zero,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left nq
  exact iff_of_false (fun h => xa (ll.sub h)) (fun h => xa (lm.sub h))

theorem projection_count {D : Finset (Finset Point)}
    (hu : Eqs A u) (lj : IsLine A J) (ls : s ∈ J) (lt : t ∈ J) (st : s ≠ t)
    (pa : p ∈ A) (pj : p ∉ J)
    (deckLines : ∀ L ∈ D, IsLine A L ∧ p ∈ L ∧ t ∉ L)
    (lines : ∀ M ∈ T, IsLine A M ∧ M ≠ J)
    (shared : ∀ L ∈ D, ∀ z : ℝ, valAt s (form (u L)) + z * valAt t (form (u L)) = 0 →
        ∃ M ∈ T, valAt s (form (u M)) + z * valAt t (form (u M)) = 0)
    (size : T.card = 6) (covered : t ∈ T.biUnion id) : D.card ≤ 5 := by
  let root := fun L => -valAt s (form (u L)) / valAt t (form (u L))
  have zero (L) (hl : L ∈ D) :
      valAt s (form (u L)) + root L * valAt t (form (u L)) = 0 := by
    obtain ⟨ll,_,tl⟩ := deckLines L hl
    have nz : valAt t (form (u L)) ≠ 0 := fun h => tl ((hu.mem ll (lj.sub lt)).mp h)
    unfold root
    rw [div_mul_cancel₀ _ nz,add_neg_cancel]
  have pick (L) (hl : L ∈ D) : ∃ M ∈ T,
      valAt s (form (u M)) + root L * valAt t (form (u M)) = 0 := shared L hl _ (zero _ hl)
  choose! k hk valid using pick
  have miss (L) (hl : L ∈ D) : t ∉ k L := by
    intro hit
    obtain ⟨lk,ne⟩ := lines _ (hk _ hl)
    have v := valid L hl
    rw [(hu.mem lk (lj.sub lt)).mpr hit,mul_zero,add_zero] at v
    exact st (card_le_one.mp (lk.overlap lj ne)
      _ (mem_inter.mpr ⟨(hu.mem lk (lj.sub ls)).mp v,ls⟩) _ (mem_inter.mpr ⟨hit,lt⟩))
  obtain ⟨N,hn,tn⟩ := mem_biUnion.mp covered
  have sz : (T.erase N).card ≤ 5 := by rw [card_erase_of_mem hn,size]
  refine (card_le_card_of_injOn k ?_ ?_).trans sz
  · intro L hl
    exact mem_erase.mpr ⟨fun e => miss L hl (e.symm ▸ (show t ∈ N from tn)),hk L hl⟩
  intro L hl M hm eq
  obtain ⟨ll,pl,nl⟩ := deckLines _ hl
  obtain ⟨lm,pm,nm⟩ := deckLines _ hm
  have nz : valAt t (form (u (k M))) ≠ 0 := fun h =>
    miss M hm ((hu.mem (lines _ (hk _ hm)).1 (lj.sub lt)).mp h)
  have a := valid L hl
  have b := valid M hm
  rw [eq] at a
  have e : root L = root M := mul_right_cancel₀ nz (by linarith)
  have z := zero L hl
  rw [e] at z
  exact projected_unique hu lj ls lt st pa pj ll lm pl pm nl nm z (zero M hm)

end
end OMA.S_g_gasca_maeztu_7.Sparse

/-!
Projective chart calculations adapted from the additive and multiplicative
three-carrier proof of @drdedge for the degree-seven Gasca–Maeztu problem.
-/
namespace ChainSix
open Finset
open scoped Classical
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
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
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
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
def ev (u : Equation) (p : Point) : ℝ := u.1*p.1+u.2.1*p.2+u.2.2
def det3 (a b c : Equation) : ℝ := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
  + a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem det_dep {a b c : Equation} (h : det3 a b c = 0) : ∃ r s t : ℝ, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) ∧
    ∀ p, r * ev a p + s * ev b p + t * ev c p = 0 := by
  have e : Matrix.det !![a.1,a.2.1,a.2.2;b.1,b.2.1,b.2.2;c.1,c.2.1,c.2.2] = 0 := by
    rw [Matrix.det_fin_three]
    simp [det3] at h ⊢
    linarith
  obtain ⟨v,nv,hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨v 0,v 1,v 2,?_,fun p => ?_⟩
  · by_contra! no
    exact nv (by ext i; fin_cases i; exacts [no.1,no.2.1,no.2.2])
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  have h₂ := congrFun hv 2
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  unfold ev
  linear_combination p.1*h₀+p.2*h₁+h₂
abbrev F := Finset Point
abbrev line := IsLine
variable {X A B K : F} {κ α β δ w : Equation} {p q z : Point}

theorem exists_third (kp : ev κ p = 0) (ap : ev α p ≠ 0) (kq : ev κ q ≠ 0) :
    ∃ δ, det3 κ α δ ≠ 0 := by
  by_contra! z
  have a := z (0,0,1)
  have b := z (0,1,0)
  have c := z (1,0,0)
  apply mul_ne_zero kq ap
  unfold det3 at a b c
  unfold ev at *
  simp only [mul_zero,mul_one,zero_sub,sub_zero,add_zero] at a b c
  linear_combination (α.1*q.1+α.2.1*q.2+α.2.2)*kp + (q.1*p.2-q.2*p.1)*a - (q.1-p.1)*b + (q.2-p.2)*c
theorem not_all_zero (hw : proper w) (z : ∀ p, ev w p = 0) : False := by
  have a := z (0,0)
  have b := z (1,0)
  have c := z (0,1)
  unfold ev at a b c
  norm_num at a b c
  rcases hw with h | h
  · exact h (by linarith)
  · exact h (by linarith)
theorem expand (w κ α β : Equation) (p : Point) : det3 κ α β * ev w p =
    det3 w β κ * ev α p + det3 w κ α * ev β p + det3 w α β * ev κ p := by unfold det3 ev; ring
theorem same_point (det : det3 κ α β ≠ 0) {t : ℝ} (e1 : ev α z = t*ev α p) (e2 : ev β z = t*ev β p)
    (e3 : ev κ z = t*ev κ p) : z = p := by
  have key (w : Equation) (h : ev w p = 0) : ev w z = 0 := by
    have a := expand w κ α β p
    have b := expand w κ α β z
    rw [h,mul_zero] at a
    rw [e1,e2,e3] at b
    exact (mul_eq_zero.mp (b.trans (by linear_combination -t*a))).resolve_left det
  have a := key (1,0,-p.1) (by unfold ev; ring)
  have b := key (0,1,-p.2) (by unfold ev; ring)
  unfold ev at a b
  exact Prod.ext (by linarith) (by linarith)
theorem mul_line (det : det3 κ α β ≠ 0) (hw : proper w) (wp : ev w p = 0) (wq : ev w q = 0) (ap : ev α p = 0)
    (bq : ev β q = 0) (bp : ev β p ≠ 0) (kp : ev κ p ≠ 0) (aq : ev α q ≠ 0) :
    ∃ x1 x2 x3 : ℝ, x1 ≠ 0 ∧ x3 ≠ 0 ∧ -ev β p/ev κ p = x1/x3 ∧ -ev κ q/ev α q = x2/x1 ∧
      ∀ z, ev w z = 0 ↔ x2*ev α z+x3*ev β z+x1*ev κ z = 0 := by
  have iff z : ev w z = 0 ↔ det3 w β κ*ev α z+det3 w κ α*ev β z+det3 w α β*ev κ z = 0 := by
    rw [← expand w κ α β z,mul_eq_zero,or_iff_right det]
  have h1 := (iff p).mp wp
  have h2 := (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n1 : det3 w α β ≠ 0 := fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y := (mul_eq_zero.mp h1).resolve_right bp
    have x := (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have n3 : det3 w κ α ≠ 0 := fun z => by
    rw [z,zero_mul,zero_add] at h1
    exact mul_ne_zero n1 kp h1
  refine ⟨_,_,_,n1,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff kp n3]; linear_combination -h1
  · rw [div_eq_div_iff aq n1]; linear_combination -h2
theorem add_line (det : det3 δ α β ≠ 0) (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (hw : proper w) (wp : ev w p = 0)
    (wq : ev w q = 0) (ap : ev α p = 0) (bq : ev β q = 0) (bp : ev β p ≠ 0) (aq : ev α q ≠ 0) :
    ∃ y1 y2 y3 : ℝ, y3 ≠ 0 ∧ ev δ p/ev β p = -y2/y3 ∧ ev δ q/ev κ q = y1/y3 ∧
      ∀ z, ev w z = 0 ↔ y1*ev α z+y2*ev β z+y3*ev δ z = 0 := by
  have iff z : ev w z = 0 ↔ det3 w β δ*ev α z+det3 w δ α*ev β z+det3 w α β*ev δ z = 0 := by
    rw [← expand w δ α β z,mul_eq_zero,or_iff_right det]
  have h1 := (iff p).mp wp
  have h2 := (iff q).mp wq
  rw [ap,mul_zero,zero_add] at h1
  rw [bq,mul_zero,add_zero] at h2
  have n3 : det3 w α β ≠ 0 := fun z => by
    rw [z,zero_mul,add_zero] at h1 h2
    have y := (mul_eq_zero.mp h1).resolve_right bp
    have x := (mul_eq_zero.mp h2).resolve_right aq
    exact not_all_zero hw fun r => (iff r).mpr (by rw [x,y,z]; ring)
  have kq : ev κ q = -ev α q := by linarith [sum q]
  refine ⟨_,_,_,n3,?_,?_,iff⟩
  · rw [div_eq_div_iff bp n3]; linear_combination h1
  · rw [kq,div_eq_div_iff (neg_ne_zero.mpr aq) n3]; linear_combination h2
theorem ratio_inj (det : det3 κ α β ≠ 0) (ck : ∀ p ∈ K, ev κ p = 0) (b0 : ∀ p ∈ K, ev β p ≠ 0) :
    Set.InjOn (fun p => -ev α p/ev β p) K := fun p hp z hz e => by
  have b1 := b0 p hp
  have b2 := b0 z hz
  have e : -ev α p/ev β p = -ev α z/ev β z := e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t := ev β p/ev β z) det ?_ (div_mul_cancel₀ _ b2).symm (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem shift_inj (det : det3 κ α δ ≠ 0) (ck : ∀ p ∈ K, ev κ p = 0) (a0 : ∀ p ∈ K, ev α p ≠ 0) :
    Set.InjOn (fun p => ev δ p/ev α p) K := fun p hp z hz e => by
  have b1 := a0 p hp
  have b2 := a0 z hz
  have e : ev δ p/ev α p = ev δ z/ev α z := e
  rw [div_eq_div_iff b1 b2] at e
  refine same_point (t := ev α p/ev α z) det (div_mul_cancel₀ _ b2).symm ?_ (by rw [ck p hp,ck z hz,mul_zero])
  field_simp
  linarith
theorem det_sum (sum : ∀ p, ev κ p+ev α p+ev β p = 0) (δ : Equation) :
    det3 α β δ = det3 κ α δ ∧ det3 β κ δ = det3 κ α δ ∧ det3 δ α β = det3 κ α δ := by
  have a := sum (0,0)
  have b := sum (1,0)
  have c := sum (0,1)
  unfold ev at a b c
  norm_num at a b c
  have k1 : κ.1 = -α.1-β.1 := by linarith
  have k2 : κ.2.1 = -α.2.1-β.2.1 := by linarith
  have k3 : κ.2.2 = -α.2.2-β.2.2 := by linarith
  unfold det3
  rw [k1,k2,k3]
  refine ⟨?_,?_,?_⟩ <;> ring

/-- Each trace lies on its own equation and avoids the other two. -/
structure Frame (A B K : F) (α β κ : Equation) : Prop where
  ar : ∀ p ∈ A, ev α p = 0 ∧ ev β p ≠ 0 ∧ ev κ p ≠ 0
  br : ∀ q ∈ B, ev β q = 0 ∧ ev κ q ≠ 0 ∧ ev α q ≠ 0
  kr : ∀ r ∈ K, ev κ r = 0 ∧ ev α r ≠ 0 ∧ ev β r ≠ 0

theorem frame_of_disjoint {A₀ B₀ : F}
    (asub : A ⊆ A₀) (bsub : B ⊆ B₀)
    (la : line X A₀) (lb : line X B₀) (lh : line X K)
    (ab : Disjoint A₀ B₀) (ah : Disjoint A₀ K) (bh : Disjoint B₀ K) :
    ∃ α β κ, Frame A B K α β κ := by
  obtain ⟨α,_,rfl⟩ := la
  obtain ⟨β,_,rfl⟩ := lb
  obtain ⟨κ,_,rfl⟩ := lh
  have off {u v : Equation} {p : Point} (ds : Disjoint (lineSet X u) (lineSet X v))
      (hp : p ∈ lineSet X u) : ev v p ≠ 0 := fun e =>
    disjoint_left.mp ds hp (mem_filter.mpr ⟨(mem_filter.mp hp).1,e⟩)
  exact ⟨α,β,κ,⟨fun _ hp => ⟨(mem_filter.mp (asub hp)).2,off ab (asub hp),off ah (asub hp)⟩,
    fun _ hq => ⟨(mem_filter.mp (bsub hq)).2,off bh (bsub hq),off ab.symm (bsub hq)⟩,
    fun _ hr => ⟨(mem_filter.mp hr).2,off ah.symm hr,off bh.symm hr⟩⟩⟩

theorem normalize (f : Frame A B K α β κ) (ha : A.Nonempty) (hb : B.Nonempty)
    (det : det3 κ α β = 0) :
    ∃ a b c, Frame A B K a b c ∧ ∀ p, ev c p + ev a p + ev b p = 0 := by
  obtain ⟨r,s,t,nz,rel⟩ := det_dep det
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨ax,bx,kx⟩ := f.ar x hx
  obtain ⟨by',ky,ay⟩ := f.br y hy
  have ex := rel x
  have ey := rel y
  rw [ax] at ex
  rw [by'] at ey
  have rn : r ≠ 0 := by
    rintro rfl
    have s0 : s = 0 := (mul_eq_zero.mp (show s * ev α y = 0 by linarith)).resolve_right ay
    have t0 : t = 0 := (mul_eq_zero.mp (show t * ev β x = 0 by linarith)).resolve_right bx
    simp [s0,t0] at nz
  have sn : s ≠ 0 := by
    rintro rfl
    exact mul_ne_zero rn ky (by linarith)
  have tn : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero rn kx (by linarith)
  let sc (u : Equation) (c : ℝ) : Equation := (c*u.1,c*u.2.1,c*u.2.2)
  have eval (u : Equation) (c : ℝ) (p : Point) : ev (sc u c) p = c * ev u p := by
    unfold sc ev
    ring
  refine ⟨sc α s,sc β t,sc κ r,⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    rw [eval,eval,eval]
    obtain ⟨a,b,c⟩ := f.ar p hp
    exact ⟨by rw [a,mul_zero],mul_ne_zero tn b,mul_ne_zero rn c⟩
  · intro p hp
    rw [eval,eval,eval]
    obtain ⟨a,b,c⟩ := f.br p hp
    exact ⟨by rw [a,mul_zero],mul_ne_zero rn b,mul_ne_zero sn c⟩
  · intro p hp
    rw [eval,eval,eval]
    obtain ⟨a,b,c⟩ := f.kr p hp
    exact ⟨by rw [a,mul_zero],mul_ne_zero sn b,mul_ne_zero tn c⟩
  intro p
  rw [eval,eval,eval]
  exact rel p

/-- Coordinates on each carrier, injective on the finite sets being counted. -/
def Maps (X A B K : F) (f g k : Point → ℝ) (op : ℝ → ℝ → ℝ) : Prop :=
  Set.InjOn f A ∧ Set.InjOn g B ∧ Set.InjOn k K ∧
    ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ K, ∀ M, line X M → p ∈ M → q ∈ M → r ∈ M →
      op (f p) (g q) = k r

theorem ratios (X : F) (frm : Frame A B K α β κ) (det : det3 κ α β ≠ 0) :
    ∃ f g k, Maps X A B K f g k (· * ·) ∧
      (∀ x ∈ A, f x ≠ 0) ∧ (∀ y ∈ B, g y ≠ 0) ∧ (∀ z ∈ K, k z ≠ 0) := by
  have r1 : det3 α β κ ≠ 0 := by rw [show det3 α β κ = det3 κ α β by unfold det3; ring]; exact det
  have r2 : det3 β κ α ≠ 0 := by rw [show det3 β κ α = det3 κ α β by unfold det3; ring]; exact det
  refine ⟨fun p => -ev β p/ev κ p,fun q => -ev κ q/ev α q,fun r => (-ev α r/ev β r)⁻¹,
    ⟨ratio_inj r1 (fun p hp => (frm.ar p hp).1) (fun p hp => (frm.ar p hp).2.2),
    ratio_inj r2 (fun q hq => (frm.br q hq).1) (fun q hq => (frm.br q hq).2.2),?_,?_⟩,?_,?_,?_⟩
  · intro p hp q hq eq
    exact ratio_inj det (fun r hr => (frm.kr r hr).1) (fun r hr => (frm.kr r hr).2.2)
      hp hq (inv_inj.mp eq)
  · intro p hp q hq r hr M lm pm qm rm
    obtain ⟨a,b,c⟩ := frm.ar p hp
    obtain ⟨d,_,e⟩ := frm.br q hq
    obtain ⟨f,_,j⟩ := frm.kr r hr
    obtain ⟨u,hu,rfl⟩ := lm
    obtain ⟨x1,x2,x3,n1,n3,e1,e2,iff⟩ :=
      mul_line det hu (mem_filter.mp pm).2 (mem_filter.mp qm).2 a d b c e
    have key := (iff r).mp (mem_filter.mp rm).2
    rw [f,mul_zero,add_zero] at key
    change -ev β p/ev κ p * (-ev κ q/ev α q) = (-ev α r/ev β r)⁻¹
    rw [e1,e2]
    rw [← one_div (-ev α r / ev β r),eq_div_iff (div_ne_zero (neg_ne_zero.mpr (frm.kr _ hr).2.1) j)]
    have : x1/x3*(x2/x1)*(-ev α r/ev β r) = -(x2*ev α r)/(x3*ev β r) := by field_simp
    rw [this,div_eq_one_iff_eq (mul_ne_zero n3 j)]
    linarith
  · exact fun x hx => div_ne_zero (neg_ne_zero.mpr (frm.ar x hx).2.1) (frm.ar x hx).2.2
  · exact fun x hx => div_ne_zero (neg_ne_zero.mpr (frm.br x hx).2.1) (frm.br x hx).2.2
  · exact fun x hx => inv_ne_zero (div_ne_zero (neg_ne_zero.mpr (frm.kr x hx).2.1) (frm.kr x hx).2.2)

theorem sums (X : F) (frm : Frame A B K α β κ) (ha : A.Nonempty) (hk : K.Nonempty)
    (sum : ∀ p, ev κ p + ev α p + ev β p = 0) :
    ∃ f g k, Maps X A B K f g k (· + ·) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hk
  obtain ⟨δ,det⟩ := exists_third (frm.kr _ hy).1 (frm.kr _ hy).2.1 (frm.ar _ hx).2.2
  obtain ⟨e1,e2,e3⟩ := det_sum sum δ
  have r1 := e1 ▸ det
  have r2 := e2 ▸ det
  have r3 := e3 ▸ det
  refine ⟨fun p => ev δ p/ev β p,fun q => ev δ q/ev κ q,fun r => -(ev δ r/ev α r),
    shift_inj r1 (fun p hp => (frm.ar p hp).1) (fun p hp => (frm.ar p hp).2.1),
    shift_inj r2 (fun q hq => (frm.br q hq).1) (fun q hq => (frm.br q hq).2.1),?_,?_⟩
  · intro p hp q hq eq
    exact shift_inj det (fun r hr => (frm.kr r hr).1) (fun r hr => (frm.kr r hr).2.1)
      hp hq (neg_inj.mp eq)
  intro p hp q hq r hr M lm pm qm rm
  obtain ⟨a,b,_⟩ := frm.ar p hp
  obtain ⟨d,_,e⟩ := frm.br q hq
  obtain ⟨f,j,_⟩ := frm.kr r hr
  obtain ⟨u,hu,rfl⟩ := lm
  obtain ⟨y1,y2,y3,n3,ex,ey,iff⟩ :=
    add_line r3 sum hu (mem_filter.mp pm).2 (mem_filter.mp qm).2 a d b e
  have key := (iff r).mp (mem_filter.mp rm).2
  have br : ev β r = -ev α r := by linarith [sum r]
  rw [br] at key
  change ev δ p/ev β p + ev δ q/ev κ q = -(ev δ r/ev α r)
  rw [ex,ey,← add_eq_zero_iff_eq_neg]
  have : -y2/y3+y1/y3+ev δ r/ev α r = (y1*ev α r+y2*-ev α r+y3*ev δ r)/(y3*ev α r) := by
    field_simp
    ring
  rw [this,key,zero_div]

theorem charts {A₀ B₀ : F}
    (ha : A.Nonempty) (hb : B.Nonempty) (hk : K.Nonempty)
    (asub : A ⊆ A₀) (bsub : B ⊆ B₀)
    (la : line X A₀) (lb : line X B₀) (lh : line X K)
    (ab : Disjoint A₀ B₀) (ah : Disjoint A₀ K) (bh : Disjoint B₀ K) :
    (∃ f g k, Maps X A B K f g k (· + ·)) ∨
    (∃ f g k, Maps X A B K f g k (· * ·) ∧
      (∀ x ∈ A, f x ≠ 0) ∧ (∀ y ∈ B, g y ≠ 0) ∧ (∀ z ∈ K, k z ≠ 0)) := by
  obtain ⟨a,b,c,frm⟩ := frame_of_disjoint asub bsub la lb lh ab ah bh
  by_cases det : det3 c a b = 0
  · obtain ⟨α,β,κ,hf,sum⟩ := normalize frm ha hb det
    exact Or.inl (sums X hf ha hk sum)
  exact Or.inr (ratios X frm det)
end ChainSix

namespace ChainSix
open Finset
open scoped Classical

noncomputable def positive (T : Finset ℝ) := T.filter fun x => 0 < x
noncomputable def slots (T : Finset ℝ) (w : ℝ) := T.filter fun x => w*x ∈ T
noncomputable def stride (w : ℝ) := max |w| |w|⁻¹

structure Symmetric (T : Finset ℝ) : Prop where
  size : T.card = 6
  nz : ∀ x ∈ T, x ≠ 0
  neg : ∀ x ∈ T, -x ∈ T

variable {T M : Finset ℝ} {w v t a b s : ℝ}

theorem Symmetric.abs_pos (h : Symmetric T) {x} (hx : x ∈ T) :
    |x| ∈ positive T := by
  refine mem_filter.mpr ⟨?_,_root_.abs_pos.mpr (h.nz _ hx)⟩
  rcases le_total x 0 with e|e
  · rw [abs_of_nonpos e]
    exact h.neg x hx
  rw [abs_of_nonneg e]
  exact hx

theorem Symmetric.split (h : Symmetric T) :
    T = positive T ∪ (positive T).image Neg.neg := by
  ext x
  constructor
  · intro hx
    rcases lt_or_gt_of_ne (h.nz x hx) with e|e
    · exact mem_union_right _ (mem_image.mpr ⟨-x,mem_filter.mpr ⟨h.neg x hx,neg_pos.mpr e⟩,neg_neg x⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)
  intro hx
  rcases mem_union.mp hx with p|p
  · exact (mem_filter.mp p).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp p
  exact h.neg y (mem_filter.mp hy).1

theorem Symmetric.three (h : Symmetric T) : (positive T).card = 3 := by
  have dis : Disjoint (positive T) ((positive T).image Neg.neg) := by
    refine disjoint_left.mpr fun x hx hn => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    exact (neg_neg_of_pos (mem_filter.mp hy).2).not_ge (mem_filter.mp hx).2.le
  have n := h.size
  rw [h.split,card_union_of_disjoint dis,card_image_of_injective _ neg_injective] at n
  omega

theorem pos_slots (h : Symmetric T) (w : ℝ) :
    (slots T w).card ≤ 2 * (slots (positive T) |w|).card := by
  let D := slots (positive T) |w|
  have sub : slots T w ⊆ D ∪ D.image Neg.neg := by
    intro x hx
    obtain ⟨p,q⟩ := mem_filter.mp hx
    have absx : |x| ∈ D := mem_filter.mpr ⟨h.abs_pos p,by rw [← abs_mul]; exact h.abs_pos q⟩
    rcases le_total x 0 with e|e
    · rw [abs_of_nonpos e] at absx
      exact mem_union_right _ (mem_image.mpr ⟨_,absx,neg_neg x⟩)
    rw [abs_of_nonneg e] at absx
    exact mem_union_left _ absx
  have n := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ neg_injective] at n
  exact n.trans (by rw [two_mul])

theorem inv_slots (M : Finset ℝ) (nz : t ≠ 0) :
    (slots M t).card ≤ (slots M t⁻¹).card := by
  apply card_le_card_of_injOn (fun x => t*x)
  · intro x hx
    obtain ⟨p,q⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨q,by rw [inv_mul_cancel_left₀ nz]; exact p⟩
  intro x _ y _ eq
  exact mul_left_cancel₀ nz eq

theorem stride_info (h : Symmetric T) (nz : w ≠ 0) (nw : w ≠ 1) (nm : w ≠ -1) :
    1 < stride w ∧ (slots T w).card ≤ 2 * (slots (positive T) (stride w)).card := by
  have posw := _root_.abs_pos.mpr nz
  have ne : |w| ≠ 1 := by
    rcases lt_or_gt_of_ne nz with e|e
    · rw [abs_of_neg e]
      exact fun h => nm (by linarith)
    rwa [abs_of_pos e]
  have bound := pos_slots h w
  rcases lt_or_gt_of_ne ne with e|e
  · have iv := one_lt_inv₀ posw |>.mpr e
    rw [stride,max_eq_right (e.trans iv).le]
    exact ⟨iv,bound.trans (Nat.mul_le_mul_left _ (inv_slots _ posw.ne'))⟩
  have iv := inv_lt_one₀ posw |>.mpr e
  rw [stride,max_eq_left (iv.trans e).le]
  exact ⟨e,bound⟩

theorem fewer (size : M.card = 3) (p : ∀ x ∈ M, 0 < x) (gt : 1 < t) :
    (slots M t).card ≤ 2 := by
  obtain ⟨x,hx,top⟩ := exists_max_image M id (card_pos.mp (by omega))
  have sub : slots M t ⊆ M.erase x := by
    intro y hy
    obtain ⟨m,n⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨?_,m⟩
    rintro rfl
    exact (lt_mul_of_one_lt_left (p y m) gt).not_ge (top _ n)
  have n := card_le_card sub
  rw [card_erase_of_mem hx] at n
  omega

theorem geometric (size : M.card = 3) (p : ∀ x ∈ M, 0 < x) (gt : 1 < t)
    (many : 2 ≤ (slots M t).card) :
    ∃ x : ℝ, 0 < x ∧ M = {x,t*x,t*(t*x)} := by
  let U := slots M t
  let V := U.image (fun x => t*x)
  have subU : U ⊆ M := filter_subset _ _
  have subV : V ⊆ M := image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2
  have eq : V.card = U.card := card_image_of_injective _ (fun _ _ e =>
    mul_left_cancel₀ (show t ≠ 0 by linarith) e)
  have h := card_union_add_card_inter U V
  have m := card_le_card (union_subset subU subV)
  change 2 ≤ U.card at many
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U ∩ V).card by omega)
  obtain ⟨r,s'⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp s'
  have posx := p _ (subU hx)
  have lt := lt_mul_of_one_lt_left posx gt
  have lt' := lt_mul_of_one_lt_left (p _ (subU r)) gt
  refine ⟨x,posx,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset (subU hx) (insert_subset (subU r) (singleton_subset_iff.mpr (mem_filter.mp r).2))
  have sz : ({x,t*x,t*(t*x)} : Finset ℝ).card = 3 := card_eq_three.mpr ⟨x,t*x,t*(t*x),lt.ne,(lt.trans lt').ne,lt'.ne,rfl⟩
  exact size.le.trans (show 3 ≤ ({x,t*x,t*(t*x)} : Finset ℝ).card from sz.ge)

theorem geom_max (pa : 0 < a) (gt : 1 < t)
    (eq : M = {a,t*a,t*(t*a)}) :
    a ∈ M ∧ t*(t*a) ∈ M ∧ ∀ x ∈ M, a ≤ x ∧ x ≤ t*(t*a) := by
  rw [eq]
  have h₁ := lt_mul_of_one_lt_left pa gt
  have h₂ := lt_mul_of_one_lt_left (pa.trans h₁) gt
  refine ⟨by simp,by simp,?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> constructor <;> linarith

theorem geom_unique (pa : 0 < a) (gt : 1 < t) (pb : 0 < b) (gs : 1 < s)
    (e : M = {a,t*a,t*(t*a)}) (f : M = {b,s*b,s*(s*b)}) : t = s := by
  obtain ⟨a₁,a₂,ma⟩ := geom_max pa gt e
  obtain ⟨b₁,b₂,mb⟩ := geom_max pb gs f
  have eq := le_antisymm (ma _ b₁).1 (mb _ a₁).1
  subst b
  have eq₂ := le_antisymm (mb _ a₂).2 (ma _ b₂).2
  rw [← mul_assoc,← mul_assoc] at eq₂
  have eq₃ := mul_right_cancel₀ pa.ne' eq₂
  nlinarith

theorem slot_bound (h : Symmetric T) (nz : w ≠ 0) (nw : w ≠ 1) (nm : w ≠ -1) :
    (slots T w).card ≤ 4 := by
  obtain ⟨gt,n⟩ := stride_info h nz nw nm
  have := fewer h.three (fun _ hx => (mem_filter.mp hx).2) gt
  omega

theorem slot_rigid (h : Symmetric T) (nz : w ≠ 0) (nw : w ≠ 1) (nm : w ≠ -1)
    (many : 3 ≤ (slots T w).card) :
    1 < stride w ∧ ∃ x, 0 < x ∧ positive T = {x,stride w*x,stride w*(stride w*x)} := by
  obtain ⟨gt,n⟩ := stride_info h nz nw nm
  exact ⟨gt,geometric h.three (fun _ hx => (mem_filter.mp hx).2) gt (by omega)⟩

end ChainSix

namespace ChainSix
open Finset
open scoped Classical
variable {T C : Finset ℝ} {w t : ℝ}

noncomputable def quad (t : ℝ) : Finset ℝ := {t,-t,t⁻¹,-t⁻¹}

theorem quad_mem (eq : stride w = t) : w ∈ quad t := by
  have h : |w| = t ∨ |w| = t⁻¹ := by
    unfold stride at eq
    rcases le_total |w| |w|⁻¹ with le|le
    · rw [max_eq_right le] at eq
      rw [← eq, inv_inv]
      exact Or.inr rfl
    exact Or.inl ((max_eq_left le).symm.trans eq)
  simp only [quad,mem_insert,mem_singleton]
  rcases le_total 0 w with u | u
  · rw [abs_of_nonneg u] at h
    exact h.imp_right fun z => Or.inr (Or.inl z)
  rw [abs_of_nonpos u] at h
  rcases h with h | h
  · exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem quad_size_prod (ht : 1 < t) :
    (quad t).card = 4 ∧ ∏ u ∈ quad t, u = 1 := by
  have tp : 0 < t := by linarith
  have pi : 0 < t⁻¹ := inv_pos.mpr tp
  have lt : t⁻¹ < t := (inv_lt_one_of_one_lt₀ ht).trans ht
  have i : t ∉ ({-t,t⁻¹,-t⁻¹} : Finset ℝ) := by simp only [mem_insert,mem_singleton,not_or]; repeat' first | constructor | linarith
  have j : -t ∉ ({t⁻¹,-t⁻¹} : Finset ℝ) := by simp only [mem_insert,mem_singleton,not_or]; repeat' first | constructor | linarith
  have k : t⁻¹ ∉ ({-t⁻¹} : Finset ℝ) := by simp only [mem_singleton]; linarith
  unfold quad
  rw [card_insert_of_notMem i,card_insert_of_notMem j,card_insert_of_notMem k,card_singleton,
    prod_insert i,prod_insert j,prod_insert k,prod_singleton]
  exact ⟨rfl, by field_simp⟩

theorem quad_neg (h : w ∈ quad t) : -w ∈ quad t := by
  simp only [quad,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [quad]

theorem three_impossible (ht : 1 < t) (size : C.card = 4) (prod : ∏ x ∈ C, x = -1)
    {D : Finset ℝ} (sub : D ⊆ C) (s : D.card = 3) (eq : D ⊆ quad t) : False := by
  obtain ⟨sz,u⟩ := quad_size_prod ht
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (C \ D).card = 1 from
    (card_sdiff_of_subset sub).trans (by omega))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (quad t \ D).card = 1 from
    (card_sdiff_of_subset eq).trans (by omega))
  have z := (prod_sdiff sub (f := id)).trans prod
  have y := (prod_sdiff eq (f := id)).trans u
  rw [ha,prod_singleton] at z
  rw [hb,prod_singleton] at y
  simp only [id_eq] at z y
  have nz : (∏ x ∈ D, x) ≠ 0 := fun e => by rw [e,mul_zero] at y; norm_num at y
  have e : a = -b := mul_right_cancel₀ nz (by rw [neg_mul,z,y])
  have n : a ∉ D := (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a : a ∈ C \ D)).2
  have m : b ∈ quad t := (mem_sdiff.mp (hb.symm ▸ mem_singleton_self b : b ∈ quad t \ D)).1
  have ab := mem_singleton.mp (hb ▸ (mem_sdiff.mpr ⟨e.symm ▸ quad_neg m,n⟩ : a ∈ quad t \ D) :
    a ∈ ({b} : Finset ℝ))
  rw [ab,y] at z
  norm_num at z

theorem scarce (h : Symmetric T) (size : C.card = 4) (prod : ∏ x ∈ C, x = -1)
    (nonunit : ∀ w ∈ C, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ -1) :
    1 < (C.filter fun w => (slots T w).card ≤ 2).card := by
  by_contra! le
  have count := card_filter_add_card_filter_not (s := C) (fun w => (slots T w).card ≤ 2)
  obtain ⟨D,ds,d3⟩ := exists_subset_card_eq
    (show 3 ≤ (C.filter fun w => ¬(slots T w).card ≤ 2).card by omega)
  have rich (w) (hw : w ∈ D) :
      1 < stride w ∧ ∃ x, 0 < x ∧ positive T = {x,stride w*x,stride w*(stride w*x)} := by
    obtain ⟨mem,ab⟩ := mem_filter.mp (ds hw)
    obtain ⟨nz,n1,n2⟩ := nonunit _ mem
    exact slot_rigid h nz n1 n2 (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨gt,x,xp,ex⟩ := rich v hv
  refine three_impossible gt size prod (ds.trans (filter_subset _ _)) d3 ?_
  intro w hw
  obtain ⟨gs,y,yp,ey⟩ := rich w hw
  exact quad_mem (geom_unique yp gs xp gt ey ex)

end ChainSix

namespace ChainSix
open Finset
open scoped Classical
variable {X A B H : F} {L : Finset F} {p q : Point}

structure Sixes (X A B H : F) (L : Finset F) : Prop where
  ac : A.card = 6
  bc : B.card = 6
  hc : H.card = 6
  ab : Disjoint A B
  ah : Disjoint A H
  bh : Disjoint B H
  hits : ∀ l ∈ L, line X l ∧ (l ∩ A).Nonempty ∧ (l ∩ B).Nonempty ∧ (l ∩ H).Nonempty
  ua : ∀ l ∈ L, (l ∩ A).card ≤ 1
  ub : ∀ l ∈ L, (l ∩ B).card ≤ 1
  uh : ∀ l ∈ L, (l ∩ H).card ≤ 1

theorem make_sixes {A₀ B₀ : F}
    (a : A.card = 6) (b : B.card = 6) (c : H.card = 6) (asub : A ⊆ A₀) (bsub : B ⊆ B₀)
    (la : line X A₀) (lb : line X B₀) (lh : line X H)
    (ab : Disjoint A₀ B₀) (ah : Disjoint A₀ H) (bh : Disjoint B₀ H)
    (hits : ∀ l ∈ L, line X l ∧ (l ∩ A).Nonempty ∧ (l ∩ B).Nonempty ∧ (l ∩ H).Nonempty) :
    Sixes X A B H L := by
  refine ⟨a,b,c,ab.mono asub bsub,ah.mono_left asub,bh.mono_left bsub,hits,?_,?_,?_⟩
  · intro l hl
    obtain ⟨h,_,⟨x,hx⟩,_⟩ := hits l hl
    have ne : l ≠ A₀ := fun e => disjoint_left.mp ab (e ▸ (mem_inter.mp hx).1) (bsub (mem_inter.mp hx).2)
    exact (card_le_card (show l ∩ A ⊆ l ∩ A₀ from
      subset_inter inter_subset_left (inter_subset_right.trans asub))).trans (h.overlap la ne)
  · intro l hl
    obtain ⟨h,⟨x,hx⟩,_⟩ := hits l hl
    have ne : l ≠ B₀ := fun e => disjoint_left.mp ab (asub (mem_inter.mp hx).2) (e ▸ (mem_inter.mp hx).1)
    exact (card_le_card (show l ∩ B ⊆ l ∩ B₀ from
      subset_inter inter_subset_left (inter_subset_right.trans bsub))).trans (h.overlap lb ne)
  · intro l hl
    obtain ⟨h,⟨x,hx⟩,_⟩ := hits l hl
    have ne : l ≠ H := fun e => disjoint_left.mp ah (asub (mem_inter.mp hx).2) (e ▸ (mem_inter.mp hx).1)
    exact h.overlap lh ne

/-- Each transversal has a unique node on each of the three carriers. -/
def Picks (L : Finset F) (A : F) (a : F → Point) : Prop :=
  (∀ l ∈ L, a l ∈ l ∩ A) ∧ (∀ l ∈ L, ∀ x ∈ l ∩ A, x = a l)

theorem pick (n : ∀ l ∈ L, (l ∩ A).Nonempty) (u : ∀ l ∈ L, (l ∩ A).card ≤ 1) :
    ∃ a, Picks L A a := by
  have e : ∀ l ∈ L, ∃ x, x ∈ l ∩ A := n
  choose! a ha using e
  exact ⟨a,ha,fun l hl _ hx => card_le_one.mp (u l hl) _ hx _ (ha l hl)⟩

variable {a b d : F → Point} {T : Finset F}

theorem Picks.on_mem (sel : Picks L A a) {l : F} (hl : l ∈ L) : a l ∈ A :=
  (mem_inter.mp (sel.1 l hl)).2

theorem Picks.line_mem (sel : Picks L A a) {l : F} (hl : l ∈ L) : a l ∈ l :=
  (mem_inter.mp (sel.1 l hl)).1

theorem Picks.of_cover (sel : Picks L A a) (sub : T ⊆ L)
    (eq : T.card = A.card) (cov : A ⊆ T.biUnion id) :
    T.image a = A ∧ Set.InjOn a T := by
  have e : T.image a = A := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ h => sel.on_mem (sub h)) ?_
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (cov hx)
    exact mem_image.mpr ⟨l,hl,(sel.2 l (sub hl) x (mem_inter.mpr ⟨xl,hx⟩)).symm⟩
  exact ⟨e,card_image_iff.mp (by rw [e,eq])⟩

theorem Picks.on_fibre (sel : Picks L A a) (lines : ∀ l ∈ L, line X l)
    (np : p ∉ A) :
    Set.InjOn a (L.filter fun l => p ∈ l) := by
  intro l hl m hm eq
  obtain ⟨x,u⟩ := mem_filter.mp hl
  obtain ⟨y,v⟩ := mem_filter.mp hm
  by_contra ne
  have e : a l ∈ l ∩ m := mem_inter.mpr ⟨sel.line_mem x,eq.symm ▸ sel.line_mem y⟩
  have z := card_le_one.mp ((lines l x).overlap (lines m y) ne) _ (mem_inter.mpr ⟨u,v⟩) _ e
  exact np (z.symm ▸ sel.on_mem x)

theorem Picks.full (sel : Picks L A a) (lines : ∀ l ∈ L, line X l)
    (np : p ∉ A) (eq : (L.filter fun l => p ∈ l).card = A.card) :
    (L.filter fun l => p ∈ l).image a = A := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun _ h => sel.on_mem (mem_filter.mp h).1
  rw [card_image_of_injOn (sel.on_fibre lines np),eq]

variable {f g k : Point → ℝ}

theorem Sixes.picks (h : Sixes X A B H L) :
    ∃ a b d, Picks L A a ∧ Picks L B b ∧ Picks L H d := by
  obtain ⟨a,ha⟩ := pick (fun l hl => (h.hits l hl).2.1) h.ua
  obtain ⟨b,hb⟩ := pick (fun l hl => (h.hits l hl).2.2.1) h.ub
  obtain ⟨d,hd⟩ := pick (fun l hl => (h.hits l hl).2.2.2) h.uh
  exact ⟨a,b,d,ha,hb,hd⟩

theorem Sixes.lines (h : Sixes X A B H L) : ∀ l ∈ L, line X l :=
  fun l hl => (h.hits l hl).1

theorem Sixes.transversal (h : Sixes X A B H L)
    {op : ℝ → ℝ → ℝ} (m : Maps X A B H f g k op)
    (sa : Picks L A a) (sb : Picks L B b) {l : F} (hl : l ∈ L) (ph : p ∈ H) (pl : p ∈ l) :
    op (f (a l)) (g (b l)) = k p :=
  m.2.2.2 _ (sa.on_mem hl) _ (sb.on_mem hl) _ ph _ (h.lines _ hl)
    (sa.line_mem hl) (sb.line_mem hl) pl

theorem Sixes.reindex (h : Sixes X A B H L)
    (sa : Picks L A a) (sb : Picks L B b) (ph : p ∈ H)
    (eq : (L.filter fun l => p ∈ l).card = 6) :
    let R := L.filter fun l => p ∈ l
    R.image a = A ∧ Set.InjOn a R ∧ R.image b = B ∧ Set.InjOn b R := by
  have na : p ∉ A := fun t => disjoint_left.mp h.ah t ph
  have nb : p ∉ B := fun t => disjoint_left.mp h.bh t ph
  exact ⟨sa.full h.lines na (eq.trans h.ac.symm),sa.on_fibre h.lines na,
    sb.full h.lines nb (eq.trans h.bc.symm),sb.on_fibre h.lines nb⟩

theorem Sixes.add_const (h : Sixes X A B H L)
    (m : Maps X A B H f g k (· + ·)) (ph : p ∈ H)
    (eq : (L.filter fun l => p ∈ l).card = 6) :
    (∑ x ∈ A, f x) + (∑ y ∈ B, g y) = 6 * k p := by
  obtain ⟨a,b,_,sa,sb,_⟩ := h.picks
  obtain ⟨ea,ia,eb,ib⟩ := h.reindex sa sb ph eq
  rw [← ea, ← eb, sum_image ia, sum_image ib, ← sum_add_distrib]
  have e : ∀ l ∈ L.filter (fun l => p ∈ l), f (a l)+g (b l) = k p :=
    fun l hl => h.transversal m sa sb (mem_filter.mp hl).1 ph (mem_filter.mp hl).2
  rw [sum_congr rfl e, sum_const,eq,nsmul_eq_mul]
  norm_num

theorem Sixes.mul_const (h : Sixes X A B H L)
    (m : Maps X A B H f g k (· * ·)) (ph : p ∈ H)
    (eq : (L.filter fun l => p ∈ l).card = 6) :
    (∏ x ∈ A, f x) * (∏ y ∈ B, g y) = k p ^ 6 := by
  obtain ⟨a,b,_,sa,sb,_⟩ := h.picks
  obtain ⟨ea,ia,eb,ib⟩ := h.reindex sa sb ph eq
  rw [← ea, ← eb, prod_image ia, prod_image ib, ← prod_mul_distrib]
  have e : ∀ l ∈ L.filter (fun l => p ∈ l), f (a l)*g (b l) = k p :=
    fun l hl => h.transversal m sa sb (mem_filter.mp hl).1 ph (mem_filter.mp hl).2
  rw [prod_congr rfl e, prod_const,eq]

theorem Sixes.mul_perm (h : Sixes X A B H L)
    (m : Maps X A B H f g k (· * ·))
    (perm : T ⊆ L ∧ T.card = 6 ∧ A ⊆ T.biUnion id ∧ B ⊆ T.biUnion id ∧ H ⊆ T.biUnion id) :
    (∏ x ∈ A, f x) * (∏ y ∈ B, g y) = ∏ r ∈ H, k r := by
  obtain ⟨a,b,d,sa,sb,sd⟩ := h.picks
  obtain ⟨sub,num,ac,bc,hc⟩ := perm
  obtain ⟨ea,ia⟩ := sa.of_cover sub (num.trans h.ac.symm) ac
  obtain ⟨eb,ib⟩ := sb.of_cover sub (num.trans h.bc.symm) bc
  obtain ⟨ed,iD⟩ := sd.of_cover sub (num.trans h.hc.symm) hc
  rw [← ea, ← eb, ← ed,prod_image ia,prod_image ib,prod_image iD,← prod_mul_distrib]
  exact prod_congr rfl fun l hl =>
    h.transversal m sa sb (sub hl) (sd.on_mem (sub hl)) (sd.line_mem (sub hl))

structure Centred (X A B H : F) (p q : Point) (f g k : Point → ℝ) : Prop where
  maps : Maps X A B H f g k (· * ·)
  na : ∀ x ∈ A, f x ≠ 0
  nb : ∀ y ∈ B, g y ≠ 0
  nk : ∀ r ∈ H, k r ≠ 0
  kp : k p = 1
  kq : k q = -1

theorem Sixes.centre (h : Sixes X A B H L) (ph : p ∈ H) (qh : q ∈ H) (pq : p ≠ q)
    (fp : (L.filter fun l => p ∈ l).card = 6) (fq : (L.filter fun l => q ∈ l).card = 6)
    (m : Maps X A B H f g k (· * ·))
    (na : ∀ x ∈ A, f x ≠ 0) (nb : ∀ y ∈ B, g y ≠ 0) (nk : ∀ r ∈ H, k r ≠ 0) :
    ∃ f g k, Centred X A B H p q f g k := by
  have e := (h.mul_const m ph fp).symm.trans (h.mul_const m qh fq)
  have ae := congrArg abs e
  rw [abs_pow,abs_pow] at ae
  have u := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by decide : (6 : ℕ) ≠ 0)).mp ae
  have r : k q = - k p := (abs_eq_abs.mp u.symm).resolve_left (fun eq =>
    pq (m.2.2.1 ph qh eq.symm))
  have np := nk p ph
  refine ⟨fun x => f x / k p,g,fun z => k z / k p,⟨⟨?_,m.2.1,?_,?_⟩,
    fun x hx => div_ne_zero (na _ hx) np,nb,fun z hz => div_ne_zero (nk _ hz) np,
    div_self np,by rw [r,neg_div,div_self np]⟩⟩
  · exact fun _ x _ y eq => m.1 x y ((div_left_inj' np).mp eq)
  · exact fun _ x _ y eq => m.2.2.1 x y ((div_left_inj' np).mp eq)
  intro x hx y hy z hz l hl xl yl zl
  change f x / k p * g y = k z / k p
  rw [div_mul_eq_mul_div]
  exact congrArg (fun u : ℝ => u / k p) (m.2.2.2 _ hx _ hy _ hz _ hl xl yl zl)

theorem centred_chart {X A B H A₀ B₀ : F} {L : Finset F}
    (a : A.card = 6) (b : B.card = 6) (c : H.card = 6) (asub : A ⊆ A₀) (bsub : B ⊆ B₀)
    (la : line X A₀) (lb : line X B₀) (lh : line X H)
    (ab : Disjoint A₀ B₀) (ah : Disjoint A₀ H) (bh : Disjoint B₀ H)
    (hits : ∀ l ∈ L, line X l ∧ (l ∩ A).Nonempty ∧ (l ∩ B).Nonempty ∧ (l ∩ H).Nonempty) 
    {p q : Point} (ph : p ∈ H) (qh : q ∈ H) (pq : p ≠ q)
    (full : ∀ r ∈ ({p,q} : F), (L.filter fun l => r ∈ l).card = 6) :
    ∃ f g k, Centred X A B H p q f g k := by
  have h := make_sixes a b c asub bsub la lb lh ab ah bh hits
  have fp := full p (by simp)
  have fq := full q (by simp)
  rcases charts (card_pos.mp (by omega : 0 < A.card)) (card_pos.mp (by omega : 0 < B.card))
    (card_pos.mp (by omega : 0 < H.card)) asub bsub la lb lh ab ah bh with
      ⟨f,g,k,m⟩ | ⟨f,g,k,m,n₁,n₂,n₃⟩
  · have e := (h.add_const m ph fp).symm.trans (h.add_const m qh fq)
    exact (pq (m.2.2.1 ph qh (by linarith))).elim
  exact h.centre ph qh pq fp fq m n₁ n₂ n₃

end ChainSix

namespace ChainSix
open Finset
open scoped Classical
variable {X A B H : F} {L T : Finset F} {p q r : Point} {f g k : Point → ℝ}

theorem Sixes.normal_slots (h : Sixes X A B H L) (m : Centred X A B H p q f g k)
    (ph : p ∈ H) (qh : q ∈ H)
    (fp : (L.filter fun l => p ∈ l).card = 6) (fq : (L.filter fun l => q ∈ l).card = 6) :
    A.image (fun x => (f x)⁻¹) = B.image g ∧ Symmetric (B.image g) := by
  obtain ⟨a,b,_,sa,sb,_⟩ := h.picks
  obtain ⟨ea,_,eb,_⟩ := h.reindex sa sb ph fp
  obtain ⟨e',_⟩ := h.reindex sa sb qh fq
  have eq (l) (hl : l ∈ L.filter fun l => p ∈ l) : (f (a l))⁻¹ = g (b l) := by
    obtain ⟨mem,pl⟩ := mem_filter.mp hl
    apply mul_left_cancel₀ (m.na _ (sa.on_mem mem))
    rw [mul_inv_cancel₀ (m.na _ (sa.on_mem mem)),h.transversal m.maps sa sb mem ph pl,m.kp]
  constructor
  · rw [← ea,← eb,image_image,image_image]
    exact image_congr fun l hl => eq l hl
  refine ⟨(card_image_of_injOn m.maps.2.1).trans h.bc,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact m.nb _ hx
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (show x ∈ (L.filter fun l => p ∈ l).image b by rw [eb]; exact hx)
  have mem := (mem_filter.mp hl).1
  obtain ⟨j,hj,same⟩ := mem_image.mp (show a l ∈ (L.filter fun l => q ∈ l).image a by
    rw [e']; exact sa.on_mem mem)
  obtain ⟨memj,qj⟩ := mem_filter.mp hj
  have z := (h.transversal m.maps sa sb memj qh qj).trans m.kq
  have w := (h.transversal m.maps sa sb mem ph (mem_filter.mp hl).2).trans m.kp
  rw [same] at z
  refine mem_image.mpr ⟨b j,sb.on_mem memj,?_⟩
  exact mul_left_cancel₀ (m.na _ (sa.on_mem mem)) (by rw [mul_neg,w,z])

theorem Sixes.fibre_size (h : Sixes X A B H L) (m : Centred X A B H p q f g k)
    (eq : A.image (fun x => (f x)⁻¹) = B.image g) (rh : r ∈ H) :
    (L.filter fun l => r ∈ l).card ≤ (slots (B.image g) (k r)).card := by
  obtain ⟨a,b,_,sa,sb,_⟩ := h.picks
  apply card_le_card_of_injOn (fun l => (f (a l))⁻¹)
  · intro l hl
    obtain ⟨mem,rl⟩ := mem_filter.mp hl
    have u : (f (a l))⁻¹ ∈ B.image g := by
      rw [← eq]
      exact mem_image_of_mem (fun x => (f x)⁻¹) (sa.on_mem mem)
    refine mem_filter.mpr ⟨u,mem_image.mpr ⟨b l,sb.on_mem mem,?_⟩⟩
    have nz := m.na _ (sa.on_mem mem)
    rw [← h.transversal m.maps sa sb mem rh rl,mul_comm (f (a l)),mul_assoc,mul_inv_cancel₀ nz,mul_one]
  intro l hl j hj u
  exact sa.on_fibre h.lines (fun e => disjoint_left.mp h.ah e rh) hl hj
    (m.maps.1 (sa.on_mem (mem_filter.mp hl).1) (sa.on_mem (mem_filter.mp hj).1)
      (inv_injective u))

theorem Centred.nonunit (m : Centred X A B H p q f g k) (ph : p ∈ H) (qh : q ∈ H)
    (rh : r ∈ H \ {p,q}) : k r ≠ 0 ∧ k r ≠ 1 ∧ k r ≠ -1 := by
  obtain ⟨hr,n⟩ := mem_sdiff.mp rh
  exact ⟨m.nk _ hr,fun eq => n (mem_insert.mpr (Or.inl (m.maps.2.2.1 hr ph (eq.trans m.kp.symm)))),
    fun eq => n (mem_insert.mpr (Or.inr (mem_singleton.mpr (m.maps.2.2.1 hr qh (eq.trans m.kq.symm)))))⟩

theorem Sixes.scarce (h : Sixes X A B H L) (m : Centred X A B H p q f g k)
    (ph : p ∈ H) (qh : q ∈ H) (pq : p ≠ q) (fp : (L.filter fun l => p ∈ l).card = 6)
    (perm : T ⊆ L ∧ T.card = 6 ∧ A ⊆ T.biUnion id ∧ B ⊆ T.biUnion id ∧ H ⊆ T.biUnion id)
    (symm : Symmetric (B.image g)) :
    ∃ r ∈ H \ {p,q}, ∃ s ∈ H \ {p,q}, r ≠ s ∧
      (slots (B.image g) (k r)).card ≤ 2 ∧ (slots (B.image g) (k s)).card ≤ 2 := by
  have pair : ({p,q} : F) ⊆ H := insert_subset ph (singleton_subset_iff.mpr qh)
  let C := (H \ {p,q}).image k
  have inj : Set.InjOn k ↑(H \ {p,q}) :=
    m.maps.2.2.1.mono (by intro x hx; exact (mem_sdiff.mp hx).1)
  have size : C.card = 4 := by
    unfold C
    rw [card_image_of_injOn inj,card_sdiff_of_subset pair,h.hc,card_pair pq]
  have prod : ∏ u ∈ C, u = -1 := by
    have e := (h.mul_perm m.maps perm).symm.trans (h.mul_const m.maps ph fp)
    have z := (prod_sdiff (f := k) pair).trans e
    rw [prod_insert (by simpa only [mem_singleton] using pq : p ∉ ({q} : F)),prod_singleton,m.kp,m.kq] at z
    unfold C
    rw [prod_image inj]
    linarith
  have nonunit : ∀ w ∈ C, w ≠ 0 ∧ w ≠ 1 ∧ w ≠ -1 := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact m.nonunit ph qh hx
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (ChainSix.scarce symm size prod nonunit)
  obtain ⟨u',us⟩ := mem_filter.mp hu
  obtain ⟨v',vs⟩ := mem_filter.mp hv
  obtain ⟨r,hr,rfl⟩ := mem_image.mp u'
  obtain ⟨s,hs,rfl⟩ := mem_image.mp v'
  exact ⟨r,hr,s,hs,fun eq => ne (congrArg k eq),us,vs⟩

theorem Sixes.total (h : Sixes X A B H L) (ph : p ∈ H) (qh : q ∈ H) (pq : p ≠ q)
    (full : ∀ r ∈ ({p,q} : F), (L.filter fun l => r ∈ l).card = 6) :
    L.card ≤ (∑ r ∈ H \ {p,q}, (L.filter fun l => r ∈ l).card) + 12 := by
  let I := fun r : Point => L.filter fun l => r ∈ l
  have sub : L ⊆ H.biUnion I := by
    intro l hl
    obtain ⟨r,hr⟩ := (h.hits l hl).2.2.2
    exact mem_biUnion.mpr ⟨r,(mem_inter.mp hr).2,mem_filter.mpr ⟨hl,(mem_inter.mp hr).1⟩⟩
  have pair : ({p,q} : F) ⊆ H := insert_subset ph (singleton_subset_iff.mpr qh)
  have le := (card_le_card sub).trans card_biUnion_le
  rw [← sum_sdiff pair, sum_insert (show p ∉ ({q} : F) by simpa only [mem_singleton] using pq),
    sum_singleton] at le
  unfold I at le
  rw [full p (by simp), full q (by simp)] at le
  exact le

theorem two_pair_sum {D : F} {r s : Point} {N : Point → ℕ}
    (size : D.card = 4) (hr : r ∈ D) (hs : s ∈ D) (ne : r ≠ s)
    (few : N r ≤ 2) (few' : N s ≤ 2) (all : ∀ x ∈ D, N x ≤ 4) :
    (∑ x ∈ D, N x) ≤ 12 := by
  have pair : ({r,s} : F) ⊆ D := insert_subset hr (singleton_subset_iff.mpr hs)
  have sz : (D \ {r,s}).card = 2 := by rw [card_sdiff_of_subset pair,size,card_pair ne]
  have le := sum_le_sum (s := D \ {r,s}) (f := N) (g := fun _ => 4) (fun x hx =>
    all _ (mem_sdiff.mp hx).1)
  rw [sum_const,sz,smul_eq_mul] at le
  rw [← sum_sdiff pair, sum_insert (show r ∉ ({s} : F) by simpa only [mem_singleton] using ne),
    sum_singleton]
  omega

theorem low_pair {X A B H A₀ B₀ : F} {L : Finset F}
    (a : A.card = 6) (b : B.card = 6) (c : H.card = 6) (asub : A ⊆ A₀) (bsub : B ⊆ B₀)
    (la : line X A₀) (lb : line X B₀) (lh : line X H)
    (ab : Disjoint A₀ B₀) (ah : Disjoint A₀ H) (bh : Disjoint B₀ H)
    (hits : ∀ l ∈ L, line X l ∧ (l ∩ A).Nonempty ∧ (l ∩ B).Nonempty ∧ (l ∩ H).Nonempty) 
    {p q : Point} (ph : p ∈ H) (qh : q ∈ H) (pq : p ≠ q)
    (full : ∀ r ∈ ({p,q} : F), (L.filter fun l => r ∈ l).card = 6)
    {T : Finset F}
    (perm : T ⊆ L ∧ T.card = 6 ∧ A ⊆ T.biUnion id ∧ B ⊆ T.biUnion id ∧ H ⊆ T.biUnion id) :
    L.card ≤ 24 ∧ ∃ r ∈ H \ {p,q}, ∃ s ∈ H \ {p,q}, r ≠ s ∧
      (L.filter fun l => r ∈ l).card ≤ 2 ∧ (L.filter fun l => s ∈ l).card ≤ 2 := by
  have h := make_sixes a b c asub bsub la lb lh ab ah bh hits
  obtain ⟨f,g,k,m⟩ := centred_chart a b c asub bsub la lb lh ab ah bh hits ph qh pq full
  have fp := full p (by simp)
  obtain ⟨eq,symm⟩ := h.normal_slots m ph qh fp (full q (by simp))
  obtain ⟨r,hr,s,hs,ne,ur,us⟩ := h.scarce m ph qh pq fp perm symm
  have few := (h.fibre_size m eq (mem_sdiff.mp hr).1).trans ur
  have few' := (h.fibre_size m eq (mem_sdiff.mp hs).1).trans us
  refine ⟨?_,r,hr,s,hs,ne,few,few'⟩
  have all (x) (hx : x ∈ H \ {p,q}) : (L.filter fun l => x ∈ l).card ≤ 4 := by
    obtain ⟨nz,n1,n2⟩ := m.nonunit ph qh hx
    exact (h.fibre_size m eq (mem_sdiff.mp hx).1).trans (slot_bound symm nz n1 n2)
  have pair : ({p,q} : F) ⊆ H := insert_subset ph (singleton_subset_iff.mpr qh)
  have d : (H \ {p,q}).card = 4 := by rw [card_sdiff_of_subset pair,c,card_pair pq]
  have le := two_pair_sum (N := fun x => (L.filter fun l => x ∈ l).card) d hr hs ne few few' all
  have z := h.total ph qh pq full
  omega

end ChainSix

namespace ChainSix
open Finset
open scoped Classical

variable {X a b A B J K : F} {U : Finset F} {p q : Point}

theorem thin_frame (aa : A ⊆ a) (bb : B ⊆ b) (kj : K ⊆ J)
    (la : line X a) (lb : line X b) (lj : line X J)
    (ab : Disjoint a b) (aj : Disjoint A J) (bj : Disjoint B J)
    (ka : Disjoint K a) (kb : Disjoint K b) :
    ∃ α β κ, Frame A B K α β κ := by
  obtain ⟨α,_,rfl⟩ := la
  obtain ⟨β,_,rfl⟩ := lb
  obtain ⟨κ,_,rfl⟩ := lj
  have off {u v : Equation} {p : Point} (hp : p ∈ lineSet X u) (np : p ∉ lineSet X v) :
      ev v p ≠ 0 := fun e => np (mem_filter.mpr ⟨(mem_filter.mp hp).1,e⟩)
  exact ⟨α,β,κ,⟨fun _ hp => ⟨(mem_filter.mp (aa hp)).2,off (aa hp) (disjoint_left.mp ab (aa hp)),
      off (aa hp) (disjoint_left.mp aj hp)⟩,
    fun _ hq => ⟨(mem_filter.mp (bb hq)).2,off (bb hq) (disjoint_left.mp bj hq),
      off (bb hq) (disjoint_right.mp ab (bb hq))⟩,
    fun _ hr => ⟨(mem_filter.mp (kj hr)).2,off (kj hr) (disjoint_left.mp ka hr),
      off (kj hr) (disjoint_left.mp kb hr)⟩⟩⟩

theorem thin_full {i : F → Point} (lines : ∀ l ∈ U, line X l)
    (pick : ∀ l ∈ U, i l ∈ l ∩ A)
    (na : A.card = 5) (np : p ∉ A) (p5 : 5 ≤ (U.filter fun l => p ∈ l).card) :
    let R := U.filter fun l => p ∈ l
    R.image i = A ∧ Set.InjOn i R ∧ R.card = 5 := by
  let R := U.filter fun l => p ∈ l
  have inj : Set.InjOn i R := by
    intro l hl m hm u
    obtain ⟨ll,pl⟩ := mem_filter.mp hl
    obtain ⟨mm,pm⟩ := mem_filter.mp hm
    by_contra ne
    have ov := (lines l ll).overlap (lines m mm) ne
    have pi := card_le_one.mp ov p (mem_inter.mpr ⟨pl,pm⟩)
      (i l) (mem_inter.mpr ⟨(mem_inter.mp (pick l ll)).1,u.symm ▸ (mem_inter.mp (pick m mm)).1⟩)
    exact np (pi.symm ▸ (mem_inter.mp (pick l ll)).2)
  have sub : R.image i ⊆ A := image_subset_iff.mpr fun l hl =>
    (mem_inter.mp (pick _ (mem_filter.mp hl).1)).2
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj,na];exact p5)
  exact ⟨eq,inj,(card_image_of_injOn inj).symm.trans ((congrArg card eq).trans na)⟩

theorem thin_gap {i : F → Point} (lines : ∀ l ∈ U, line X l)
    (pick : ∀ l ∈ U, i l ∈ l ∩ A)
    (na : A.card = 5) (np : p ∉ A) (p5 : 5 ≤ (U.filter fun l => p ∈ l).card)
    (lj : line X J) (pj : p ∈ J) (avoid : J ∉ U) : Disjoint A J := by
  have eq := (thin_full lines pick na np p5).1
  apply disjoint_left.mpr
  intro x hx xj
  rw [← eq] at hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
  obtain ⟨ll,pl⟩ := mem_filter.mp hl
  have ov := (lines l ll).overlap lj (fun e => avoid (e ▸ ll))
  have e := card_le_one.mp ov p (mem_inter.mpr ⟨pl,pj⟩)
    (i l) (mem_inter.mpr ⟨(mem_inter.mp (pick l ll)).1,xj⟩)
  exact np (e.symm ▸ (mem_inter.mp (pick l ll)).2)

theorem thin_odd {α β κ : Equation} (frm : Frame A B K α β κ)
    (ap : A.Nonempty) (bp : B.Nonempty)
    (na : A.card = 5) (nb : B.card = 5)
    (ka : Disjoint K A) (kb : Disjoint K B)
    (pk : p ∈ K) (qk : q ∈ K)
    (p5 : 5 ≤ (U.filter fun l => p ∈ l).card) (q5 : 5 ≤ (U.filter fun l => q ∈ l).card)
    {i j : F → Point}
    (lines : ∀ l ∈ U, line X l)
    (pi : ∀ l ∈ U, i l ∈ l ∩ A) (pj : ∀ l ∈ U, j l ∈ l ∩ B) : p = q := by
  have trans {f g k : Point → ℝ} {op : ℝ → ℝ → ℝ} (m : Maps X A B K f g k op)
      (r) (hr : r ∈ K) (l) (hl : l ∈ U.filter fun l => r ∈ l) :
      op (f (i l)) (g (j l)) = k r := by
    obtain ⟨ll,rl⟩ := mem_filter.mp hl
    obtain ⟨il,ia⟩ := mem_inter.mp (pi l ll)
    obtain ⟨jl,jb⟩ := mem_inter.mp (pj l ll)
    exact m.2.2.2 _ ia _ jb _ hr _ (lines _ ll) il jl rl
  by_cases det : det3 κ α β = 0
  · obtain ⟨_,_,_,hf,eq⟩ := normalize frm ap bp det
    obtain ⟨f,g,k,m⟩ := sums X hf ap ⟨p,pk⟩ eq
    have e (r) (hr : r ∈ K) (many : 5 ≤ (U.filter fun l => r ∈ l).card) :
        (∑ x ∈ A, f x) + (∑ y ∈ B, g y) = 5 * k r := by
      obtain ⟨ea,ia,n⟩ := thin_full lines pi na (disjoint_left.mp ka hr) many
      obtain ⟨eb,ib,_⟩ := thin_full lines pj nb (disjoint_left.mp kb hr) many
      rw [← ea, ← eb, sum_image ia, sum_image ib, ← sum_add_distrib]
      have h : ∀ l ∈ U.filter (fun l => r ∈ l), f (i l)+g (j l) = k r := trans m r hr
      rw [sum_congr rfl h,sum_const,n,nsmul_eq_mul]
      norm_num
    exact m.2.2.1 pk qk (by linarith [e p pk p5,e q qk q5])
  obtain ⟨f,g,k,m,_⟩ := ratios X frm det
  have e (r) (hr : r ∈ K) (many : 5 ≤ (U.filter fun l => r ∈ l).card) :
      (∏ x ∈ A, f x) * (∏ y ∈ B, g y) = k r ^ 5 := by
    obtain ⟨ea,ia,n⟩ := thin_full lines pi na (disjoint_left.mp ka hr) many
    obtain ⟨eb,ib,_⟩ := thin_full lines pj nb (disjoint_left.mp kb hr) many
    rw [← ea, ← eb, prod_image ia, prod_image ib, ← prod_mul_distrib]
    have h : ∀ l ∈ U.filter (fun l => r ∈ l), f (i l)*g (j l) = k r := trans m r hr
    rw [prod_congr rfl h,prod_const,n]
  exact m.2.2.1 pk qk ((show Odd (5 : ℕ) from ⟨2,rfl⟩).pow_injective
    ((e p pk p5).symm.trans (e q qk q5)))

end ChainSix

namespace OMA.S_g_gasca_maeztu_7.Sparse
open Finset
open scoped Classical

theorem odd_values {X a b A B J : Finset Point} {p q : Point}
    (la : IsLine X a) (lb : IsLine X b) (ab : Disjoint a b) (lj : IsLine X J)
    (aa : A ⊆ a) (bb : B ⊆ b)
    (na : A.card = 5) (nb : B.card = 5) {U : Finset (Finset Point)}
    (pu : p ∈ J \ (a ∪ b)) (qu : q ∈ J \ (a ∪ b))
    (p5 : 5 ≤ (U.filter fun l => p ∈ l).card) (q5 : 5 ≤ (U.filter fun l => q ∈ l).card)
    (avoid : J ∉ U)
    (hits : ∀ l ∈ U, IsLine X l ∧ (l ∩ A).Nonempty ∧ (l ∩ B).Nonempty) :
    p = q := by
  have asel (l) (hl : l ∈ U) : ∃ x, x ∈ l ∩ A := (hits l hl).2.1
  have bsel (l) (hl : l ∈ U) : ∃ x, x ∈ l ∩ B := (hits l hl).2.2
  choose! i pi using asel
  choose! j pj using bsel
  have lines : ∀ l ∈ U, ChainSix.line X l := fun l hl => (hits l hl).1
  let K := J \ (a ∪ b)
  have ka : Disjoint K a := disjoint_left.mpr fun _ h v =>
    (mem_sdiff.mp h).2 (mem_union_left _ v)
  have kb : Disjoint K b := disjoint_left.mpr fun _ h v =>
    (mem_sdiff.mp h).2 (mem_union_right _ v)
  have aj := ChainSix.thin_gap lines pi na (disjoint_left.mp (ka.mono_right aa) pu) p5 lj
    (mem_sdiff.mp pu).1 avoid
  have bj := ChainSix.thin_gap lines pj nb (disjoint_left.mp (kb.mono_right bb) pu) p5 lj
    (mem_sdiff.mp pu).1 avoid
  obtain ⟨α,β,κ,frm⟩ := ChainSix.thin_frame aa bb (show K ⊆ J from sdiff_subset)
    la lb lj ab aj bj ka kb
  exact ChainSix.thin_odd frm (card_pos.mp (by omega)) (card_pos.mp (by omega)) na nb
    (ka.mono_right aa) (kb.mono_right bb) pu qu p5 q5 lines pi pj

end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p : Point}

theorem twice_sample {T : Finset (Finset Point)} (cov : IsCover X x T)
    (la : IsLine X a) (na : a.card=7) (xa : x ∉ a) (an : a ∉ T)
    (ff : f ∈ T) (ll : L ∈ T) (ne : L ≠ f) (kk : K ∈ T) (kf : K ≠ f) (kl : K ≠ L) (pa : p ∈ a) (pl : p ∈ L) :
    ∃ F : Curve, F.totalDegree ≤ 4 ∧ valAt p F = 1 ∧
      (∀ t ∈ X, t ∉ f → t ∉ L → t ∉ K → (valAt t F = 0 ↔ t ≠ x)) := by
  obtain ⟨_,_,_,ua⟩ := unique_hit cov la na xa an ll
  let B := ((T.erase L).erase f).erase K
  obtain ⟨u,hu⟩ := eqs_exist X
  have sub : B ⊆ T.erase L := (erase_subset _ _).trans (erase_subset _ _)
  have lines : ∀ t ∈ B, IsLine X t := fun t ht => cov.2.1 t (mem_of_mem_erase (sub ht))
  let P := lp u B
  have nz : valAt p P ≠ 0 := by
    intro h
    apply (ua p pa).mpr pl
    obtain ⟨k,hk,pk⟩ := mem_biUnion.mp ((hu.zero lines (la.sub pa)).mp h)
    exact mem_biUnion.mpr ⟨k,sub hk,pk⟩
  let F := C (valAt p P)⁻¹ * P
  refine ⟨F,?_,?_,?_⟩
  · have dp : P.totalDegree = 4 := by
      have step : f ∈ T.erase L := mem_erase.mpr ⟨ne.symm,ff⟩
      have step' : K ∈ (T.erase L).erase f := mem_erase.mpr ⟨kf,mem_erase.mpr ⟨kl,kk⟩⟩
      unfold P lp
      rw [partner_product (fun t ht => (hu t (lines t ht)).1)]
      unfold B
      rw [card_erase_of_mem step',card_erase_of_mem step,card_erase_of_mem ll,cov.1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,dp])
  · simp only [F,map_mul,valAt,aeval_C]
    exact inv_mul_cancel₀ nz
  intro t ht tf tl tk0
  simp only [F,map_mul,valAt,aeval_C]
  change (valAt p P)⁻¹ * valAt t P = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (inv_ne_zero nz),hu.zero lines ht,← erased cov ht tl]
  constructor
  · intro h
    obtain ⟨k,hk,tk⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨k,sub hk,tk⟩
  intro h
  obtain ⟨k,hk,tk⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨fun e => tk0 (e ▸ (show t ∈ k from tk)),mem_erase.mpr ⟨fun e => tf (e ▸ (show t ∈ k from tk)),hk⟩⟩,tk⟩

set_option maxHeartbeats 1400000 in
theorem Eight.twice (E : Eight X a b c d Z S f H)
    (hx : x ∈ active c f H) (hy : y ∈ active c f H ∪ active d f H) (xy : x ≠ y)
    (lx : L ∈ (S x).erase f) (ly : L ∈ (S y).erase f)
    (kx : K ∈ (S x).erase f) (ky : K ∈ (S y).erase f) (kn : K ≠ L) :
    ∃ Q : Curve, Q.totalDegree ≤ 1 ∧ valAt x Q ≠ 0 ∧
    ∀ t ∈ X, t ∉ a → t ∉ b → t ∉ f → t ∉ H → t ∉ L → t ∉ K → t ≠ x → t ≠ y → valAt t Q = 0 := by
  have g := E.frame
  obtain ⟨xc,xo⟩ := mem_sdiff.mp hx
  obtain ⟨xX,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨fx,an,bn,_⟩ := E.first x xc
  obtain ⟨fy,ay,ya,yb,yh,yf⟩ := E.any hy
  obtain ⟨ne,lx'⟩ := mem_erase.mp lx
  obtain ⟨p,pa,pl,_⟩ := unique_hit fx g.la g.na xa an lx'
  obtain ⟨P,dp,p1,pp⟩ := twice_sample fx g.la g.na xa an (E.usersC x hx) lx' ne (mem_erase.mp kx).2 (mem_erase.mp kx).1 kn pa pl
  obtain ⟨R,dr,r1,rr⟩ := twice_sample fy g.la g.na ya ay yf (mem_erase.mp ly).2 ne (mem_erase.mp ky).2 (mem_erase.mp ky).1 kn pa pl
  have ll := fx.2.1 _ lx'
  have lk := fx.2.1 _ (mem_erase.mp kx).2
  have skips (u : Finset Point) (lu : IsLine X u) (nu : u.card=7) (avoid : u ∉ S x) :
      3 < (u \ (f ∪ (L ∪ K))).card := by
    have lf := lu.overlap E.lf (fun e => avoid (e.symm ▸ E.usersC x hx))
    have hl := lu.overlap ll (fun e => avoid (e.symm ▸ lx'))
    have hk := lu.overlap lk (fun e => avoid (e.symm ▸ (mem_erase.mp kx).2))
    have n := card_sdiff_add_card_inter u (f ∪ (L ∪ K))
    rw [inter_union_distrib_left,inter_union_distrib_left] at n
    have q := card_union_le (u ∩ f) (u ∩ L ∪ u ∩ K)
    have q2 := card_union_le (u ∩ L) (u ∩ K)
    omega
  have vz (t) (tX : t ∈ X) (tn : t ∉ f ∪ (L ∪ K)) (tx : t ≠ x) (ty : t ≠ y) :
      valAt t (P - R) = 0 := by
    have tf : t ∉ f := fun h => tn (mem_union_left _ h)
    have tl : t ∉ L := fun h => tn (mem_union_right _ (mem_union_left _ h))
    have tk : t ∉ K := fun h => tn (mem_union_right _ (mem_union_right _ h))
    rw [map_sub,(pp t tX tf tl tk).mpr tx,(rr t tX tf tl tk).mpr ty,sub_self]
  have np : p ∉ a \ (f ∪ (L ∪ K)) := fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_union_left _ pl))
  have sa : 4 < (insert p (a \ (f ∪ (L ∪ K)))).card := by
    rw [card_insert_of_notMem np]
    have := skips a g.la g.na an
    omega
  have za (t) (ht : t ∈ insert p (a \ (f ∪ (L ∪ K)))) : valAt t (P - R) = 0 := by
    rcases mem_insert.mp ht with rfl | h
    · rw [map_sub,p1,r1,sub_self]
    obtain ⟨ta,tn⟩ := mem_sdiff.mp h
    exact vz t (g.la.sub ta) tn (fun e => xa (e ▸ ta)) (fun e => ya (e ▸ ta))
  obtain ⟨_,A,da,oa⟩ := peel (n := 3) g.la (insert_subset pa sdiff_subset)
    ((totalDegree_sub _ _).trans (max_le dp dr)) sa za
  have zb (t) (ht : t ∈ b \ (f ∪ (L ∪ K))) : valAt t A = 0 := by
    obtain ⟨tb,tn⟩ := mem_sdiff.mp ht
    exact (oa _ (g.lb.sub tb) (disjoint_right.mp g.ab tb)).mpr
      (vz t (g.lb.sub tb) tn (fun e => xb (e ▸ tb)) (fun e => yb (e ▸ tb)))
  obtain ⟨_,B,db,ob⟩ := peel (n := 2) g.lb sdiff_subset da (skips b g.lb g.nb bn) zb
  have sh : 2 < (H \ (L ∪ K)).card := by
    have h := E.lh.overlap ll (fun e => disjoint_left.mp E.ah pa (e.symm ▸ pl))
    obtain ⟨q,qa,qk,_⟩ := unique_hit fx g.la g.na xa an (mem_erase.mp kx).2
    have hl := E.lh.overlap lk (fun e => disjoint_left.mp E.ah qa (e.symm ▸ qk))
    have t := card_sdiff_add_card_inter H (L ∪ K)
    rw [inter_union_distrib_left] at t
    have := card_union_le (H ∩ L) (H ∩ K)
    have := E.nh
    omega
  have xh : x ∉ H := fun h => xo (mem_union_right _ h)
  have zh (t) (ht : t ∈ H \ (L ∪ K)) : valAt t B = 0 := by
    obtain ⟨th,tn⟩ := mem_sdiff.mp ht
    have tx := E.lh.sub th
    rw [ob _ tx (disjoint_right.mp E.bh th),oa _ tx (disjoint_right.mp E.ah th)]
    exact vz t tx (fun h => (mem_union.mp h).elim (disjoint_right.mp E.fh th) tn)
      (fun e => xh (e ▸ th)) (fun e => yh (e ▸ th))
  obtain ⟨_,Q,dq,oq⟩ := peel (n := 1) E.lh sdiff_subset db sh zh
  refine ⟨Q,dq,?_,?_⟩
  · have xf : x ∉ f := fun h => xo (mem_union_left _ h)
    have xl := avoid_user E.first xc lx'
    have xk := avoid_user E.first xc (mem_erase.mp kx).2
    rw [Ne,oq _ xX xh,ob _ xX xb,oa _ xX xa,map_sub,(rr x xX xf xl xk).mpr xy,sub_zero]
    exact fun h => (pp x xX xf xl xk).mp h rfl
  intro t tx ta tb tf th tl tk tX tY
  rw [oq _ tx th,ob _ tx tb,oa _ tx ta]
  exact vz t tx (fun h => (mem_union.mp h).elim tf (fun u => (mem_union.mp u).elim tl tk)) tX tY

theorem Eight.no_second (E : Eight X a b c d Z S f H)
    (hx : x ∈ active c f H) (hy : y ∈ active c f H) (xy : x ≠ y)
    (lx : L ∈ rows S f x) (ly : L ∈ rows S f y)
    (kx : K ∈ rows S f x) (ky : K ∈ rows S f y) (kn : K ≠ L)
    {t : Point} (tx : t ∈ X) (ta : t ∉ a) (tb : t ∉ b) (td : t ∉ d) (tf : t ∉ f)
    (th : t ∉ H) (tl : t ∉ L) (tk : t ∉ K) (nx : t ≠ x) (ny : t ≠ y) : False := by
  obtain ⟨Q,dq,nq,o⟩ := E.twice hx (mem_union_left _ hy) xy lx ly kx ky kn
  have g := E.frame
  have xc := (mem_sdiff.mp hx).1
  have yc := (mem_sdiff.mp hy).1
  have bound (M) (hm : M ∈ rows S f x) : (active d f H ∩ M).card ≤ 1 := by
    have v := E.first x xc
    have mm := (mem_erase.mp hm).2
    exact (card_le_card (inter_subset_inter (show active d f H ⊆ d from sdiff_subset)
      (Subset.refl M))).trans (g.ld.overlap (v.1.2.1 _ mm) (fun eq => v.2.2.2 (eq.symm ▸ mm)))
  have many : 1 < (active d f H \ (L ∪ K)).card := by
    have cnt := card_sdiff_add_card_inter (active d f H) (L ∪ K)
    rw [inter_union_distrib_left,E.dsize] at cnt
    have := bound _ lx
    have := bound _ kx
    have := card_union_le (active d f H ∩ L) (active d f H ∩ K)
    omega
  have off (p) (hp : p ∈ active d f H \ (L ∪ K)) : valAt p Q = 0 := by
    obtain ⟨pd,pl⟩ := mem_sdiff.mp hp
    obtain ⟨pd,pn⟩ := mem_sdiff.mp pd
    obtain ⟨pz,pa,pb,pc,_⟩ := g.swap.outside pd
    exact o p pz pa pb (fun h => pn (mem_union_left _ h)) (fun h => pn (mem_union_right _ h))
      (fun h => pl (mem_union_left _ h)) (fun h => pl (mem_union_right _ h))
      (fun e => pc (e.symm ▸ xc)) (fun e => pc (e.symm ▸ yc))
  obtain ⟨_,R,dr,rr⟩ := peel (n := 0) g.ld (sdiff_subset.trans sdiff_subset) dq many off
  have z := (rr _ tx td).mpr (o t tx ta tb tf th tl tk nx ny)
  have bad := (rr _ (g.lc.sub xc) (disjoint_left.mp g.cd xc)).mp
  apply nq
  apply bad
  have eq := (totalDegree_eq_zero_iff_eq_C (p := R)).mp (by omega)
  rw [eq] at z ⊢
  simpa only [valAt,aeval_C] using z

theorem Eight.pair_bound (E : Eight X a b c d Z S f H) (kn : K ≠ L) :
    ((active c f H).filter fun t => L ∈ rows S f t ∧ K ∈ rows S f t).card ≤ 2 := by
  let W := (active c f H).filter fun t => L ∈ rows S f t ∧ K ∈ rows S f t
  by_contra! big
  change 2 < W.card at big
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < W.card by omega)
  have n := card_sdiff_add_card_inter W {x,y}
  have l := card_le_card (show W ∩ {x,y} ⊆ {x,y} from inter_subset_right)
  rw [card_pair xy] at l
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (W \ {x,y}).card by omega)
  obtain ⟨tw,ne⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at ne
  obtain ⟨xc,lx,kx⟩ := mem_filter.mp hx
  obtain ⟨yc,ly,ky⟩ := mem_filter.mp hy
  obtain ⟨tc,lt,kt⟩ := mem_filter.mp tw
  obtain ⟨tc,tn⟩ := mem_sdiff.mp tc
  obtain ⟨tx,ta,tb,td,_⟩ := E.frame.outside tc
  exact E.no_second xc yc xy lx ly kx ky kn tx ta tb td
    (fun h => tn (mem_union_left _ h)) (fun h => tn (mem_union_right _ h))
    (avoid_user E.first tc (mem_erase.mp lt).2) (avoid_user E.first tc (mem_erase.mp kt).2)
    ne.1 ne.2

theorem Eight.mark (E : Eight X a b c d Z S f H)
    (hx : x ∈ active c f H) (hy : y ∈ active d f H)
    (lx : L ∈ rows S f x) (ly : L ∈ rows S f y)
    (kx : K ∈ rows S f x) (ky : K ∈ rows S f y) (kn : K ≠ L)
    (pc : p ∈ active c f H) (pl : p ∈ L) (pk : p ∈ K) : False := by
  have g := E.frame
  have xc := (mem_sdiff.mp hx).1
  have yd := (mem_sdiff.mp hy).1
  have xy : x ≠ y := fun e => disjoint_left.mp g.cd xc (e.symm ▸ yd)
  obtain ⟨Q,dq,nq,o⟩ := E.twice hx (mem_union_right _ hy) xy lx ly kx ky kn
  have many : 1 < (active c f H \ {x,p}).card := by
    have n := card_sdiff_add_card_inter (active c f H) {x,p}
    have k := card_le_card (show active c f H ∩ {x,p} ⊆ {x,p} from inter_subset_right)
    have ne : x ≠ p := fun e => avoid_user E.first xc (mem_erase.mp lx).2 (e.symm ▸ pl)
    rw [card_pair ne] at k
    have := E.csize
    omega
  have off (t) (ht : t ∈ active c f H \ {x,p}) : valAt t Q = 0 := by
    obtain ⟨th,tn⟩ := mem_sdiff.mp ht
    obtain ⟨tc,toff⟩ := mem_sdiff.mp th
    simp only [mem_insert,mem_singleton,not_or] at tn
    obtain ⟨tx,ta,tb,td,_⟩ := g.outside tc
    have out (M) (hm : M ∈ rows S f x) (pm : p ∈ M) : t ∉ M := by
      intro tm
      have v := E.first x xc
      have mm := (mem_erase.mp hm).2
      have ne : c ≠ M := fun e => avoid_user E.first xc mm (e ▸ xc)
      exact tn.2 (card_le_one.mp (g.lc.overlap (v.1.2.1 _ mm) ne)
        t (mem_inter.mpr ⟨tc,tm⟩) p (mem_inter.mpr ⟨(mem_sdiff.mp pc).1,pm⟩))
    exact o t tx ta tb (fun h => toff (mem_union_left _ h)) (fun h => toff (mem_union_right _ h))
      (out L lx pl) (out K kx pk) tn.1 (fun e => td (e.symm ▸ yd))
  exact nq ((peel (n := 0) g.lc (sdiff_subset.trans sdiff_subset) dq many off).1 _ xc)

theorem Eight.low_ne (E : Eight X a b c d Z S f H)
    (hx : x ∈ active c f H) (hy : y ∈ active c f H)
    (lx : L ∈ rows S f x) (ly : L ∈ rows S f y)
    (kx : K ∈ rows S f x) (ky : K ∈ rows S f y) (kn : K ≠ L)
    (sl : (active Z f H ∩ L).card ≤ 1) (sk : (active Z f H ∩ K).card ≤ 1) : x = y := by
  by_contra xy
  have n := card_sdiff_add_card_inter (active Z f H) (L ∪ K)
  rw [inter_union_distrib_left] at n
  have m := card_union_le (active Z f H ∩ L) (active Z f H ∩ K)
  have r : (active Z f H).card = 3 := E.rem
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (active Z f H \ (L ∪ K)).card by omega)
  obtain ⟨tz,tlk⟩ := mem_sdiff.mp ht
  obtain ⟨tz,tfh⟩ := mem_sdiff.mp tz
  have nc : t ∉ c := fun tc => (E.frame.outside tc).2.2.2.2 tz
  have nd : t ∉ d := fun td => (E.frame.swap.outside td).2.2.2.2 tz
  rw [E.frame.residual] at tz
  obtain ⟨tx,tn⟩ := mem_sdiff.mp tz
  exact E.no_second hx hy xy lx ly kx ky kn tx
    (fun h => tn (mem_union_left _ (mem_union_left _ h)))
    (fun h => tn (mem_union_left _ (mem_union_right _ h))) nd
    (fun h => tfh (mem_union_left _ h)) (fun h => tfh (mem_union_right _ h))
    (fun h => tlk (mem_union_left _ h)) (fun h => tlk (mem_union_right _ h))
    (fun e => nc (e.symm ▸ (mem_sdiff.mp hx).1)) (fun e => nc (e.symm ▸ (mem_sdiff.mp hy).1))

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L : Finset Point} {S : Point → Finset (Finset Point)}

theorem Eight.endpoint (E : Eight X a b c d Z S f H) {p : Point}
    (pc : p ∈ c) (ph : p ∈ H) {A : Finset Point} (gap : Disjoint A H) (size : A.card = 6)
    (hit : ∀ M ∈ deck S c d f H, (M ∩ A).Nonempty) {t : Point} (ht : t ∈ A) :
    ∃ M ∈ deck S c d f H, p ∈ M ∧ t ∈ M := by
  let D := (deck S c d f H).filter fun l => p ∈ l
  have choosePt (M) (hM : M ∈ D) : ∃ z ∈ A, z ∈ M := by
    obtain ⟨z,hz⟩ := hit M (mem_filter.mp hM).1
    exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩
  choose! z za zm using choosePt
  have inj : Set.InjOn z D := by
    intro M hm N hn eq
    obtain ⟨m,pm⟩ := mem_filter.mp hm
    obtain ⟨n,pn⟩ := mem_filter.mp hn
    by_contra ne
    have ov := (E.hits M m).1.overlap (E.hits N n).1 ne
    have e := card_le_one.mp ov (z M) (mem_inter.mpr ⟨zm M hm,eq.symm ▸ zm N hn⟩)
      p (mem_inter.mpr ⟨pm,pn⟩)
    exact disjoint_left.mp gap (za M hm) (e.symm ▸ ph)
  have eq : D.image z = A := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr za) ?_
    rw [card_image_of_injOn inj,size]
    exact (E.full pc ph).ge
  obtain ⟨M,hM,rfl⟩ := mem_image.mp (show t ∈ D.image z by rw [eq];exact ht)
  exact ⟨M,(mem_filter.mp hM).1,(mem_filter.mp hM).2,zm M hM⟩

theorem Eight.exclusive (E : Eight X a b c d Z S f H) {p r : Point}
    (ph : p ∈ H) (rh : r ∈ H) (ne : r ≠ p) (Lmem : L ∈ deck S c d f H) (lr : r ∈ L) :
    p ∉ L := by
  obtain ⟨ll,⟨x,hx⟩,_⟩ := E.hits _ Lmem
  have n : L ≠ H := fun e => disjoint_left.mp E.ah (mem_sdiff.mp (mem_inter.mp hx).2).1
    (e ▸ (mem_inter.mp hx).1)
  exact fun pl => ne (card_le_one.mp (ll.overlap E.lh n)
    r (mem_inter.mpr ⟨lr,rh⟩) p (mem_inter.mpr ⟨pl,ph⟩))

theorem Eight.block (E : Eight X a b c d Z S f H) {p r : Point}
    (pc : p ∈ c) (ph : p ∈ H) (rh : r ∈ H) (ne : r ≠ p)
    {L : Finset Point} (Lmem : L ∈ deck S c d f H) (lr : r ∈ L) :
    (((family c d f H).filter fun x => L ∈ rows S f x).biUnion
      (fun x => (rows S f x).filter fun k => p ∈ k)).card ≤ 4 := by
  have np := E.exclusive ph rh ne Lmem lr
  obtain ⟨ll,⟨i,hi⟩,⟨j,hj⟩,_⟩ := E.hits L Lmem
  obtain ⟨il,ia⟩ := mem_inter.mp hi
  obtain ⟨jl,jb⟩ := mem_inter.mp hj
  obtain ⟨M,hm,pm,im⟩ := E.endpoint pc ph (E.ah.mono_left sdiff_subset) E.left_size
    (fun _ h => (E.hits _ h).2.1) ia
  obtain ⟨N,hn,pn,jn⟩ := E.endpoint pc ph (E.bh.mono_left sdiff_subset) E.right_size
    (fun _ h => (E.hits _ h).2.2.1) jb
  have mn : M ≠ N := by
    intro e
    have ov := ll.overlap (E.hits _ hm).1 (fun n => np (n.symm ▸ pm))
    have ij := card_le_one.mp ov i (mem_inter.mpr ⟨il,im⟩) j (mem_inter.mpr ⟨jl,e.symm ▸ jn⟩)
    exact disjoint_left.mp E.frame.ab (mem_sdiff.mp ia).1 (ij.symm ▸ (mem_sdiff.mp jb).1)
  let D := (deck S c d f H).filter fun l => p ∈ l
  have pair : ({M,N} : Finset (Finset Point)) ⊆ D := insert_subset
    (mem_filter.mpr ⟨hm,pm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hn,pn⟩))
  have small : (D \ {M,N}).card ≤ 4 := by
    rw [card_sdiff_of_subset pair,card_pair mn]
    unfold D
    rw [E.full pc ph]
  refine (card_le_card ?_).trans small
  intro K hk
  obtain ⟨x,hx,kx⟩ := mem_biUnion.mp hk
  obtain ⟨u,v⟩ := mem_filter.mp hx
  obtain ⟨w,pk⟩ := mem_filter.mp kx
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,u,w⟩,pk⟩,?_⟩
  have kl : K ≠ L := fun e => np (e ▸ pk)
  obtain ⟨cov,an,xa,xb,_⟩ := E.any u
  have useK : K ∈ (S x).erase L := mem_erase.mpr ⟨kl,mem_of_mem_erase w⟩
  simp only [mem_insert,mem_singleton]
  rintro (e|e)
  · obtain ⟨_,_,_,un⟩ := unique_hit cov E.frame.la E.frame.na xa an (mem_of_mem_erase v)
    exact (un i (mem_sdiff.mp ia).1).mpr il (mem_biUnion.mpr ⟨K,useK,e.symm ▸ im⟩)
  obtain ⟨_,_,_,un⟩ := unique_hit cov E.frame.lb E.frame.nb xb (E.right_info _ u) (mem_of_mem_erase v)
  exact (un j (mem_sdiff.mp jb).1).mpr jl (mem_biUnion.mpr ⟨K,useK,e.symm ▸ jn⟩)

theorem Eight.no_three (E : Eight X a b c d Z S f H) {p r : Point}
    (pc : p ∈ c) (ph : p ∈ H) (rh : r ∈ H) (ne : r ≠ p)
    {L : Finset Point} (Lmem : L ∈ deck S c d f H) (lr : r ∈ L)
    (pair : ∀ M ∈ deck S c d f H, p ∈ M →
      ((active d f H).filter fun x => L ∈ rows S f x ∧ M ∈ rows S f x).card ≤ 2) :
    ¬ (3 ≤ ((active c f H).filter fun x => L ∈ rows S f x).card ∧
      3 ≤ ((active d f H).filter fun x => L ∈ rows S f x).card) := by
  let C := (active c f H).filter fun x => L ∈ rows S f x
  let D := (active d f H).filter fun x => L ∈ rows S f x
  rintro ⟨c3,d3⟩
  change 3 ≤ C.card at c3
  change 3 ≤ D.card at d3
  have pickM (x) (hx : x ∈ family c d f H) : ∃ M ∈ rows S f x, p ∈ M :=
    mem_biUnion.mp ((E.demand hx).2.2.2 ph)
  choose! k hk kp using pickM
  have cf (x) (hx : x ∈ C) : x ∈ family c d f H := mem_union_left _ (mem_filter.mp hx).1
  have df (x) (hx : x ∈ D) : x ∈ family c d f H := mem_union_right _ (mem_filter.mp hx).1
  have same (x) (hx : x ∈ C) (y) (hy : y ∈ family c d f H) (eq : k x = k y) : x = y := by
    by_contra n
    exact E.no_own (mem_filter.mp hx).1 hy n (hk _ (cf _ hx)) (eq.symm ▸ hk _ hy)
      pc ph (kp _ (cf _ hx))
  have sz : (C.image k).card = C.card :=
    card_image_of_injOn fun x hx y hy => same x hx y (cf y hy)
  have disj : Disjoint (C.image k) (D.image k) := by
    apply disjoint_left.mpr
    intro M hm hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨y,hy,eq⟩ := mem_image.mp hn
    have e := same _ hx _ (df _ hy) eq.symm
    exact disjoint_left.mp E.frame.cd (mem_sdiff.mp (mem_filter.mp hx).1).1
      (e.symm ▸ (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have two : 1 < (D.image k).card := by
    by_contra! few
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    have bound := pair (k x) (mem_biUnion.mpr ⟨x,df _ hx,hk _ (df _ hx)⟩) (kp _ (df _ hx))
    have le : D.card ≤ 2 := by
      refine (card_le_card ?_).trans bound
      intro y hy
      have e := card_le_one.mp few (k x) (mem_image_of_mem _ hx) (k y) (mem_image_of_mem _ hy)
      obtain ⟨m,n⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨m,n,e.symm ▸ hk _ (df _ hy)⟩
    omega
  have n : (C.image k ∪ D.image k).card ≤ 4 := by
    refine (card_le_card ?_).trans (E.block pc ph rh ne Lmem lr)
    intro M hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨cf _ hx,(mem_filter.mp hx).2⟩,
        mem_filter.mpr ⟨hk _ (cf _ hx),kp _ (cf _ hx)⟩⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨df _ hx,(mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨hk _ (df _ hx),kp _ (df _ hx)⟩⟩
  rw [card_union_of_disjoint disj,sz] at n
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L : Finset Point} {S : Point → Finset (Finset Point)}

theorem Eight.residual_inj (E : Eight X a b c d Z S f H) :
    Function.Injective (samples (Z \ (f ∪ H)) 1) := by
  have eq : Z \ (f ∪ H) = (Z \ f) \ H := by
    ext t; simp only [mem_sdiff,mem_union]; tauto
  rw [eq]
  exact restrict_away (d := 1) (restrict_away (d := 2) E.frame.unique E.lf) E.lh

theorem shadow_linear {R N : Finset Point} {P : Curve} {x p : Point}
    (ln : IsLine X N) (sub : R ⊆ N) (two : 1 < R.card)
    (dp : P.totalDegree ≤ 1) (off : ∀ t ∈ R, valAt t P = 0)
    (xx : x ∈ X) (np : valAt x P ≠ 0) (px : p ∈ X) (zp : valAt p P = 0) :
    p ∈ N := by
  by_contra pn
  obtain ⟨all,R',dr,er⟩ := peel (n := 0) ln sub dp two off
  have n := mt (er _ xx (fun h => np (all _ h))).mp np
  have z := (er _ px pn).mpr zp
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp dr)
  apply n
  rw [eq] at z ⊢
  simpa only [valAt,aeval_C] using z

theorem Eight.shadow (E : Eight X a b c d Z S f H) {L : Finset Point}
    (_ld : L ∈ deck S c d f H) {x y : Point} (hx : x ∈ active c f H)
    (hy : y ∈ active c f H) (ne : x ≠ y) (lx : L ∈ rows S f x) (ly : L ∈ rows S f y)
    (small : ((Z \ (f ∪ H)) ∩ L).card ≤ 1) :
    ((Z \ (f ∪ H)) ∩ L).card = 1 ∧ ∀ N, IsLine X N → ((Z \ (f ∪ H)) \ L) ⊆ N →
      ∀ p ∈ active c f H, p ∉ L → p ≠ x → p ≠ y → p ∈ N := by
  obtain ⟨Q,dq,nq,o⟩ := E.joint hx (mem_union_left _ hy) ne lx ly
  have g := E.frame
  have xc := (mem_sdiff.mp hx).1
  have yc := (mem_sdiff.mp hy).1
  have xX := g.lc.sub xc
  have many : 2 < (active d f H \ L).card := by
    have lt := (E.first x xc)
    have ll := lt.1.2.1 _ (mem_erase.mp lx).2
    have low := g.ld.overlap ll (fun e => lt.2.2.2 (e.symm ▸ (mem_erase.mp lx).2))
    have sm := card_le_card (show active d f H ∩ L ⊆ d ∩ L from inter_subset_inter sdiff_subset (Subset.refl _))
    have cnt := card_sdiff_add_card_inter (active d f H) L
    have := E.dsize
    omega
  have off (t) (ht : t ∈ active d f H \ L) : valAt t Q = 0 := by
    obtain ⟨td,tl⟩ := mem_sdiff.mp ht
    obtain ⟨td,tn⟩ := mem_sdiff.mp td
    obtain ⟨tz,ta,tb,tc,_⟩ := g.swap.outside td
    exact o t tz ta tb (fun h => tn (mem_union_left _ h)) (fun h => tn (mem_union_right _ h))
      tl (fun h => tc (h.symm ▸ xc)) (fun h => tc (h.symm ▸ yc))
  obtain ⟨_,P,dp,ep⟩ := peel (n := 1) g.ld (sdiff_subset.trans sdiff_subset) dq many off
  have np : valAt x P ≠ 0 := mt (ep _ xX (disjoint_left.mp g.cd xc)).mp nq
  let R := Z \ (f ∪ H)
  have offR (t) (ht : t ∈ R \ L) : valAt t P = 0 := by
    obtain ⟨tr,tl⟩ := mem_sdiff.mp ht
    obtain ⟨tz,tn⟩ := mem_sdiff.mp tr
    have tx : t ≠ x := fun eq => (g.outside xc).2.2.2.2 (eq ▸ tz)
    have ty : t ≠ y := fun eq => (g.outside yc).2.2.2.2 (eq ▸ tz)
    rw [g.residual] at tz
    simp only [mem_sdiff,mem_union,not_or] at tz tn
    exact (ep t tz.1 tz.2.2.2).mpr
      (o t tz.1 tz.2.1.1 tz.2.1.2 tn.1 tn.2 tl tx ty)
  constructor
  · refine le_antisymm small ?_
    by_contra! bad
    have em : R ∩ L = ∅ := card_eq_zero.mp (by exact Nat.lt_one_iff.mp bad)
    have gap := disjoint_iff_inter_eq_empty.mpr em
    let K : DSpace 1 := ⟨P,(mem_restrictTotalDegree _ _ _).mpr dp⟩
    have kz : K = 0 := by
      apply E.residual_inj
      rw [map_zero]
      funext t
      exact offR _ (mem_sdiff.mpr ⟨t.property,disjoint_left.mp gap t.property⟩)
    have z : P = 0 := congrArg Subtype.val kz
    exact np (by rw [z,map_zero])
  intro N ln sub p hp pl px py
  obtain ⟨pc,pn⟩ := mem_sdiff.mp hp
  obtain ⟨pz,pa,pb,pd,_⟩ := g.outside pc
  have two : 1 < (R \ L).card := by
    have h := card_sdiff_add_card_inter R L
    unfold R at h ⊢
    have := E.rem
    omega
  exact shadow_linear ln sub two dp offR xX np pz ((ep p pz pd).mpr
    (o p pz pa pb (fun h => pn (mem_union_left _ h)) (fun h => pn (mem_union_right _ h)) pl px py))

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

def fans (S : Point → Finset (Finset Point)) (c f H L : Finset Point) :=
  (active c f H).filter fun x => L ∈ rows S f x

structure Duo (S : Point → Finset (Finset Point)) (c d f H : Finset Point)
    (r : Point) (L K : Finset Point) : Prop where
  rh : r ∈ H
  rc : r ∉ c
  rd : r ∉ d
  ne : L ≠ K
  ld : L ∈ deck S c d f H
  kd : K ∈ deck S c d f H
  lr : r ∈ L
  kr : r ∈ K
  all : ∀ x ∈ family c d f H, L ∈ rows S f x ∨ K ∈ rows S f x

theorem Eight.duo (E : Eight X a b c d Z S f H) (hr : r ∈ H \ (c ∪ d))
    (two : ((deck S c d f H).filter fun l => r ∈ l).card = 2) :
    ∃ L K, Duo S c d f H r L K := by
  obtain ⟨L,K,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨ld,lr⟩ := mem_filter.mp (show L ∈ (deck S c d f H).filter fun l => r ∈ l by rw [eq];simp)
  obtain ⟨kd,kr⟩ := mem_filter.mp (show K ∈ (deck S c d f H).filter fun l => r ∈ l by rw [eq];simp)
  obtain ⟨rh,rn⟩ := mem_sdiff.mp hr
  refine ⟨L,K,rh,fun h => rn (mem_union_left _ h),fun h => rn (mem_union_right _ h),ne,ld,kd,lr,kr,?_⟩
  intro t ht
  obtain ⟨M,mt,rm⟩ := mem_biUnion.mp ((E.demand ht).2.2.2 rh)
  have md : M ∈ deck S c d f H := mem_biUnion.mpr ⟨t,ht,mt⟩
  have m : M ∈ (deck S c d f H).filter fun l => r ∈ l := mem_filter.mpr ⟨md,rm⟩
  rw [eq,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact .inl mt
  exact .inr mt

theorem Duo.rev (P : Duo S c d f H r L K) : Duo S c d f H r K L :=
  ⟨P.rh,P.rc,P.rd,P.ne.symm,P.kd,P.ld,P.kr,P.lr,fun t ht => (P.all t ht).symm⟩

theorem Duo.swap (P : Duo S c d f H r L K) : Duo S d c f H r L K := by
  refine ⟨P.rh,P.rd,P.rc,P.ne,?_,?_,P.lr,P.kr,?_⟩
  · unfold deck family; rw [union_comm]; exact P.ld
  · unfold deck family; rw [union_comm]; exact P.kd
  unfold family; rw [union_comm]; exact P.all

theorem Duo.cross (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (Q : Duo S c d f H s M N) (ne : r ≠ s) : L ≠ M := by
  intro e
  exact E.exclusive Q.rh P.rh ne P.ld P.lr (e.symm ▸ Q.lr)

theorem Duo.disjoint (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (tx : x ∈ L) (ty : x ∈ K) : x = r :=
  card_le_one.mp ((E.hits _ P.ld).1.overlap (E.hits _ P.kd).1 P.ne) x
    (mem_inter.mpr ⟨tx,ty⟩) r (mem_inter.mpr ⟨P.lr,P.kr⟩)

theorem Duo.has (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H) :
    ∃ x ∈ active c f H, L ∈ rows S f x := by
  by_contra h
  exact E.not_all K fun x hx => (P.all x (mem_union_left _ hx)).resolve_left (fun q => h ⟨x,hx,q⟩)

theorem Duo.lab (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H) :
    (active c f H ∩ L).Nonempty := by
  obtain ⟨x,hx,lx⟩ := P.has E
  obtain ⟨y,hy,ly⟩ := P.swap.has E.swap
  have xy : x ≠ y := fun e =>
    disjoint_left.mp E.frame.cd (mem_sdiff.mp hx).1 (e.symm ▸ (mem_sdiff.mp hy).1)
  exact E.share hx (mem_union_right _ hy) xy lx ly

theorem Duo.cap (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H) :
    (active c f H ∩ L).card ≤ 1 := by
  have cl : c ≠ L := fun e => P.rc (e.symm ▸ P.lr)
  exact (card_le_card (inter_subset_inter (show active c f H ⊆ c from sdiff_subset)
    (Subset.refl L))).trans (E.frame.lc.overlap (E.hits _ P.ld).1 cl)

theorem Duo.count (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H) :
    4 ≤ (fans S c f H L).card + (fans S c f H K).card := by
  have sub : active c f H ⊆ fans S c f H L ∪ fans S c f H K := by
    intro x hx
    rcases P.all x (mem_union_left _ hx) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  rw [← E.csize]
  exact (card_le_card sub).trans (card_union_le ..)

theorem Duo.few (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H) :
    ¬ (3 ≤ (fans S c f H L).card ∧ 3 ≤ (fans S d f H L).card) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (c ∩ H).card by rw [E.ch]; decide)
  obtain ⟨pc,ph⟩ := mem_inter.mp hp
  have ne : r ≠ p := fun e => P.rc (e.symm ▸ pc)
  exact E.no_three pc ph P.rh ne P.ld P.lr fun M _ pm =>
    E.swap.pair_bound (fun e => E.exclusive ph P.rh ne P.ld P.lr (e ▸ pm))

theorem Duo.no_big (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (two : 2 ≤ (fans S c f H K).card) (big : 2 ≤ (active Z f H ∩ L).card) : False := by
  have tr : (active Z f H).card = 3 := E.rem
  have sub : active Z f H ∩ L ⊆ active Z f H \ K := by
    intro x hx
    obtain ⟨xt,xl⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨xt,fun xk => (mem_sdiff.mp xt).2 (mem_union_right _ ?_)⟩
    exact (P.disjoint E xl xk).symm ▸ P.rh
  have cnt := card_sdiff_add_card_inter (active Z f H) K
  have t := card_le_card sub
  have small : (active Z f H ∩ K).card ≤ 1 := by omega
  obtain ⟨x,hx⟩ := P.lab E
  obtain ⟨xc,xl⟩ := mem_inter.mp hx
  have xk := (P.all x (mem_union_left _ xc)).resolve_left fun h =>
    avoid_user E.first (mem_sdiff.mp xc).1 (mem_erase.mp h).2 xl
  obtain ⟨y,hy⟩ : ∃ y ∈ fans S c f H K, x ≠ y := by
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (fans S c f H K).card by omega)
    by_cases eq : x = u
    · exact ⟨v,hv,eq.symm ▸ uv⟩
    exact ⟨u,hu,eq⟩
  obtain ⟨yf,xy⟩ := hy
  obtain ⟨yc,yk⟩ := mem_filter.mp yf
  obtain ⟨eq,sh⟩ := E.shadow P.kd xc yc xy xk yk small
  change (active Z f H ∩ K).card = 1 at eq
  have eq' : active Z f H ∩ L = active Z f H \ K :=
    eq_of_subset_of_card_le sub (by omega)
  have incl : active Z f H \ K ⊆ L := by rw [← eq']; exact inter_subset_right
  have good : 0 < ((active c f H \ K) \ {x,y}).card := by
    have n := card_sdiff_add_card_inter (active c f H) K
    have m := P.rev.cap E
    have k := card_sdiff_add_card_inter (active c f H \ K) {x,y}
    have l := card_le_card (show (active c f H \ K) ∩ {x,y} ⊆ {x,y} from inter_subset_right)
    rw [card_pair xy] at l
    have := E.csize
    omega
  obtain ⟨u,hu⟩ := card_pos.mp good
  obtain ⟨uk,un⟩ := mem_sdiff.mp hu
  obtain ⟨uc,uk⟩ := mem_sdiff.mp uk
  simp only [mem_insert,mem_singleton,not_or] at un
  have ul := sh L (E.hits _ P.ld).1 incl u uc uk un.1 un.2
  exact un.1 (card_le_one.mp (P.cap E) u (mem_inter.mpr ⟨uc,ul⟩) x hx)

theorem Duo.low (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H) :
    (active Z f H ∩ L).card ≤ 1 := by
  by_contra! big
  by_cases two : 2 ≤ (fans S c f H K).card
  · exact P.no_big E two big
  apply P.swap.no_big E.swap _ big
  have a := P.count E
  have b := P.swap.count E.swap
  have w := P.few E
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L : Finset Point} {S : Point → Finset (Finset Point)}

theorem Eight.two_through (E : Eight X a b c d Z S f H) {r : Point} (rh : r ∈ H) :
    2 ≤ ((deck S c d f H).filter fun l => r ∈ l).card := by
  by_contra! few
  let D := (deck S c d f H).filter fun l => r ∈ l
  have one : D.card ≤ 1 := Nat.le_of_lt_succ few
  have hit (x) (hx : x ∈ active c f H) : ∃ K ∈ rows S f x, K ∈ D := by
    obtain ⟨M,hm,rm⟩ := mem_biUnion.mp ((E.demand (mem_union_left _ hx)).2.2.2 rh)
    exact ⟨M,hm,mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_union_left _ hx,hm⟩,rm⟩⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (active c f H).card by rw [E.csize];decide)
  obtain ⟨K,_,hk⟩ := hit _ hx
  apply E.not_all K
  intro y hy
  obtain ⟨M,my,hm⟩ := hit _ hy
  exact (card_le_one.mp one _ hk _ hm).symm ▸ my

theorem Eight.low_pair (E : Eight X a b c d Z S f H) :
    (deck S c d f H).card ≤ 24 ∧
      ∃ r ∈ H \ (c ∪ d), ∃ s ∈ H \ (c ∪ d), r ≠ s ∧
        ((deck S c d f H).filter fun l => r ∈ l).card = 2 ∧
        ((deck S c d f H).filter fun l => s ∈ l).card = 2 := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (c ∩ H).card by rw [E.ch];decide)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (d ∩ H).card by rw [E.dh];decide)
  obtain ⟨pc,ph⟩ := mem_inter.mp hp
  obtain ⟨qd,qh⟩ := mem_inter.mp hq
  have pq : p ≠ q := fun e => disjoint_left.mp E.frame.cd pc (e.symm ▸ qd)
  have full : ∀ t ∈ ({p,q} : Finset Point), ((deck S c d f H).filter fun l => t ∈ l).card = 6 := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact E.full pc ph
    have h := E.swap.full qd qh
    unfold deck family at h
    rw [union_comm] at h
    exact h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (active c f H).card by rw [E.csize];decide)
  have xu : x ∈ family c d f H := mem_union_left _ hx
  have sub : rows S f x ⊆ deck S c d f H := fun _ h => mem_biUnion.mpr ⟨x,xu,h⟩
  obtain ⟨sz,r,hr,s,hs,ne,nr,ns⟩ := ChainSix.low_pair (X := X) (A₀ := a) (B₀ := b)
    (L := deck S c d f H) (T := rows S f x) E.left_size E.right_size E.nh
    sdiff_subset sdiff_subset E.frame.la E.frame.lb E.lh E.frame.ab E.ah E.bh E.hits
    ph qh pq full ⟨sub,E.demand xu⟩
  have away (t) (ht : t ∈ H \ {p,q}) : t ∈ H \ (c ∪ d) := by
    obtain ⟨th,tn⟩ := mem_sdiff.mp ht
    refine mem_sdiff.mpr ⟨th,?_⟩
    intro h
    apply tn
    rcases mem_union.mp h with tc | td
    · exact mem_insert.mpr (Or.inl (card_le_one.mp E.ch.le _ (mem_inter.mpr ⟨tc,th⟩) _ hp))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      (card_le_one.mp E.dh.le _ (mem_inter.mpr ⟨td,th⟩) _ hq)))
  exact ⟨sz,r,away _ hr,s,away _ hs,ne,le_antisymm nr (E.two_through (mem_sdiff.mp hr).1),
    le_antisymm ns (E.two_through (mem_sdiff.mp hs).1)⟩

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

theorem Eight.shared_cap (E : Eight X a b c d Z S f H) (ne : L ≠ K)
    (ll : (active Z f H ∩ L).card ≤ 1) (lk : (active Z f H ∩ K).card ≤ 1) :
    (fans S c f H L ∩ fans S c f H K).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨lx,kx⟩ := mem_inter.mp hx
  obtain ⟨ly,ky⟩ := mem_inter.mp hy
  obtain ⟨xc,lx⟩ := mem_filter.mp lx
  obtain ⟨yc,ly⟩ := mem_filter.mp ly
  exact E.low_ne xc yc lx ly (mem_filter.mp kx).2 (mem_filter.mp ky).2 ne.symm ll lk

theorem Duo.boundFans (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (Q : Duo S c d f H s M N) (ne : r ≠ s) :
    (fans S c f H L).card ≤ 2 := by
  have m := E.shared_cap (P.cross E Q ne) (P.low E) (Q.low E)
  have n := E.shared_cap (P.cross E Q.rev ne) (P.low E) (Q.rev.low E)
  have sub : fans S c f H L ⊆
      fans S c f H L ∩ fans S c f H M ∪ fans S c f H L ∩ fans S c f H N := by
    intro x hx
    have xc := (mem_filter.mp hx).1
    rcases Q.all x (mem_union_left _ xc) with mx|nx
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨xc,mx⟩⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨xc,nx⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by omega))

theorem Duo.fanSize (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (Q : Duo S c d f H s M N) (ne : r ≠ s) :
    (fans S c f H L).card = 2 := by
  have l := P.boundFans E Q ne
  have k := P.rev.boundFans E Q ne
  have := P.count E
  omega

theorem Duo.link (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (mk : M ≠ K) (lm : (active Z f H ∩ M).card ≤ 1)
    (fm : (fans S c f H M).card = 2) :
    ∃ x ∈ active c f H, L ∈ rows S f x ∧ M ∈ rows S f x := by
  by_contra no
  have sub : fans S c f H M ⊆ fans S c f H M ∩ fans S c f H K := by
    intro t ht
    obtain ⟨tc,tm⟩ := mem_filter.mp ht
    have tk := (P.all t (mem_union_left _ tc)).resolve_left fun h => no ⟨t,tc,h,tm⟩
    exact mem_inter.mpr ⟨ht,mem_filter.mpr ⟨tc,tk⟩⟩
  have := (card_le_card sub).trans (E.shared_cap mk lm (P.rev.low E))
  omega

theorem Duo.uniqueMark (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (lm : (active Z f H ∩ M).card ≤ 1)
    (fm : (fans S c f H M).card = 2) (gm : (fans S d f H M).card = 2)
    (pc : p ∈ active c f H) (pl : p ∈ L) (pm : p ∈ M) : L = M := by
  by_contra ne
  have mk : M ≠ K := by
    intro h
    exact P.rc (P.disjoint E pl (h ▸ pm) ▸ (mem_sdiff.mp pc).1)
  obtain ⟨x,xc,lx,mx⟩ := P.link E mk lm fm
  obtain ⟨y,yd,ly,my⟩ := P.swap.link E.swap mk lm gm
  exact E.mark xc yd lx ly mx my (Ne.symm ne) pc pl pm

def Good (S : Point → Finset (Finset Point)) (c d f H L : Finset Point) :=
  (∃ r K, Duo S c d f H r L K) ∧ (fans S c f H L).card = 2 ∧ (fans S d f H L).card = 2

theorem Duo.good (P : Duo S c d f H r L K) (E : Eight X a b c d Z S f H)
    (Q : Duo S c d f H s M N) (ne : r ≠ s) : Good S c d f H L :=
  ⟨⟨r,K,P⟩,P.fanSize E Q ne,P.swap.fanSize E.swap Q.swap ne⟩

theorem Good.tag (G : Good S c d f H L) (E : Eight X a b c d Z S f H) :
    ∃ t ∈ active c f H, t ∉ L ∧ L ∉ rows S f t ∧
      ∃ z ∈ active Z f H, ∀ N, IsLine X N → (active Z f H).erase z ⊆ N → t ∈ N := by
  obtain ⟨⟨r,K,P⟩,cnt,_⟩ := G
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (fans S c f H L).card by omega)
  have good : 0 < ((active c f H \ L) \ fans S c f H L).card := by
    have m := P.cap E
    have n := card_sdiff_add_card_inter (active c f H) L
    have k := card_sdiff_add_card_inter (active c f H \ L) (fans S c f H L)
    have l := card_le_card (show (active c f H \ L) ∩ fans S c f H L ⊆
      fans S c f H L from inter_subset_right)
    have := E.csize
    omega
  obtain ⟨t,ht⟩ := card_pos.mp good
  obtain ⟨tc,tn⟩ := mem_sdiff.mp ht
  obtain ⟨tc,tl⟩ := mem_sdiff.mp tc
  obtain ⟨xc,lx⟩ := mem_filter.mp hx
  obtain ⟨yc,ly⟩ := mem_filter.mp hy
  obtain ⟨eq,sh⟩ := E.shadow P.ld xc yc xy lx ly (P.low E)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (active Z f H ∩ L).card by
    change (active Z f H ∩ L).card = 1 at eq
    rw [eq]; decide)
  obtain ⟨zr,zl⟩ := mem_inter.mp hz
  refine ⟨t,tc,tl,fun q => tn (mem_filter.mpr ⟨tc,q⟩),z,zr,?_⟩
  intro N ln sub
  apply sh N ln _ t tc tl (fun h => tn (h.symm ▸ hx)) (fun h => tn (h.symm ▸ hy))
  intro u hu
  obtain ⟨ur,ul⟩ := mem_sdiff.mp hu
  exact sub (mem_erase.mpr ⟨fun h => ul (h.symm ▸ zl),ur⟩)

variable {U : Finset (Finset Point)}

theorem Eight.markAll (E : Eight X a b c d Z S f H)
    (four : U.card = 4) (good : ∀ L ∈ U, Good S c d f H L) (tc : x ∈ active c f H) :
    ∃ L ∈ U, x ∈ L := by
  have pick (L) (h : L ∈ U) : ∃ t ∈ active c f H, t ∈ L := by
    obtain ⟨_,_,P⟩ := (good L h).1
    obtain ⟨t,ht⟩ := P.lab E
    exact ⟨t,mem_inter.mp ht⟩
  choose! m hm lm using pick
  have inj : Set.InjOn m ↑U := by
    intro L hl M hu e
    obtain ⟨_,_,P⟩ := (good L hl).1
    obtain ⟨⟨_,_,Q⟩,fm,gm⟩ := good M hu
    exact P.uniqueMark E (Q.low E) fm gm (hm _ hl) (lm _ hl) (e.symm ▸ lm _ hu)
  have sub : U.image m ⊆ active c f H := by
    intro t ht
    obtain ⟨L,hl,rfl⟩ := mem_image.mp ht
    exact hm _ hl
  have eq : U.image m = active c f H :=
    eq_of_subset_of_card_le sub (by rw [card_image_iff.mpr inj,four,E.csize])
  obtain ⟨L,hl,e⟩ := mem_image.mp (eq.symm ▸ tc : x ∈ U.image m)
  exact ⟨L,hl,e ▸ lm _ hl⟩

theorem Eight.shadowClash (E : Eight X a b c d Z S f H)
    (hr : r ∈ active Z f H) (xc : x ∈ active c f H) (yc : y ∈ active c f H)
    (a1 : ∀ N, IsLine X N → (active Z f H).erase r ⊆ N → x ∈ N)
    (a2 : ∀ N, IsLine X N → (active Z f H).erase r ⊆ N → y ∈ N) : x = y := by
  have two : ((active Z f H).erase r).card = 2 := by
    rw [card_erase_of_mem hr,show (active Z f H).card = 3 from E.rem]
  obtain ⟨p,q,ne,e⟩ := card_eq_two.mp two
  have sub : (active Z f H).erase r ⊆ Z := (erase_subset _ _).trans sdiff_subset
  rw [e] at sub
  have pz := sub (show p ∈ ({p,q} : Finset Point) by simp)
  have qz := sub (show q ∈ ({p,q} : Finset Point) by simp)
  have zx : Z ⊆ X := by rw [E.frame.residual];exact sdiff_subset
  obtain ⟨N,ln,pn,qn⟩ := line_through (zx pz) (zx qz) ne
  have inc : (active Z f H).erase r ⊆ N := by rw [e]; exact insert_subset pn (singleton_subset_iff.mpr qn)
  have nc : N ≠ c := fun h => (E.frame.outside (h ▸ pn : p ∈ c)).2.2.2.2 pz
  exact card_le_one.mp (ln.overlap E.frame.lc nc)
    x (mem_inter.mpr ⟨a1 N ln inc,(mem_sdiff.mp xc).1⟩)
    y (mem_inter.mpr ⟨a2 N ln inc,(mem_sdiff.mp yc).1⟩)

theorem Eight.pigeon (E : Eight X a b c d Z S f H)
    (four : U.card = 4) (good : ∀ L ∈ U, Good S c d f H L)
    (bound : ∀ t ∈ active c f H, (U \ rows S f t).card ≤ 2) : False := by
  have pick (L) (h : L ∈ U) := (good L h).tag E
  choose! t tc tl miss z zr sh using pick
  have inj : Set.InjOn z ↑U := by
    intro L hl M hm eq
    by_contra ne
    have ht := E.shadowClash (zr _ hl) (tc _ hl) (tc _ hm) (sh _ hl) (eq.symm ▸ sh _ hm)
    obtain ⟨N,hn,tn⟩ := E.markAll four good (tc _ hl)
    have nl : N ≠ L := fun e => tl _ hl (e ▸ tn)
    have nm : N ≠ M := fun e => tl _ hm (by rw [← ht,← e]; exact tn)
    have mn : M ∉ rows S f (t L) := ht.symm ▸ miss _ hm
    have nn : N ∉ rows S f (t L) := fun h =>
      avoid_user E.first (mem_sdiff.mp (tc _ hl)).1 (mem_erase.mp h).2 tn
    have sub : ({N,L,M} : Finset (Finset Point)) ⊆ U \ rows S f (t L) :=
      insert_subset (mem_sdiff.mpr ⟨hn,nn⟩) (insert_subset (mem_sdiff.mpr ⟨hl,miss _ hl⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hm,mn⟩)))
    have bad := (card_le_card sub).trans (bound _ (tc _ hl))
    rw [card_insert_of_notMem (by simpa only [mem_insert,mem_singleton,not_or] using And.intro nl nm),
      card_pair ne] at bad
    omega
  have sub : U.image z ⊆ active Z f H := by
    intro u hu
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hu
    exact zr _ hl
  have bad := card_le_card sub
  rw [card_image_iff.mpr inj,four,show (active Z f H).card = 3 from E.rem] at bad
  omega

theorem Eight.closed (E : Eight X a b c d Z S f H) : False := by
  obtain ⟨_,r,hr,s,hs,ne,ar,as'⟩ := E.low_pair
  obtain ⟨L,K,P⟩ := E.duo hr ar
  obtain ⟨M,N,Q⟩ := E.duo hs as'
  let A : Finset (Finset Point) := {L,K}
  let B : Finset (Finset Point) := {M,N}
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro T ht hu
    simp only [A,B,mem_insert,mem_singleton] at ht hu
    rcases ht with rfl|rfl
    · exact hu.elim (P.cross E Q ne) (P.cross E Q.rev ne)
    exact hu.elim (P.rev.cross E Q ne) (P.rev.cross E Q.rev ne)
  have four : (A ∪ B).card = 4 := by
    rw [card_union_of_disjoint dis,show A.card = 2 from card_pair P.ne,
      show B.card = 2 from card_pair Q.ne]
  apply E.pigeon four
  · intro T ht
    simp only [A,B,mem_union,mem_insert,mem_singleton] at ht
    rcases ht with (rfl|rfl)|(rfl|rfl)
    · exact P.good E Q ne
    · exact P.rev.good E Q ne
    · exact Q.good E P ne.symm
    exact Q.rev.good E P ne.symm
  intro t ht
  have left : (A ∩ rows S f t).Nonempty := by
    rcases P.all _ (mem_union_left _ ht) with h|h
    · exact ⟨L,mem_inter.mpr ⟨by simp [A],h⟩⟩
    exact ⟨K,mem_inter.mpr ⟨by simp [A],h⟩⟩
  have right : (B ∩ rows S f t).Nonempty := by
    rcases Q.all _ (mem_union_left _ ht) with h|h
    · exact ⟨M,mem_inter.mpr ⟨by simp [B],h⟩⟩
    exact ⟨N,mem_inter.mpr ⟨by simp [B],h⟩⟩
  have cnt := card_sdiff_add_card_inter (A ∪ B) (rows S f t)
  rw [union_inter_distrib_right,card_union_of_disjoint
    (dis.mono (inter_subset_left) (inter_subset_left))] at cnt
  have h1 := card_pos.mpr left
  have h2 := card_pos.mpr right
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z : Finset Point} {F : Point → Finset (Point × Point)}
  {T : Point → Finset (Point × Point)}
abbrev Cell := Point × Point
def cells (X a b : Finset Point) (T : Point → Finset Cell) (e : Cell) : Finset Point :=
  insert e.1 (insert e.2 ((X \ (a ∪ b)).filter fun x => e ∈ T x))

def Grid (X a b : Finset Point) (T : Point → Finset Cell) : Prop :=
  (∀ x, T x ⊆ a ×ˢ b) ∧ ∀ e ∈ a ×ˢ b, IsLine X (cells X a b T e)

def Matches (X a b c d : Finset Point) (F T : Point → Finset Cell) : Prop :=
  ∀ x ∈ c ∪ d, (∃ f : Point → Point, a.image f = b ∧ F x = a.image fun p => (p,f p)) ∧
    ∀ z ∈ X \ (a ∪ b), (∃ e ∈ F x, e ∈ T z) ↔ z ≠ x

theorem Grid.inc {e : Cell} {p : Point} (_h : Grid X a b T)
    (he : e ∈ a ×ˢ b) (hp : p ∈ X \ (a ∪ b)) :
    p ∈ cells X a b T e ↔ e ∈ T p := by
  obtain ⟨ea,eb⟩ := mem_product.mp he
  have left : p ≠ e.1 := fun eq => (mem_sdiff.mp hp).2 (mem_union_left _ (eq.symm ▸ ea))
  have right : p ≠ e.2 := fun eq => (mem_sdiff.mp hp).2 (mem_union_right _ (eq.symm ▸ eb))
  simp only [cells,mem_insert,mem_filter,left,right,hp,true_and,false_or]

theorem cells_inj (X : Finset Point) (ab : Disjoint a b) (T : Point → Finset Cell) :
    Set.InjOn (cells X a b T) ↑(a ×ˢ b) := by
  have left {e : Cell} (he : e ∈ a ×ˢ b) {p} (hp : p ∈ a) (h : p ∈ cells X a b T e) : p = e.1 := by
    simp only [cells,mem_insert,mem_filter,mem_sdiff] at h
    rcases h with eq | eq | ⟨⟨_,hn⟩,_⟩
    · exact eq
    · exact (disjoint_left.mp ab hp (eq.symm ▸ (mem_product.mp he).2)).elim
    exact (hn (mem_union_left _ hp)).elim
  have right {e : Cell} (he : e ∈ a ×ˢ b) {p} (hp : p ∈ b) (h : p ∈ cells X a b T e) : p = e.2 := by
    simp only [cells,mem_insert,mem_filter,mem_sdiff] at h
    rcases h with eq | eq | ⟨⟨_,hn⟩,_⟩
    · exact (disjoint_right.mp ab hp (eq.symm ▸ (mem_product.mp he).1)).elim
    · exact eq
    exact (hn (mem_union_right _ hp)).elim
  intro e he f hf eq
  apply Prod.ext
  · apply left hf (mem_product.mp he).1
    rw [← eq]
    exact mem_insert_self ..
  apply right hf (mem_product.mp he).2
  rw [← eq]
  exact mem_insert_of_mem (mem_insert_self ..)

theorem Frame.realise (g : Frame X a b c d Z) (h : Grid X a b T)
    (mat : Matches X a b c d F T) :
    Fits X a b c d (fun x => (F x).image (cells X a b T)) := by
  intro x xc
  obtain ⟨⟨f,im,fe⟩,hit⟩ := mat x (mem_union_left _ xc)
  have ub : ∀ p ∈ a, f p ∈ b := by
    intro p hp
    rw [← im]
    exact mem_image_of_mem _ hp
  have sub : F x ⊆ a ×ˢ b := by
    rw [fe]
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨hp,ub p hp⟩
  have ja {e} (ht : e ∈ F x) : e.1 ∈ a := (mem_product.mp (sub ht)).1
  have jb {e} (ht : e ∈ F x) : e.2 ∈ b := (mem_product.mp (sub ht)).2
  have cov {p : Point} (hp : p ∈ X) (ne : p ≠ x) :
      ∃ e ∈ F x, p ∈ cells X a b T e := by
    by_cases u : p ∈ a ∪ b
    · rw [fe]
      rcases mem_union.mp u with pa | pb
      · exact ⟨(p,f p),mem_image.mpr ⟨p,pa,rfl⟩,mem_insert_self ..⟩
      rw [← im] at pb
      obtain ⟨q,hq,rfl⟩ := mem_image.mp pb
      exact ⟨(q,f q),mem_image.mpr ⟨q,hq,rfl⟩,mem_insert_of_mem (mem_insert_self ..)⟩
    have hu := mem_sdiff.mpr ⟨hp,u⟩
    obtain ⟨e,he,t⟩ := (hit p hu).mpr ne
    exact ⟨e,he,(h.inc (sub he) hu).mpr t⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rw [card_image_iff.mpr ((cells_inj X g.ab T).mono sub),fe,
      card_image_iff.mpr (show Set.InjOn (fun p => (p,f p)) ↑a from
        fun i _ j _ eq => congrArg Prod.fst eq),g.na]
  · intro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact h.2 _ (sub he)
  · ext p
    constructor
    · intro hp
      obtain ⟨l,hl,pl⟩ := mem_biUnion.mp hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hl
      have pe : p ∈ cells X a b T e := pl
      refine mem_erase.mpr ⟨?_,(h.2 _ (sub he)).sub pe⟩
      intro eq
      have pu := mem_sdiff.mpr ⟨g.lc.sub xc,disjoint_right.mp g.gap (mem_union_left d xc)⟩
      exact (hit x pu).mp ⟨e,he,(h.inc (sub he) pu).mp (eq ▸ pe)⟩ rfl
    intro hp
    obtain ⟨ne,hx⟩ := mem_erase.mp hp
    obtain ⟨e,he,on⟩ := cov hx ne
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ he,on⟩
  · intro bad
    obtain ⟨e,he,eq⟩ := mem_image.mp bad
    exact disjoint_right.mp g.ab (jb he) (eq ▸ (show e.2 ∈ cells X a b T e from
      mem_insert_of_mem (mem_insert_self ..)))
  · intro bad
    obtain ⟨e,he,eq⟩ := mem_image.mp bad
    exact disjoint_left.mp g.ab (ja he) (eq ▸ (show e.1 ∈ cells X a b T e from mem_insert_self ..))
  intro bad
  obtain ⟨e,he,eq⟩ := mem_image.mp bad
  have ed : e.1 ∈ d := eq ▸ (show e.1 ∈ cells X a b T e from mem_insert_self ..)
  exact disjoint_left.mp g.gap (mem_union_left _ (ja he)) (mem_union_right _ ed)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z : Finset Point} {F T : Point → Finset Cell}

theorem Frame.trace_size (g : Frame X a b c d Z) {L : Finset Point}
    (trace : IsLine X L) {z : Point} (hz : z ∈ Z) (zl : z ∈ L)
    (ha : (a ∩ L).Nonempty) (hb : (b ∩ L).Nonempty)
    (hc : (c ∩ L).Nonempty) (hd : (d ∩ L).Nonempty) :
    L.card = 4 + (Z ∩ L).card := by
  have outside : z ∉ (a ∪ b) ∪ (c ∪ d) := by rw [g.residual] at hz; exact (mem_sdiff.mp hz).2
  have meet (R) (hr : IsLine X R) (sub : R ⊆ (a ∪ b) ∪ (c ∪ d))
      (ne : (R ∩ L).Nonempty) : (R ∩ L).card = 1 :=
    le_antisymm (hr.overlap trace (fun e => outside (sub (e.symm ▸ zl)))) ne.card_pos
  have aa := meet a g.la (subset_union_left.trans subset_union_left) ha
  have bb := meet b g.lb (subset_union_right.trans subset_union_left) hb
  have cc := meet c g.lc (subset_union_left.trans subset_union_right) hc
  have dd := meet d g.ld (subset_union_right.trans subset_union_right) hd
  have size (P Q : Finset Point) (dis : Disjoint P Q) :
      ((P ∪ Q) ∩ L).card = (P ∩ L).card + (Q ∩ L).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
  have decomp : Z ∩ L = L \ ((a ∪ b) ∪ (c ∪ d)) := by
    rw [g.residual]
    ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨trace.sub h.1,h.2⟩,h.1⟩⟩
  have all := card_sdiff_add_card_inter L ((a ∪ b) ∪ (c ∪ d))
  rw [← decomp,inter_comm L,size _ _ g.gap,size _ _ g.ab,size _ _ g.cd,aa,bb,cc,dd] at all
  omega

/-- Record the exact rank and size conditions, without any slope convention. -/
def Strong (X a b c d Z : Finset Point) (F T : Point → Finset Cell) : Prop :=
  let S := fun x => (F x).image (cells X a b T)
  Frame X a b c d Z ∧ Grid X a b T ∧ Fits X a b c d S ∧ Fits X a b d c S ∧
  (∀ l ∈ ({c,d} : Finset _), ∀ L : Finset Point,
    let Y := Users l S L
    Y.card ≤ (Z ∩ L).card + 1 ∧
    (Y.card = (Z ∩ L).card + 1 → ∀ q : DSpace 3, q ∈ I (Z \ L) 3 →
      ∀ p ∈ l, p ∉ L → p ∉ Y → valAt p q.val = 0))

theorem Frame.strong (g : Frame X a b c d Z) (h : Grid X a b T)
    (mat : Matches X a b c d F T) : Strong X a b c d Z F T := by
  have left := g.realise h mat
  have right := g.swap.realise h (F := F) (by unfold Matches; rw [union_comm d]; exact mat)
  refine ⟨g,h,left,right,?_⟩
  intro l hl L
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact g.user_bound left L
  exact g.swap.user_bound right L

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

theorem Frame.third (g : Frame X a b c d Z) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (unique : Unique7 X) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (lf : IsLine X f) (nf : f.card = 4 + (Z ∩ f).card) (cf : (c ∩ f).card = 1)
    (df : (d ∩ f).card = 1) (witness : (Users d S f).Nonempty) :
    (Users c S f).card ≤ 3 := by
  by_contra! four
  have limit := cap _ lf
  have count := (g.user_bound v f).1
  obtain ⟨H,E⟩ := assemble g cap unique v w lf (by omega) cf df (by omega) (by omega) witness
  exact E.closed

variable {F T : Point → Finset Cell}

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse

structure Balanced (X c d Z e H J : Finset Point) (S : Point → Finset (Finset Point)) (R₀ : Finset Point) : Prop where
  sub : R₀ ⊆ Z \ e
  lh : IsLine X H
  lj : IsLine X J
  zh : (R₀ ∩ H).card = 3
  zj : (R₀ ∩ J).card = 3
  gap : Disjoint (R₀ ∩ H) J
  rem : (Z \ (e ∪ (H ∪ J))).card = 1
  ch : (c ∩ H).card = 1
  cj : (c ∩ J).card = 1
  dh : (d ∩ H).card = 1
  dj : (d ∩ J).card = 1
  cgap : Disjoint (c ∩ H) J
  dgap : Disjoint (d ∩ H) J
  coff : Disjoint (c ∩ (H ∪ J)) e
  doff : Disjoint (d ∩ (H ∪ J)) e
  uc : Users c S e = active c e (H ∪ J)
  ud : Users d S e = active d e (H ∪ J)

end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {R₀ : Finset Point}

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {e J : Finset Point} {t : Point}

theorem Balanced.jet_five (P : Balanced X c d Z e H J S R₀) (g : Frame X a b c d Z)
    {M N : Finset Point} (_lm : IsLine X M)
    (sub : M ⊆ H ∪ J) (zm : (R₀ ∩ M).card = 3)
    (cm : (c ∩ M).card = 1) (dm : (d ∩ M).card = 1)
    (zn : Disjoint (R₀ ∩ M) N) (cn : Disjoint (c ∩ M) N) (dn : Disjoint (d ∩ M) N) :
    ∃ T ⊆ M, 4 < T.card ∧ ∀ t ∈ T, t ∉ a ∧ t ∉ b ∧ t ∉ e ∧ t ∉ N := by
  let R := (R₀ ∩ M) ∪ ((c ∩ M) ∪ (d ∩ M))
  have rs : R ⊆ M := union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
  have dis : Disjoint (R₀ ∩ M) ((c ∩ M) ∪ (d ∩ M)) := by
    apply disjoint_left.mpr
    intro z hz h
    have zz := (mem_sdiff.mp (P.sub (mem_inter.mp hz).1)).1
    rcases mem_union.mp h with h|h
    · exact (g.outside (mem_inter.mp h).1).2.2.2.2 zz
    exact (g.swap.outside (mem_inter.mp h).1).2.2.2.2 zz
  have size : R.card = 5 := by
    unfold R
    rw [card_union_of_disjoint dis,
      card_union_of_disjoint (g.cd.mono inter_subset_left inter_subset_left),zm,cm,dm]
  refine ⟨R,rs,by omega,?_⟩
  intro t tr
  rcases mem_union.mp tr with h|h
  · obtain ⟨tz,te⟩ := mem_sdiff.mp (P.sub (mem_inter.mp h).1)
    rw [g.residual] at tz
    have out := (mem_sdiff.mp tz).2
    exact ⟨fun v => out (mem_union_left _ (mem_union_left _ v)),
      fun v => out (mem_union_left _ (mem_union_right _ v)),te,disjoint_left.mp zn h⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨tc,tm⟩ := mem_inter.mp h
    obtain ⟨_,ta,tb,_⟩ := g.outside tc
    exact ⟨ta,tb,disjoint_left.mp P.coff (mem_inter.mpr ⟨tc,sub tm⟩),disjoint_left.mp cn h⟩
  obtain ⟨td,tm⟩ := mem_inter.mp h
  obtain ⟨_,ta,tb,_⟩ := g.swap.outside td
  exact ⟨ta,tb,disjoint_left.mp P.doff (mem_inter.mpr ⟨td,sub tm⟩),disjoint_left.mp dn h⟩

set_option maxHeartbeats 1800000 in
theorem Balanced.conic (E : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hx : x ∈ active c e (H ∪ J)) (hy : y ∈ active d e (H ∪ J))
    (tr : t ∈ Z \ (e ∪ (H ∪ J))) (mx : Multiple (S x) e t) (my : Multiple (S y) e t) :
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ Doubled t Q ∧ valAt x Q ≠ 0 ∧
      ∀ u ∈ family c d e (H ∪ J), u ≠ x → u ≠ y → valAt u Q = 0 := by
  have ex := (mem_filter.mp (E.uc.symm ▸ hx : x ∈ Users c S e)).2
  have ey := (mem_filter.mp (E.ud.symm ▸ hy : y ∈ Users d S e)).2
  obtain ⟨xc,xo⟩ := mem_sdiff.mp hx
  obtain ⟨yd,yo⟩ := mem_sdiff.mp hy
  have xy : x ≠ y := fun e => disjoint_left.mp g.cd xc (e.symm ▸ yd)
  obtain ⟨xX,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨_,ya,_,_,_⟩ := g.swap.outside yd
  obtain ⟨fx,an,bn,_⟩ := v x xc
  obtain ⟨fy,ay,_,_⟩ := w y yd
  obtain ⟨p,pa,pe,_⟩ := unique_hit fx g.la g.na xa an ex
  obtain ⟨tz,toff⟩ := mem_sdiff.mp tr
  rw [g.residual] at tz
  obtain ⟨tX,tout⟩ := mem_sdiff.mp tz
  have ta : t ∉ a := fun h => tout (mem_union_left _ (mem_union_left _ h))
  have tb : t ∉ b := fun h => tout (mem_union_left _ (mem_union_right _ h))
  have tj : t ∉ J := fun h => toff (mem_union_right _ (mem_union_right _ h))
  have th : t ∉ H := fun h => toff (mem_union_right _ (mem_union_left _ h))
  obtain ⟨P,dp,p1,ap,pp,dt⟩ := jet_sample fx g.la g.na xa an ex pa pe tX mx
  obtain ⟨R,dr,r1,ar,rr,ds⟩ := jet_sample fy g.la g.na ya ay ey pa pe tX my
  have za (u) (hu : u ∈ a) : valAt u (P-R) = 0 := by
    rw [map_sub,sub_eq_zero]
    by_cases e : u = p
    · rw [e,p1,r1]
    rw [ap u hu e,ar u hu e]
  obtain ⟨_,A,da,dA,oa⟩ := jet_peel (n := 5) tX ta (dt.sub ds) g.la (Subset.refl _)
    ((totalDegree_sub _ _).trans (max_le dp dr)) (by rw [g.na];decide) za
  have vz (u) (uX : u ∈ X) (ue : u ∉ e) (ux : u ≠ x) (uy : u ≠ y) :
      valAt u (P - R) = 0 := by
    rw [map_sub,(pp u uX).mpr ((erased fx uX ue).mpr ux),
      (rr u uX).mpr ((erased fy uX ue).mpr uy),sub_self]
  have sb : 5 < (b \ e).card := by
    have n := g.lb.overlap (fx.2.1 _ ex) (fun e => bn (e.symm ▸ ex))
    have := card_sdiff_add_card_inter b e
    have := g.nb
    omega
  have zb (u) (hu : u ∈ b \ e) : valAt u A = 0 := by
    obtain ⟨ub,ue⟩ := mem_sdiff.mp hu
    have uX := g.lb.sub ub
    exact (oa u uX (disjoint_right.mp g.ab ub)).mpr (vz u uX ue
      (fun e => xb (e ▸ ub)) (fun e => (g.swap.outside yd).2.2.1 (e ▸ ub)))
  obtain ⟨_,B,db,dB,ob⟩ := jet_peel (n := 4) tX tb dA g.lb sdiff_subset da sb zb
  have xh : x ∉ H ∪ J := fun h => xo (mem_union_right _ h)
  have yh : y ∉ H ∪ J := fun h => yo (mem_union_right _ h)
  have van (u) (ux : u ∈ X) (ua : u ∉ a) (ub : u ∉ b) (ue : u ∉ e)
      (uh : u ∈ H ∪ J) : valAt u B = 0 := by
    rw [ob _ ux ub,oa _ ux ua]
    exact vz u ux ue (fun n => xh (n ▸ uh)) (fun n => yh (n ▸ uh))
  obtain ⟨T,sub,cnt,ok⟩ := E.jet_five (N := ∅) g E.lj subset_union_right
    E.zj E.cj E.dj (by simp) (by simp) (by simp)
  have zj (u) (ht : u ∈ T) : valAt u B = 0 := by
    obtain ⟨ua,ub,ue,_⟩ := ok u ht
    exact van u (E.lj.sub (sub ht)) ua ub ue (mem_union_right _ (sub ht))
  obtain ⟨_,C,dc,dC,oc⟩ := jet_peel (n := 3) tX tj dB E.lj sub db cnt zj
  obtain ⟨U,su,cu,ou⟩ := E.jet_five g E.lh subset_union_left
    E.zh E.ch E.dh E.gap E.cgap E.dgap
  have zh (u) (ht : u ∈ U) : valAt u C = 0 := by
    obtain ⟨ua,ub,ue,uj⟩ := ou u ht
    have ux := E.lh.sub (su ht)
    exact (oc u ux uj).mpr (van u ux ua ub ue (mem_union_left _ (su ht)))
  obtain ⟨_,Q,dq,dQ,oq⟩ := jet_peel (n := 2) tX th dC E.lh su dc (by omega) zh
  refine ⟨Q,dq,dQ,?_,?_⟩
  · have xf : x ∉ e := fun h => xo (mem_union_left _ h)
    rw [Ne,oq _ xX (fun h => xh (mem_union_left _ h)),oc _ xX (fun h => xh (mem_union_right _ h)),
      ob _ xX xb,oa _ xX xa,map_sub,(rr x xX).mpr ((erased fy xX xf).mpr xy),sub_zero]
    exact fun h => (erased fx xX xf).mp ((pp x xX).mp h) rfl
  intro u hu uX uY
  have info : u ∈ X ∧ u ∉ a ∧ u ∉ b ∧ u ∉ e ∪ (H ∪ J) := by
    rcases mem_union.mp hu with ht|ht
    · obtain ⟨uc,un⟩ := mem_sdiff.mp ht
      obtain ⟨ux,ua,ub,_⟩ := g.outside uc
      exact ⟨ux,ua,ub,un⟩
    obtain ⟨ud,un⟩ := mem_sdiff.mp ht
    obtain ⟨ux,ua,ub,_⟩ := g.swap.outside ud
    exact ⟨ux,ua,ub,un⟩
  obtain ⟨ux,ua,ub,un⟩ := info
  rw [oq _ ux (fun h => un (mem_union_right _ (mem_union_left _ h))),
    oc _ ux (fun h => un (mem_union_right _ (mem_union_right _ h))),ob _ ux ub,oa _ ux ua]
  exact vz u ux (fun h => un (mem_union_left _ h)) uX uY

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {R₀ : Finset Point}
variable {X a b c d Z e H J L : Finset Point} {S : Point → Finset (Finset Point)}
  {x y t p : Point}

theorem Balanced.flip_rows (P : Balanced X c d Z e H J S R₀) :
    Balanced X d c Z e H J S R₀ :=
  ⟨P.sub,P.lh,P.lj,P.zh,P.zj,P.gap,P.rem,P.dh,P.dj,P.ch,P.cj,P.dgap,P.cgap,P.doff,P.coff,P.ud,P.uc⟩

theorem Balanced.samples4 (P : Balanced X c d Z e H J S R₀) (g : Frame X a b c d Z)
    {M N : Finset Point} (lm : IsLine X M) (ll : IsLine X L) (ne : L ≠ M)
    (sub : M ⊆ H ∪ J) (zm : (R₀ ∩ M).card = 3)
    (cm : (c ∩ M).card = 1) (dm : (d ∩ M).card = 1)
    (zn : Disjoint (R₀ ∩ M) N) (cn : Disjoint (c ∩ M) N) (dn : Disjoint (d ∩ M) N) :
    ∃ T ⊆ M, 3 < T.card ∧ ∀ t ∈ T, t ∉ a ∧ t ∉ b ∧ t ∉ e ∧ t ∉ L ∧ t ∉ N := by
  let R := (R₀ ∩ M) ∪ ((c ∩ M) ∪ (d ∩ M))
  have rs : R ⊆ M := union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
  have dis : Disjoint (R₀ ∩ M) ((c ∩ M) ∪ (d ∩ M)) := by
    apply disjoint_left.mpr
    intro z hz h
    have zz := (mem_sdiff.mp (P.sub (mem_inter.mp hz).1)).1
    rcases mem_union.mp h with h|h
    · exact (g.outside (mem_inter.mp h).1).2.2.2.2 zz
    exact (g.swap.outside (mem_inter.mp h).1).2.2.2.2 zz
  have size : R.card = 5 := by
    unfold R
    rw [card_union_of_disjoint dis,
      card_union_of_disjoint (g.cd.mono inter_subset_left inter_subset_left),zm,cm,dm]
  refine ⟨R \ L,sdiff_subset.trans rs,?_,?_⟩
  · have n := (card_le_card (inter_subset_inter rs (Subset.refl L))).trans (lm.overlap ll ne.symm)
    have := card_sdiff_add_card_inter R L
    omega
  intro t ht
  obtain ⟨tr,tl⟩ := mem_sdiff.mp ht
  rcases mem_union.mp tr with h|h
  · obtain ⟨tz,te⟩ := mem_sdiff.mp (P.sub (mem_inter.mp h).1)
    rw [g.residual] at tz
    have out := (mem_sdiff.mp tz).2
    exact ⟨fun v => out (mem_union_left _ (mem_union_left _ v)),
      fun v => out (mem_union_left _ (mem_union_right _ v)),te,tl,disjoint_left.mp zn h⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨tc,tm⟩ := mem_inter.mp h
    obtain ⟨_,ta,tb,_⟩ := g.outside tc
    exact ⟨ta,tb,disjoint_left.mp P.coff (mem_inter.mpr ⟨tc,sub tm⟩),tl,disjoint_left.mp cn h⟩
  obtain ⟨td,tm⟩ := mem_inter.mp h
  obtain ⟨_,ta,tb,_⟩ := g.swap.outside td
  exact ⟨ta,tb,disjoint_left.mp P.doff (mem_inter.mpr ⟨td,sub tm⟩),tl,disjoint_left.mp dn h⟩

theorem Balanced.user_data (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hy : y ∈ family c d e (H ∪ J)) :
    IsCover X y (S y) ∧ a ∉ S y ∧ y ∉ a ∧ y ∉ b ∧ y ∉ H ∪ J ∧ e ∈ S y := by
  rcases mem_union.mp hy with h|h
  · obtain ⟨yc,yo⟩ := mem_sdiff.mp h
    obtain ⟨_,ya,yb,_⟩ := g.outside yc
    exact ⟨(v _ yc).1,(v _ yc).2.1,ya,yb,fun u => yo (mem_union_right _ u),
      (mem_filter.mp (P.uc.symm ▸ h : y ∈ Users c S e)).2⟩
  obtain ⟨yd,yo⟩ := mem_sdiff.mp h
  obtain ⟨_,ya,yb,_⟩ := g.swap.outside yd
  exact ⟨(w _ yd).1,(w _ yd).2.1,ya,yb,fun u => yo (mem_union_right _ u),
    (mem_filter.mp (P.ud.symm ▸ h : y ∈ Users d S e)).2⟩

set_option maxHeartbeats 1400000 in
theorem Balanced.pencil (E : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hx : x ∈ active c e (H ∪ J)) (hy : y ∈ family c d e (H ∪ J)) (xy : x ≠ y)
    (lx : L ∈ rows S e x) (ly : L ∈ rows S e y) (nh : L ≠ H) (nj : L ≠ J) :
    ∃ Q : Curve, Q.totalDegree ≤ 1 ∧ valAt x Q ≠ 0 ∧
    ∀ t ∈ X, t ∉ a → t ∉ b → t ∉ e → t ∉ H ∪ J → t ∉ L → t ≠ x → t ≠ y → valAt t Q = 0 := by
  have ex := (mem_filter.mp (E.uc.symm ▸ hx : x ∈ Users c S e)).2
  obtain ⟨xc,xo⟩ := mem_sdiff.mp hx
  obtain ⟨xX,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨fx,an,bn,_⟩ := v x xc
  obtain ⟨fy,ay,ya,yb,yh,yf⟩ := E.user_data g v w hy
  obtain ⟨ne,lx'⟩ := mem_erase.mp lx
  obtain ⟨p,pa,pl,_⟩ := unique_hit fx g.la g.na xa an lx'
  obtain ⟨P,dp,p1,pp⟩ := reduced_sample fx g.la g.na xa an ex lx' ne pa pl
  obtain ⟨R,dr,r1,rr⟩ := reduced_sample fy g.la g.na ya ay yf (mem_erase.mp ly).2 ne pa pl
  have ll := fx.2.1 _ lx'
  have skips (u : Finset Point) (lu : IsLine X u) (nu : u.card=7) (avoid : u ∉ S x) :
      4 < (u \ (e ∪ L)).card := by
    have lf := lu.overlap (fx.2.1 _ ex) (fun e => avoid (e.symm ▸ ex))
    have hl := lu.overlap ll (fun e => avoid (e.symm ▸ lx'))
    have n := card_sdiff_add_card_inter u (e ∪ L)
    rw [inter_union_distrib_left] at n
    have q := card_union_le (u ∩ e) (u ∩ L)
    omega
  have vz (t) (tX : t ∈ X) (tn : t ∉ e ∪ L) (tx : t ≠ x) (ty : t ≠ y) :
      valAt t (P - R) = 0 := by
    have tf : t ∉ e := fun h => tn (mem_union_left _ h)
    have tl : t ∉ L := fun h => tn (mem_union_right _ h)
    rw [map_sub,(pp t tX tf tl).mpr tx,(rr t tX tf tl).mpr ty,sub_self]
  have np : p ∉ a \ (e ∪ L) := fun h => (mem_sdiff.mp h).2 (mem_union_right _ pl)
  have sa : 5 < (insert p (a \ (e ∪ L))).card := by
    rw [card_insert_of_notMem np]
    have := skips a g.la g.na an
    omega
  have za (t) (ht : t ∈ insert p (a \ (e ∪ L))) : valAt t (P - R) = 0 := by
    rcases mem_insert.mp ht with rfl | h
    · rw [map_sub,p1,r1,sub_self]
    obtain ⟨ta,tn⟩ := mem_sdiff.mp h
    exact vz t (g.la.sub ta) tn (fun e => xa (e ▸ ta)) (fun e => ya (e ▸ ta))
  obtain ⟨_,A,da,oa⟩ := peel (n := 4) g.la (insert_subset pa sdiff_subset)
    ((totalDegree_sub _ _).trans (max_le dp dr)) sa za
  have zb (t) (ht : t ∈ b \ (e ∪ L)) : valAt t A = 0 := by
    obtain ⟨tb,tn⟩ := mem_sdiff.mp ht
    exact (oa _ (g.lb.sub tb) (disjoint_right.mp g.ab tb)).mpr
      (vz t (g.lb.sub tb) tn (fun e => xb (e ▸ tb)) (fun e => yb (e ▸ tb)))
  obtain ⟨_,B,db,ob⟩ := peel (n := 3) g.lb sdiff_subset da (skips b g.lb g.nb bn) zb
  have xh : x ∉ H ∪ J := fun h => xo (mem_union_right _ h)
  have van (t) (tx : t ∈ X) (ta : t ∉ a) (tb : t ∉ b) (te : t ∉ e)
      (tl : t ∉ L) (th : t ∈ H ∪ J) : valAt t B = 0 := by
    rw [ob _ tx tb,oa _ tx ta]
    exact vz t tx (fun h => (mem_union.mp h).elim te tl)
      (fun n => xh (n ▸ th)) (fun n => yh (n ▸ th))
  obtain ⟨T,sub,cnt,ok⟩ := E.samples4 (N := ∅) g E.lj ll nj subset_union_right
    E.zj E.cj E.dj (by simp) (by simp) (by simp)
  have zj (t) (ht : t ∈ T) : valAt t B = 0 := by
    obtain ⟨ta,tb,te,tl,_⟩ := ok t ht
    exact van t (E.lj.sub (sub ht)) ta tb te tl (mem_union_right _ (sub ht))
  obtain ⟨_,C,dc,oc⟩ := peel (n := 2) E.lj sub db cnt zj
  obtain ⟨U,su,cu,ou⟩ := E.samples4 g E.lh ll nh subset_union_left
    E.zh E.ch E.dh E.gap E.cgap E.dgap
  have zh (t) (ht : t ∈ U) : valAt t C = 0 := by
    obtain ⟨ta,tb,te,tl,tj⟩ := ou t ht
    have tx := E.lh.sub (su ht)
    exact (oc t tx tj).mpr (van t tx ta tb te tl (mem_union_left _ (su ht)))
  obtain ⟨_,Q,dq,oq⟩ := peel (n := 1) E.lh su dc (by omega) zh
  refine ⟨Q,dq,?_,?_⟩
  · have xf : x ∉ e := fun h => xo (mem_union_left _ h)
    have xl := avoid_user v xc lx'
    rw [Ne,oq _ xX (fun h => xh (mem_union_left _ h)),oc _ xX (fun h => xh (mem_union_right _ h)),
      ob _ xX xb,oa _ xX xa,map_sub,(rr x xX xf xl).mpr xy,sub_zero]
    exact fun h => (pp x xX xf xl).mp h rfl
  intro t tx ta tb tf th tl tX tY
  rw [oq _ tx (fun h => th (mem_union_left _ h)),oc _ tx (fun h => th (mem_union_right _ h)),
    ob _ tx tb,oa _ tx ta]
  exact vz t tx (fun h => (mem_union.mp h).elim tf tl) tX tY

theorem Balanced.share_same (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (hx : x ∈ active c e (H ∪ J)) (hy : y ∈ active c e (H ∪ J)) (ne : x ≠ y)
    (lx : L ∈ rows S e x) (ly : L ∈ rows S e y) (nh : L ≠ H) (nj : L ≠ J)
    (tr : t ∈ Z \ (e ∪ (H ∪ J))) :
    t ∈ L ∧ (active c e (H ∪ J) ∩ L).Nonempty := by
  obtain ⟨Q,dq,nq,off⟩ := P.pencil g v w hx (mem_union_left _ hy) ne lx ly nh nj
  rw [P.uc] at cc
  rw [P.ud] at dd
  have xc := (mem_sdiff.mp hx).1
  have yc := (mem_sdiff.mp hy).1
  have enough : 1 < (active d e (H ∪ J) \ L).card := by
    have ll := (v _ xc).1.2.1 _ (mem_erase.mp lx).2
    have avoid : d ≠ L := fun eq => (v _ xc).2.2.2 (eq.symm ▸ (mem_erase.mp lx).2)
    have ct := g.ld.overlap ll avoid
    have le := card_le_card (show active d e (H ∪ J) ∩ L ⊆ d ∩ L from
      inter_subset_inter sdiff_subset (Subset.refl _))
    have n := card_sdiff_add_card_inter (active d e (H ∪ J)) L
    omega
  have zero (r) (hr : r ∈ active d e (H ∪ J) \ L) : valAt r Q = 0 := by
    obtain ⟨rd,rl⟩ := mem_sdiff.mp hr
    obtain ⟨rd,ro⟩ := mem_sdiff.mp rd
    obtain ⟨rx,ra,rb,rc,_⟩ := g.swap.outside rd
    exact off r rx ra rb (fun h => ro (mem_union_left _ h)) (fun h => ro (mem_union_right _ h)) rl
      (fun eq => rc (eq.symm ▸ xc)) (fun eq => rc (eq.symm ▸ yc))
  obtain ⟨_,R,dr,rr⟩ := peel (n := 0) g.ld (sdiff_subset.trans sdiff_subset) dq enough zero
  have hit (r) (rx : r ∈ X) (ra : r ∉ a) (rb : r ∉ b) (rd : r ∉ d)
      (ro : r ∉ e ∪ (H ∪ J)) (nx : r ≠ x) (ny : r ≠ y) : r ∈ L := by
    by_contra rl
    have z := (rr _ rx rd).mpr (off r rx ra rb (fun h => ro (mem_union_left _ h))
      (fun h => ro (mem_union_right _ h)) rl nx ny)
    apply nq
    apply (rr _ (g.lc.sub xc) (disjoint_left.mp g.cd xc)).mp
    have eq := (totalDegree_eq_zero_iff_eq_C (p := R)).mp (by omega)
    rw [eq] at z ⊢
    simpa only [valAt,aeval_C] using z
  constructor
  · obtain ⟨tz,toff⟩ := mem_sdiff.mp tr
    have nc : t ∉ c := fun tc => (g.outside tc).2.2.2.2 tz
    have nd : t ∉ d := fun td => (g.swap.outside td).2.2.2.2 tz
    rw [g.residual] at tz
    obtain ⟨tx,tn⟩ := mem_sdiff.mp tz
    exact hit t tx (fun h => tn (mem_union_left _ (mem_union_left _ h)))
      (fun h => tn (mem_union_left _ (mem_union_right _ h))) nd toff
      (fun n => nc (n.symm ▸ xc)) (fun n => nc (n.symm ▸ yc))
  have pair : ({x,y} : Finset Point) ⊆ active c e (H ∪ J) := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (active c e (H ∪ J) \ {x,y}).card by
    rw [card_sdiff_of_subset pair,cc,card_pair ne];decide)
  obtain ⟨zc,n⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨zx,za,zb,zd,_⟩ := g.outside (mem_sdiff.mp zc).1
  exact ⟨z,mem_inter.mpr ⟨zc,hit z zx za zb zd (mem_sdiff.mp zc).2 n.1 n.2⟩⟩

theorem Balanced.mixed_left (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) 
    (hx : x ∈ active c e (H ∪ J)) (hy : y ∈ active d e (H ∪ J))
    (lx : L ∈ rows S e x) (ly : L ∈ rows S e y) (nh : L ≠ H) (nj : L ≠ J) :
    (active c e (H ∪ J) ∩ L).Nonempty := by
  have yd := (mem_sdiff.mp hy).1
  have ne : x ≠ y := fun n => disjoint_left.mp g.cd (mem_sdiff.mp hx).1 (n.symm ▸ yd)
  obtain ⟨Q,dq,nq,off⟩ := P.pencil g v w hx (mem_union_right _ hy) ne lx ly nh nj
  by_contra empty
  rw [P.uc] at cc
  have sz : 1 < ((active c e (H ∪ J)).erase x).card := by rw [card_erase_of_mem hx,cc];decide
  have zero (r) (hr : r ∈ (active c e (H ∪ J)).erase x) : valAt r Q = 0 := by
    obtain ⟨rx',rc⟩ := mem_erase.mp hr
    obtain ⟨rx,ra,rb,rd,_⟩ := g.outside (mem_sdiff.mp rc).1
    have ro := (mem_sdiff.mp rc).2
    exact off r rx ra rb (fun h => ro (mem_union_left _ h)) (fun h => ro (mem_union_right _ h))
      (fun h => empty ⟨r,mem_inter.mpr ⟨rc,h⟩⟩) rx' (fun eq => rd (eq.symm ▸ yd))
  exact nq ((peel (n := 0) g.lc ((erase_subset ..).trans sdiff_subset) dq sz zero).1 _ (mem_sdiff.mp hx).1)

theorem Balanced.share_mixed (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (hx : x ∈ active c e (H ∪ J)) (hy : y ∈ active d e (H ∪ J))
    (lx : L ∈ rows S e x) (ly : L ∈ rows S e y) (nh : L ≠ H) (nj : L ≠ J) :
    (active c e (H ∪ J) ∩ L).Nonempty ∧ (active d e (H ∪ J) ∩ L).Nonempty :=
  ⟨P.mixed_left g v w cc hx hy lx ly nh nj,
    P.flip_rows.mixed_left g.swap w v dd hy hx ly lx nh nj⟩

theorem Balanced.no_c (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (pc : p ∈ c) (ph : p ∈ H) (avoid : H ∉ deck S c d e (H ∪ J))
    (hx : x ∈ active c e (H ∪ J)) (hy : y ∈ family c d e (H ∪ J))
    (lx : L ∈ rows S e x) (ly : L ∈ rows S e y) (pl : p ∈ L) : x = y := by
  by_contra ne
  have nh : L ≠ H := by
    intro u
    have h : L ∈ deck S c d e (H ∪ J) := mem_biUnion.mpr ⟨x,mem_union_left _ hx,lx⟩
    rw [u] at h
    exact avoid h
  have nj : L ≠ J := fun u => disjoint_left.mp P.cgap (mem_inter.mpr ⟨pc,ph⟩) (u ▸ pl)
  have hit : (active c e (H ∪ J) ∩ L).Nonempty := by
    rcases mem_union.mp hy with yy|yy
    · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z \ (e ∪ (H ∪ J))).card by rw [P.rem];decide)
      exact (P.share_same g v w cc dd hx yy ne lx ly nh nj ht).2
    exact P.mixed_left g v w cc hx yy lx ly nh nj
  obtain ⟨z,hz⟩ := hit
  obtain ⟨zc,zl⟩ := mem_inter.mp hz
  obtain ⟨xc,_⟩ := mem_sdiff.mp hx
  have l := (v x xc).1.2.1 L (mem_erase.mp lx).2
  have n : c ≠ L := fun u => avoid_user v xc (mem_erase.mp lx).2 (u ▸ xc)
  have eq := card_le_one.mp (g.lc.overlap l n) z (mem_inter.mpr ⟨(mem_sdiff.mp zc).1,zl⟩)
    p (mem_inter.mpr ⟨pc,pl⟩)
  exact (mem_sdiff.mp zc).2 (mem_union_right _ (mem_union_left _ (eq.symm ▸ ph)))

set_option maxHeartbeats 900000 in
theorem Balanced.spare_data (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (pc : p ∈ c) (ph : p ∈ H) (avoid : H ∉ deck S c d e (H ∪ J))
    (tr : t ∈ Z \ (e ∪ (H ∪ J))) :
    let n := ((deck S c d e (H ∪ J)).filter fun l => p ∈ l).card
    5 ≤ n ∧ (6 ≤ n ∨ ∃ x ∈ active d e (H ∪ J), ∃ y ∈ active d e (H ∪ J), x ≠ y ∧
      ∃ L ∈ rows S e x, L ∈ rows S e y ∧ p ∈ L ∧ t ∈ L) := by
  let C := active c e (H ∪ J)
  let D := active d e (H ∪ J)
  let B := (deck S c d e (H ∪ J)).filter fun l => p ∈ l
  change 5 ≤ B.card ∧ (6 ≤ B.card ∨ _)
  have cs : C.card = 3 := by unfold C; rw [← P.uc,cc]
  have ds : D.card = 3 := by unfold D; rw [← P.ud,dd]
  have pick (x) (hx : x ∈ family c d e (H ∪ J)) : ∃ K ∈ rows S e x, p ∈ K := by
    obtain ⟨cov,_,_,_,n,_⟩ := P.user_data g v w hx
    have pe := disjoint_left.mp P.coff (mem_inter.mpr ⟨pc,mem_union_left J ph⟩)
    exact mem_biUnion.mp ((erased cov (g.lc.sub pc) pe).mpr (fun u => n (mem_union_left _ (u ▸ ph))))
  choose! k hk kp using pick
  have mem (x) (hx : x ∈ family c d e (H ∪ J)) : k x ∈ B :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hk x hx⟩,kp x hx⟩
  have cf (x) (hx : x ∈ C) : x ∈ family c d e (H ∪ J) := mem_union_left _ hx
  have df (x) (hx : x ∈ D) : x ∈ family c d e (H ∪ J) := mem_union_right _ hx
  have one (x) (hx : x ∈ C) (y) (hy : y ∈ family c d e (H ∪ J)) (u : k x = k y) : x = y :=
    P.no_c g v w cc dd pc ph avoid hx hy (hk _ (cf _ hx)) (u.symm ▸ hk _ hy) (kp _ (cf _ hx))
  have inj : Set.InjOn k C := fun x hx y hy => one x hx y (cf _ hy)
  have dist : Disjoint (C.image k) (D.image k) := by
    apply disjoint_left.mpr
    intro l hl hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,eq⟩ := mem_image.mp hr
    have u := one _ hx _ (df _ hy) eq.symm
    exact disjoint_left.mp g.cd (mem_sdiff.mp hx).1 (u.symm ▸ (mem_sdiff.mp hy).1)
  have sub : C.image k ∪ D.image k ⊆ B := union_subset
    (image_subset_iff.mpr fun x hx => mem _ (cf _ hx))
    (image_subset_iff.mpr fun x hx => mem _ (df _ hx))
  have sz := card_le_card sub
  rw [card_union_of_disjoint dist,card_image_of_injOn inj,cs] at sz
  by_cases i : Set.InjOn k D
  · rw [card_image_of_injOn i,ds] at sz
    exact ⟨by omega,Or.inl sz⟩
  unfold Set.InjOn at i
  push Not at i
  obtain ⟨x,hx,y,hy,u,ne⟩ := i
  have kx := hk x (df _ hx)
  have ky : k x ∈ rows S e y := u.symm ▸ hk y (df _ hy)
  have pk := kp x (df _ hx)
  have nh : k x ≠ H := fun eq => avoid (eq ▸ (mem_filter.mp (mem _ (df _ hx))).1)
  have nj : k x ≠ J := fun eq => disjoint_left.mp P.cgap (mem_inter.mpr ⟨pc,ph⟩) (eq ▸ pk)
  obtain ⟨tl,z,hz⟩ := P.flip_rows.share_same g.swap w v dd cc hx hy ne kx ky nh nj tr
  obtain ⟨zd,zl⟩ := mem_inter.mp hz
  have diff : k z ≠ k x := fun eq =>
    avoid_user w (mem_sdiff.mp zd).1 (mem_erase.mp (hk z (df _ zd))).2 (eq.symm ▸ zl)
  have two := one_lt_card.mpr (show ∃ a ∈ D.image k, ∃ b ∈ D.image k, a ≠ b from
    ⟨_,mem_image_of_mem _ (show z ∈ D from zd),_,mem_image_of_mem _ (show x ∈ D from hx),diff⟩)
  exact ⟨by omega,Or.inr ⟨x,hx,y,hy,ne,_,kx,ky,pk,tl⟩⟩

theorem Balanced.full_spare (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (pc : p ∈ c) (ph : p ∈ H) (avoid : H ∉ deck S c d e (H ∪ J)) :
    5 ≤ ((deck S c d e (H ∪ J)).filter fun l => p ∈ l).card := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z \ (e ∪ (H ∪ J))).card by rw [P.rem];decide)
  exact (P.spare_data g v w cc dd pc ph avoid ht).1

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {R₀ : Finset Point}

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {e J : Finset Point} {t q : Point}

theorem Balanced.flipped (P : Balanced X c d Z e H J S R₀) :
    Balanced X c d Z e J H S R₀ := by
  have inv {T : Finset Point} (h : Disjoint (T ∩ H) J) : Disjoint (T ∩ J) H := by
    apply disjoint_left.mpr
    intro u hu uh
    exact disjoint_left.mp h (mem_inter.mpr ⟨(mem_inter.mp hu).1,uh⟩) (mem_inter.mp hu).2
  refine ⟨P.sub,P.lj,P.lh,P.zj,P.zh,inv P.gap,?_,P.cj,P.ch,P.dj,P.dh,inv P.cgap,inv P.dgap,?_,?_,?_,?_⟩
  · rw [union_comm J]; exact P.rem
  · rw [union_comm J]; exact P.coff
  · rw [union_comm J]; exact P.doff
  · rw [union_comm J]; exact P.uc
  rw [union_comm J]; exact P.ud

def SpareUpper (X a b c d Z e : Finset Point) (S : Point → Finset (Finset Point)) :=
  ∀ {H J R₀ : Finset Point} {p : Point}, Balanced X c d Z e H J S R₀ →
    Frame X a b c d Z → Fits X a b c d S → Fits X a b d c S →
    (Users c S e).card = 3 → (Users d S e).card = 3 →
    p ∈ c → p ∈ H → J ∉ deck S c d e (H ∪ J) →
    ((deck S c d e (H ∪ J)).filter fun l => p ∈ l).card ≤ 5

def PencilRay (X c d e U : Finset Point) (S : Point → Finset (Finset Point))
    (t p : Point) (L : Finset Point) :=
  IsLine X L ∧ t ∈ L ∧ p ∈ L ∧ p ∈ active c e U ∧ Disjoint (active d e U) L ∧
  ∀ x ∈ active c e U, x ≠ p → L ∈ rows S e x

theorem Balanced.ray (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (upper : SpareUpper X a b d c Z e S)
    (av : H ∉ deck S c d e (H ∪ J)) (av' : J ∉ deck S c d e (H ∪ J))
    (tr : t ∈ Z \ (e ∪ (H ∪ J))) :
    ∃ p L, PencilRay X c d e (H ∪ J) S t p L ∧
      ∃ s ∈ d ∩ H, s ∈ L := by
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (d ∩ H).card by rw [P.dh];decide)
  obtain ⟨sd,sh⟩ := mem_inter.mp hs
  have comm : deck S d c e (H ∪ J) = deck S c d e (H ∪ J) := by
    unfold deck family; rw [union_comm (active d _ _)]
  obtain ⟨_,kind⟩ := P.flip_rows.spare_data g.swap w v dd cc sd sh (by rw [comm];exact av) tr
  have lim := upper P.flip_rows g.swap w v dd cc sd sh (by rw [comm];exact av')
  obtain ⟨x,hx,y,hy,ne,L,lx,ly,sl,tl⟩ := kind.resolve_left (by omega)
  have nh : L ≠ H := fun h => av (mem_biUnion.mpr ⟨x,mem_union_left _ hx,h ▸ lx⟩)
  have nj : L ≠ J := fun h => av' (mem_biUnion.mpr ⟨x,mem_union_left _ hx,h ▸ lx⟩)
  obtain ⟨_,p,hp⟩ := P.share_same g v w cc dd hx hy ne lx ly nh nj tr
  obtain ⟨pc,pl⟩ := mem_inter.mp hp
  have ll := (v x (mem_sdiff.mp hx).1).1.2.1 L (mem_erase.mp lx).2
  have dl : d ≠ L := fun eq => disjoint_left.mp g.cd (mem_sdiff.mp pc).1 (eq.symm ▸ pl)
  refine ⟨p,L,⟨ll,tl,pl,pc,?_,?_⟩,s,hs,sl⟩
  · apply disjoint_left.mpr
    intro z hz zl
    have zs := card_le_one.mp (g.ld.overlap ll dl) z (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,zl⟩)
      s (mem_inter.mpr ⟨sd,sl⟩)
    exact (mem_sdiff.mp hz).2 (mem_union_right _ (mem_union_left _ (zs.symm ▸ sh)))
  have xp : x ≠ p := fun eq => avoid_user v (mem_sdiff.mp hx).1 (mem_erase.mp lx).2 (eq.symm ▸ pl)
  have yp : y ≠ p := fun eq => avoid_user v (mem_sdiff.mp hy).1 (mem_erase.mp ly).2 (eq.symm ▸ pl)
  have sub : ({x,y,p} : Finset Point) ⊆ active c e (H ∪ J) :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr pc))
  have eq := eq_of_subset_of_card_le sub (by
    rw [← P.uc,cc,card_insert_of_notMem (by simp [ne,xp]),card_pair yp])
  intro z hz zn
  rw [← eq,mem_insert,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|eq
  · exact lx
  · exact ly
  exact (zn eq).elim

def Fork (X c d e U : Finset Point) (S : Point → Finset (Finset Point))
    (t x : Point) :=
  x ∈ active c e U ∧ Multiple (S x) e t ∧
    ∃ p q L K, PencilRay X c d e U S t p L ∧ PencilRay X c d e U S t q K ∧
      p ≠ x ∧ q ≠ x ∧ p ∉ K ∧ q ∉ L

theorem Balanced.fork (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (upper : SpareUpper X a b d c Z e S)
    (av : H ∉ deck S c d e (H ∪ J)) (av' : J ∉ deck S c d e (H ∪ J))
    (tr : t ∈ Z \ (e ∪ (H ∪ J))) :
    ∃ x, Fork X c d e (H ∪ J) S t x := by
  obtain ⟨p,L,hp,u,uh,ul⟩ := P.ray g v w cc dd upper av av' tr
  have second := P.flipped.ray g v w cc dd upper (by rw [union_comm J];exact av')
    (by rw [union_comm J];exact av) (by rw [union_comm J];exact tr)
  rw [union_comm J] at second
  obtain ⟨q,K,hq,r,rj,rk⟩ := second
  obtain ⟨ll,tl,pl,pc,_,rl⟩ := id hp
  obtain ⟨lk,tk,qk,qc,_,rr⟩ := id hq
  have dl : d ≠ L := fun eq => disjoint_left.mp g.cd (mem_sdiff.mp pc).1 (eq.symm ▸ pl)
  have ne : L ≠ K := by
    intro e
    have eq := card_le_one.mp (g.ld.overlap ll dl) u (mem_inter.mpr ⟨(mem_inter.mp uh).1,ul⟩)
      r (mem_inter.mpr ⟨(mem_inter.mp rj).1,e.symm ▸ rk⟩)
    exact disjoint_left.mp P.dgap uh (eq.symm ▸ (mem_inter.mp rj).2)
  have cross (z) (hz : z ∈ active c e (H ∪ J)) (zl : z ∈ L) (zk : z ∈ K) : False := by
    have eq := card_le_one.mp (ll.overlap lk ne) z (mem_inter.mpr ⟨zl,zk⟩) t (mem_inter.mpr ⟨tl,tk⟩)
    exact (g.outside (mem_sdiff.mp hz).1).2.2.2.2 (eq.symm ▸ (mem_sdiff.mp tr).1)
  have many : 0 < (active c e (H ∪ J) \ {p,q}).card := by
    have n := card_sdiff_add_card_inter (active c e (H ∪ J)) {p,q}
    have k := card_le_card (show active c e (H ∪ J) ∩ {p,q} ⊆ {p,q} from inter_subset_right)
    rw [← P.uc,cc] at n
    rw [card_pair (show p ≠ q from fun h => cross _ pc pl (h.symm ▸ qk))] at k
    rw [← P.uc] at k ⊢
    omega
  obtain ⟨x,hx⟩ := card_pos.mp many
  obtain ⟨xc,xn⟩ := mem_sdiff.mp hx
  simp only [mem_insert,mem_singleton,not_or] at xn
  exact ⟨x,xc,⟨L,K,rl _ xc xn.1,rr _ xc xn.2,ne,tl,tk⟩,p,q,L,K,hp,hq,
    Ne.symm xn.1,Ne.symm xn.2,cross _ pc pl,fun h => cross _ qc h qk⟩

set_option maxHeartbeats 1000000 in
theorem Balanced.no_forks (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (tr : t ∈ Z \ (e ∪ (H ∪ J)))
    (fx : Fork X c d e (H ∪ J) S t x) (fy : Fork X d c e (H ∪ J) S t y) : False := by
  obtain ⟨xc,mx,p,q,L,K,hp,hq,nx,nq,pk,ql⟩ := fx
  obtain ⟨yd,my,r,_,M,_,hr,_,nr,_⟩ := fy
  obtain ⟨Q,dq,dQ,nz,zeros⟩ := P.conic g v w xc yd tr mx my
  obtain ⟨ll,tl,pl,pc,dl,_⟩ := hp
  obtain ⟨lk,tk,qk,qc,dk,_⟩ := hq
  obtain ⟨lm,tm,rm,rd,cm,_⟩ := hr
  have zx : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have inj := jet_inj (zx (mem_sdiff.mp tr).1)
    (g.lc.sub (mem_sdiff.mp pc).1) (g.lc.sub (mem_sdiff.mp qc).1) (g.ld.sub (mem_sdiff.mp rd).1)
    ll lk lm tl tk tm pl pk (disjoint_left.mp cm pc) ql qk (disjoint_left.mp cm qc)
    (disjoint_left.mp dl rd) (disjoint_left.mp dk rd) rm

  have sep {u v : Point} (hu : u ∈ active c e (H ∪ J)) (hv : v ∈ active d e (H ∪ J)) :
      u ≠ v := fun eq => disjoint_left.mp g.cd (mem_sdiff.mp hu).1 (eq.symm ▸ (mem_sdiff.mp hv).1)
  have zp := zeros p (mem_union_left _ pc) nx (sep pc yd)
  have zq := zeros q (mem_union_left _ qc) nq (sep qc yd)
  have zr := zeros r (mem_union_right _ rd) (sep xc rd).symm nr
  let G : DSpace 2 := ⟨Q,(mem_restrictTotalDegree _ _ _).mpr dq⟩
  have bad : G = 0 := by
    apply inj
    rw [map_zero]
    ext i
    change (![valAt t Q,valAt t (pderiv 0 Q),valAt t (pderiv 1 Q),
      valAt p Q,valAt q Q,valAt r Q] : Fin 6 → ℝ) i = 0
    fin_cases i <;> simp [dQ.1,dQ.2,zp,zq,zr]
  have qq : Q = 0 := congrArg Subtype.val bad
  exact nz (by rw [qq,map_zero])

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {R₀ : Finset Point}
variable {X a b c d Z e H J L : Finset Point} {S : Point → Finset (Finset Point)}
  {x y t p : Point}
variable {u : Finset Point → Equation} {z : Point}

theorem Balanced.rowA (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hx : x ∈ family c d e (H ∪ J)) :
    (rows S e x).card = 6 ∧
    ∀ L ∈ rows S e x, IsLine X L ∧ L ≠ c := by
  obtain ⟨cx,_,_,_,_,ex⟩ := P.user_data g v w hx
  constructor
  · unfold rows
    rw [card_erase_of_mem ex,cx.1]
  intro M hm
  have l := (mem_erase.mp hm).2
  refine ⟨cx.2.1 _ l,?_⟩
  intro eq
  rw [eq] at l
  rcases mem_union.mp hx with h|h
  · have xc := (mem_sdiff.mp h).1
    exact avoid_user v xc l xc
  exact (w _ (mem_sdiff.mp h).1).2.2.2 l

theorem Balanced.samples5 (P : Balanced X c d Z e H J S R₀) (g : Frame X a b c d Z)
    {M N : Finset Point} 
    (sub : M ⊆ H ∪ J) (zm : (R₀ ∩ M).card = 3)
    (cm : (c ∩ M).card = 1) (dm : (d ∩ M).card = 1)
    (zn : Disjoint (R₀ ∩ M) N) (cn : Disjoint (c ∩ M) N) (dn : Disjoint (d ∩ M) N) :
    ∃ T ⊆ M, T.card = 5 ∧ ∀ t ∈ T, t ∉ a ∧ t ∉ b ∧ t ∉ e ∧ t ∉ N := by
  let R := (R₀ ∩ M) ∪ ((c ∩ M) ∪ (d ∩ M))
  have rs : R ⊆ M := union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
  have dis : Disjoint (R₀ ∩ M) ((c ∩ M) ∪ (d ∩ M)) := by
    apply disjoint_left.mpr
    intro z hz h
    have zz := (mem_sdiff.mp (P.sub (mem_inter.mp hz).1)).1
    rcases mem_union.mp h with h|h
    · exact (g.outside (mem_inter.mp h).1).2.2.2.2 zz
    exact (g.swap.outside (mem_inter.mp h).1).2.2.2.2 zz
  have size : R.card = 5 := by
    unfold R
    rw [card_union_of_disjoint dis,
      card_union_of_disjoint (g.cd.mono inter_subset_left inter_subset_left),zm,cm,dm]
  refine ⟨R,rs,size,?_⟩
  intro t tr
  rcases mem_union.mp tr with h|h
  · obtain ⟨tz,te⟩ := mem_sdiff.mp (P.sub (mem_inter.mp h).1)
    rw [g.residual] at tz
    have out := (mem_sdiff.mp tz).2
    exact ⟨fun v => out (mem_union_left _ (mem_union_left _ v)),
      fun v => out (mem_union_left _ (mem_union_right _ v)),te,disjoint_left.mp zn h⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨tc,tm⟩ := mem_inter.mp h
    obtain ⟨_,ta,tb,_⟩ := g.outside tc
    exact ⟨ta,tb,disjoint_left.mp P.coff (mem_inter.mpr ⟨tc,sub tm⟩),disjoint_left.mp cn h⟩
  obtain ⟨td,tm⟩ := mem_inter.mp h
  obtain ⟨_,ta,tb,_⟩ := g.swap.outside td
  exact ⟨ta,tb,disjoint_left.mp P.doff (mem_inter.mpr ⟨td,sub tm⟩),disjoint_left.mp dn h⟩

set_option maxHeartbeats 1100000 in
theorem Balanced.equal_on (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hx : x ∈ family c d e (H ∪ J)) (hy : y ∈ family c d e (H ∪ J))
    {F G : Curve} (df : F.totalDegree ≤ 6) (dg : G.totalDegree ≤ 6)
    (za : ∀ r ∈ a, valAt r F = valAt r G)
    (fx : ∀ r ∈ X, valAt r F = 0 ↔ r ∈ (rows S e x).biUnion id)
    (fy : ∀ r ∈ X, valAt r G = 0 ↔ r ∈ (rows S e y).biUnion id)
    (sz : z ∈ J) (tz : t ∈ J) (r : ℝ) (nz : 1 + r ≠ 0) :
    valAt (skew z t r) F = valAt (skew z t r) G := by
  obtain ⟨cx,_,_,xb,xh,ex⟩ := P.user_data g v w hx
  obtain ⟨cy,_,_,yb,yh,_⟩ := P.user_data g v w hy
  obtain ⟨A,da,aa,oa⟩ := pencil_peel (n := 5) g.la (Subset.refl a)
    ((totalDegree_sub _ _).trans (max_le df dg)) (by rw [g.na];decide)
    (fun i hi => by rw [map_sub,za i hi,sub_self])
  have zero (i) (ix : i ∈ X) (ie : i ∉ e) (nx : x ≠ i) (ny : y ≠ i) :
      valAt i (F - G) = 0 := by
    rw [map_sub, (fx i ix).mpr ((erased cx ix ie).mpr nx.symm),
      (fy i ix).mpr ((erased cy ix ie).mpr ny.symm),sub_self]
  have bn : b ∉ S x := by
    rcases mem_union.mp hx with h|h
    · exact (v _ (mem_sdiff.mp h).1).2.2.1
    exact (w _ (mem_sdiff.mp h).1).2.2.1
  have sb : 5 < (b \ e).card := by
    have cnt := card_sdiff_add_card_inter b e
    have small := g.lb.overlap (cx.2.1 _ ex) (fun eq => bn (eq.symm ▸ ex))
    have := g.nb
    omega
  have zb (i) (hi : i ∈ b \ e) : valAt i A = 0 := by
    obtain ⟨ib,ie⟩ := mem_sdiff.mp hi
    exact (oa i (g.lb.sub ib) (disjoint_right.mp g.ab ib)).mpr
      (zero _ (g.lb.sub ib) ie (fun n => xb (n.symm ▸ ib)) (fun n => yb (n.symm ▸ ib)))
  obtain ⟨B,db,ab,ob⟩ := pencil_peel (n := 4) g.lb sdiff_subset da sb zb
  have zerob (i) (ix : i ∈ X) (ia : i ∉ a) (ib : i ∉ b) (ie : i ∉ e)
      (ih : i ∈ H ∪ J) : valAt i B = 0 := by
    rw [ob i ix ib,oa i ix ia]
    exact zero _ ix ie (fun n => xh (n.symm ▸ ih)) (fun n => yh (n.symm ▸ ih))
  obtain ⟨V,sv,cv,ok⟩ := P.samples5 (N := ∅) g subset_union_left P.zh P.ch P.dh
    (by simp) (by simp) (by simp)
  have zh (i) (hi : i ∈ V) : valAt i B = 0 := by
    obtain ⟨ia,ib,ie,_⟩ := ok _ hi
    exact zerob i (P.lh.sub (sv hi)) ia ib ie (mem_union_left _ (sv hi))
  obtain ⟨D,dd,ad,od⟩ := pencil_peel (n := 3) P.lh sv db (by rw [cv];decide) zh
  have rev (K) (dis : Disjoint (K ∩ H) J) : Disjoint (K ∩ J) H := by
    apply disjoint_left.mpr
    intro i hi j
    exact disjoint_left.mp dis (mem_inter.mpr ⟨(mem_inter.mp hi).1,j⟩) (mem_inter.mp hi).2
  obtain ⟨W,sw,cw,onw⟩ := P.samples5 g subset_union_right P.zj P.cj P.dj
    (rev _ P.gap) (rev _ P.cgap) (rev _ P.dgap)
  have zj (i) (hi : i ∈ W) : valAt i D = 0 := by
    obtain ⟨ia,ib,ie,ih⟩ := onw _ hi
    have ix := P.lj.sub (sw hi)
    exact (od _ ix ih).mpr (zerob i ix ia ib ie (mem_union_right _ (sw hi)))
  obtain ⟨j,hj,ej⟩ := P.lj
  have throughJ (i) (hi : i ∈ J) : through j i := by
    rw [ej] at hi
    exact (mem_filter.mp hi).2
  obtain ⟨R,er⟩ := line_dvd_zeros hj dd (show 3 < W.card by rw [cw];decide)
    (fun i hi => throughJ i (sw hi)) zj
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply aa
  apply ab
  apply ad
  rw [er,map_mul,(form_through _ _).mpr (through_skew (throughJ _ sz) (throughJ _ tz) r nz),zero_mul]

set_option maxHeartbeats 1100000 in
theorem Balanced.upper_spare (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (pc : p ∈ c) (ph : p ∈ H) (avoid : J ∉ deck S c d e (H ∪ J)) :
    ((deck S c d e (H ∪ J)).filter fun l => p ∈ l).card ≤ 5 := by
  have family_size : 0 < (family c d e (H ∪ J)).card := by
    rw [P.uc] at cc
    rw [P.ud] at dd
    have h := card_union_add_card_inter (active c e (H ∪ J)) (active d e (H ∪ J))
    have k := card_le_card (show active c e (H ∪ J) ∩ active d e (H ∪ J) ⊆
      active d e (H ∪ J) from inter_subset_right)
    unfold family
    omega
  obtain ⟨y,hy⟩ := card_pos.mp family_size
  obtain ⟨cy,ny,ya,_,yo,ey⟩ := P.user_data g v w hy
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (c ∩ J).card by rw [P.cj];decide)
  obtain ⟨tc,tj⟩ := mem_inter.mp ht
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (d ∩ J).card by rw [P.dj];decide)
  obtain ⟨zd,zj⟩ := mem_inter.mp hz
  have zt : z ≠ t := fun n => disjoint_left.mp g.cd tc (n ▸ zd)
  have pj : p ∉ J := disjoint_left.mp P.cgap (mem_inter.mpr ⟨pc,ph⟩)
  have te := disjoint_left.mp P.coff (mem_inter.mpr ⟨tc,mem_union_right H tj⟩)
  have cov : t ∈ (rows S e y).biUnion id :=
    (erased cy (P.lj.sub tj) te).mpr (fun h => yo (mem_union_right _ (h ▸ tj)))
  obtain ⟨u,hu⟩ := eqs_exist X
  refine projection_count hu P.lj zj tj zt (g.lc.sub pc) pj ?_ ?_ ?_ (P.rowA g v w hy).1 cov
  · intro L hl
    obtain ⟨mem,pl⟩ := mem_filter.mp hl
    obtain ⟨x,hx,lx⟩ := mem_biUnion.mp mem
    obtain ⟨ll,ne⟩ := (P.rowA g v w hx).2 _ lx
    refine ⟨ll,pl,?_⟩
    intro tl
    have e := card_le_one.mp (ll.overlap g.lc ne) p (mem_inter.mpr ⟨pl,pc⟩)
      t (mem_inter.mpr ⟨tl,tc⟩)
    exact pj (e.symm ▸ tj)
  · intro M hm
    refine ⟨((P.rowA g v w hy).2 _ hm).1,?_⟩
    intro h
    rw [h] at hm
    exact avoid (mem_biUnion.mpr ⟨y,hy,hm⟩)
  intro L hl j hj
  obtain ⟨mem,_⟩ := mem_filter.mp hl
  obtain ⟨x,hx,lx⟩ := mem_biUnion.mp mem
  obtain ⟨cx,nx,xa,_,_,ex⟩ := P.user_data g v w hx
  obtain ⟨i,ia,ie,_⟩ := unique_hit cy g.la g.na ya ny ey
  obtain ⟨r,_,df,fi,fa,fx⟩ := pencil_sample hu cx g.la g.na xa nx ex ia ie
  obtain ⟨q,nq,dg,gi,ga,fy⟩ := pencil_sample hu cy g.la g.na ya ny ey ia ie
  have size := ((P.rowA g v w hx).1).trans (P.rowA g v w hy).1.symm
  refine projected_hit nq (common_project (r := r) size ?_ j) lx hj
  intro b nb
  refine P.equal_on g v w hx hy df dg ?_ fx fy zj tj b nb
  intro d hd
  by_cases ne : d = i
  · subst d
    exact fi.trans gi.symm
  exact (fa d hd ne).trans (ga d hd ne).symm

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {R₀ : Finset Point}

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {e J A : Finset Point} {q t : Point}

theorem Balanced.also_b (_P : Balanced X c d Z e H J S R₀)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hx : x ∈ family c d e (H ∪ J)) : b ∉ S x := by
  rcases mem_union.mp hx with h|h
  · exact (v x (mem_sdiff.mp h).1).2.2.1
  exact (w x (mem_sdiff.mp h).1).2.2.1

theorem slot_hit {T : Finset (Finset Point)}
    (cv : IsCover X x T) (la : IsLine X A) (na : A.card = 7) (xa : x ∉ A) (an : A ∉ T)
    (ex : e ∈ T) (lx : L ∈ T.erase e) :
    ∃ p ∈ A, p ∈ L ∧ p ∉ e ∧ ∀ M ∈ T, M ≠ L → p ∉ M := by
  obtain ⟨ne,lt⟩ := mem_erase.mp lx
  obtain ⟨z,za,zl,only⟩ := unique_hit cv la na xa an lt
  have bad (M) (hm : M ∈ T) (mn : M ≠ L) : z ∉ M := fun h =>
    (only z za).mpr zl (mem_biUnion.mpr ⟨M,mem_erase.mpr ⟨mn,hm⟩,h⟩)
  exact ⟨z,za,zl,bad _ ex ne.symm,bad⟩

theorem Balanced.seven_slot (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (mh : H ∈ deck S c d e (H ∪ J)) :
    H.card = 7 ∧ Disjoint e H ∧ (a ∩ H).card = 1 ∧ (b ∩ H).card = 1 := by
  obtain ⟨x,hx,lx⟩ := mem_biUnion.mp mh
  obtain ⟨cv,an,xa,xb,_,ex⟩ := P.user_data g v w hx
  obtain ⟨i,ia,ih,ie,_⟩ := slot_hit cv g.la g.na xa an ex lx
  obtain ⟨j,jb,jh,je,_⟩ := slot_hit cv g.lb g.nb xb (P.also_b v w hx) ex lx
  obtain ⟨T,sub,cnt,ok⟩ := P.jet_five g P.lh subset_union_left P.zh P.ch P.dh
    P.gap P.cgap P.dgap
  have sub' : insert i (insert j T) ⊆ H \ e := by
    apply insert_subset (mem_sdiff.mpr ⟨ih,ie⟩)
    apply insert_subset (mem_sdiff.mpr ⟨jh,je⟩)
    exact fun y hy => mem_sdiff.mpr ⟨sub hy,(ok y hy).2.2.1⟩
  have ij : i ≠ j := fun h => disjoint_left.mp g.ab ia (h.symm ▸ jb)
  have ni : i ∉ T := fun h => (ok i h).1 ia
  have nj : j ∉ T := fun h => (ok j h).2.1 jb
  have bound := card_le_card sub'
  rw [card_insert_of_notMem (by simp [ij,ni]),card_insert_of_notMem nj] at bound
  have hi := cap _ P.lh
  have cnt' := card_sdiff_add_card_inter H e
  have ah : a ≠ H := fun h => disjoint_right.mp g.ab jb (h.symm ▸ jh)
  have bh : b ≠ H := fun h => disjoint_left.mp g.ab ia (h.symm ▸ ih)
  exact ⟨by omega,(disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (H ∩ e).card = 0 by omega))).symm,
    le_antisymm (g.la.overlap P.lh ah) (card_pos.mpr ⟨i,mem_inter.mpr ⟨ia,ih⟩⟩),
    le_antisymm (g.lb.overlap P.lh bh) (card_pos.mpr ⟨j,mem_inter.mpr ⟨jb,jh⟩⟩)⟩

theorem Balanced.odd (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (le : IsLine X e) (avoid : J ∉ deck S c d e (H ∪ J))
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3) :
    H ∉ deck S c d e (H ∪ J) := by
  intro mh
  obtain ⟨nh,eh,ah,bh⟩ := P.seven_slot g v w cap mh
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (c ∩ J).card by rw [P.cj];decide)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (d ∩ J).card by rw [P.dj];decide)
  obtain ⟨pc,pj⟩ := mem_inter.mp hp
  obtain ⟨qd,qj⟩ := mem_inter.mp hq
  have ph : p ∉ H := fun h => disjoint_left.mp P.cgap (mem_inter.mpr ⟨pc,h⟩) pj
  have qh : q ∉ H := fun h => disjoint_left.mp P.dgap (mem_inter.mpr ⟨qd,h⟩) qj
  have p5 := P.flipped.full_spare g v w cc dd pc pj (by rw [union_comm J]; exact avoid)
  have q5 := P.flipped.flip_rows.full_spare g.swap w v dd cc qd qj (by
    rw [union_comm J]
    unfold deck family; rw [union_comm (active d _ _)];exact avoid)
  rw [union_comm J] at p5 q5
  have comm : deck S d c e (H ∪ J) = deck S c d e (H ∪ J) := by
    unfold deck family; rw [union_comm (active d _ _)]
  rw [comm] at q5
  let U := (deck S c d e (H ∪ J)).erase H
  have same (r) (rn : r ∉ H) :
      (U.filter fun l => r ∈ l) = ((deck S c d e (H ∪ J)).filter fun l => r ∈ l) := by
    ext L
    simp only [U,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => rn (e ▸ h.2),h.1⟩,h.2⟩⟩
  rw [← same p ph] at p5
  rw [← same q qh] at q5
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Users c S e).card by omega)
  have xc := (mem_filter.mp hx).1
  have ex := (mem_filter.mp hx).2
  obtain ⟨_,xa,xb,_⟩ := g.outside xc
  have size (A) (la : IsLine X A) (na : A.card = 7) (nh : (A ∩ H).card = 1)
      (xe : x ∉ A) (an : A ∉ S x) : (active A e H).card = 5 := by
    obtain ⟨i,ia,ie,_⟩ := unique_hit (v _ xc).1 la na xe an ex
    have ae : (A ∩ e).card = 1 := le_antisymm (la.overlap le (fun h => an (h.symm ▸ ex)))
      (card_pos.mpr ⟨i,mem_inter.mpr ⟨ia,ie⟩⟩)
    have cnt := card_sdiff_add_card_inter A (e ∪ H)
    rw [split_three eh,ae,nh,na] at cnt
    unfold active
    omega
  have a5 := size a g.la g.na ah xa (v _ xc).2.1
  have b5 := size b g.lb g.nb bh xb (v _ xc).2.2.1
  have hits (l) (hl : l ∈ U) :
      IsLine X l ∧ (l ∩ active a e H).Nonempty ∧ (l ∩ active b e H).Nonempty := by
    obtain ⟨nh',ld⟩ := mem_erase.mp hl
    obtain ⟨y,hy,ly⟩ := mem_biUnion.mp ld
    obtain ⟨cv,an,ya,yb,yn,ey⟩ := P.user_data g v w hy
    have hy' : H ∈ S y := by
      by_contra bad
      obtain ⟨r,hr,re,_⟩ := unique_hit cv P.lh nh (fun h => yn (mem_union_left _ h)) bad ey
      exact disjoint_left.mp eh re hr
    have slot (A) (la : IsLine X A) (na : A.card = 7) (yn : y ∉ A) (abs : A ∉ S y) :
        (l ∩ active A e H).Nonempty := by
      obtain ⟨r,ra,rl,re,only⟩ := slot_hit cv la na yn abs ey ly
      exact ⟨r,mem_inter.mpr ⟨rl,mem_sdiff.mpr ⟨ra,fun h =>
        (mem_union.mp h).elim re (only H hy' nh'.symm)⟩⟩⟩
    exact ⟨cv.2.1 l (mem_erase.mp ly).2,slot a g.la g.na ya an,
      slot b g.lb g.nb yb (P.also_b v w hy)⟩
  have pu := mem_sdiff.mpr ⟨pj,disjoint_right.mp g.gap (mem_union_left d pc)⟩
  have qu := mem_sdiff.mpr ⟨qj,disjoint_right.mp g.gap (mem_union_right c qd)⟩
  have eq := odd_values g.la g.lb g.ab P.lj sdiff_subset sdiff_subset a5 b5 pu qu p5 q5
    (fun h => avoid (mem_of_mem_erase h)) hits
  exact disjoint_left.mp g.cd pc (eq.symm ▸ qd)

theorem all_upper : SpareUpper X a b c d Z e S := by
  intro H J R₀ p P
  exact P.upper_spare

theorem Balanced.closed (P : Balanced X c d Z e H J S R₀)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3)
    (av : H ∉ deck S c d e (H ∪ J)) (av' : J ∉ deck S c d e (H ∪ J)) : False := by
  obtain ⟨t,tr⟩ := card_pos.mp (show 0 < (Z \ (e ∪ (H ∪ J))).card by rw [P.rem];decide)
  obtain ⟨x,hx⟩ := P.fork g v w cc dd all_upper av av' tr
  have comm : deck S d c e (H ∪ J) = deck S c d e (H ∪ J) := by
    unfold deck family; rw [union_comm (active d _ _)]
  obtain ⟨y,hy⟩ := P.flip_rows.fork g.swap w v dd cc all_upper
    (by rw [comm];exact av) (by rw [comm];exact av') tr
  exact P.no_forks g v w tr hx hy

theorem Frame.no_seven (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (unique : Unique7 X)
    (le : IsLine X e) (ne : e.card = 7)
    (ce : (c ∩ e).card = 1) (de : (d ∩ e).card = 1) (ze : (Z ∩ e).card = 3)
    (cc : (Users c S e).card = 3) (dd : (Users d S e).card = 3) : False := by
  obtain ⟨H,J,B⟩ := g.split_seven v w le ce de ze cc dd
  have P : Balanced X c d Z e H J S (Z \ e) :=
    ⟨Subset.refl _,B.lh,B.lj,B.zh,B.zj,B.gap,B.rem,B.ch,B.cj,B.dh,B.dj,B.cgap,B.dgap,
      B.coff,B.doff,B.uc,B.ud⟩
  have av : H ∉ deck S c d e (H ∪ J) := by
    intro mh
    apply P.odd g v w cap le _ cc dd mh
    intro mj
    obtain ⟨nh,eh,_⟩ := P.seven_slot g v w cap mh
    obtain ⟨nj,ej,_⟩ := P.flipped.seven_slot g v w cap (by rw [union_comm J];exact mj)
    have eq := unique e H J le P.lh P.lj ne nh nj eh ej
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (c ∩ H).card by rw [P.ch];decide)
    exact disjoint_left.mp P.cgap hs (eq ▸ (mem_inter.mp hs).2)
  exact P.closed g v w cc dd av (by
    rw [union_comm H]; exact P.flipped.odd g v w cap le (by rw [union_comm J];exact av) cc dd)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {J e : Finset Point}

theorem TightPair.side (pair : TightPair X c Z e H J S)
    (g : Frame X a b c d Z) :
    (c ∩ H).card = 1 ∧ (c ∩ J).card = 1 ∧ Disjoint (c ∩ H) J ∧
      Disjoint (c ∩ (H ∪ J)) e := by
  obtain ⟨lh,lj,count,_,three,⟨p,pc,ph,_,pf⟩,q,qc,qj,qh,_,qf⟩ := pair
  have nz : 0 < (Z ∩ J).card := by
    have sub : ((Z \ e) ∩ J) \ H ⊆ Z ∩ J :=
      sdiff_subset.trans (inter_subset_inter sdiff_subset (Subset.refl _))
    have := card_le_card sub
    omega
  have ch : c ∩ H = {p} := by
    have k := g.tight_overlap lh (by omega)
    have hit := mem_inter.mpr ⟨pc,ph⟩
    ext t
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp k _ h _ hit,fun h => h.symm ▸ hit⟩
  have cj : c ∩ J = {q} := by
    have k := g.tight_overlap lj nz
    have hit := mem_inter.mpr ⟨qc,qj⟩
    ext t
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp k _ h _ hit,fun h => h.symm ▸ hit⟩
  have pj : p ∉ J := by
    intro h
    have eq : p = q := mem_singleton.mp (cj ▸ mem_inter.mpr ⟨pc,h⟩)
    exact qh (eq ▸ ph)
  rw [inter_union_distrib_left,ch,cj]
  simp [pj,pf,qf]

theorem TightPair.mask (pair : TightPair X c Z e H J S) :
    ∃ R₀ ⊆ Z \ e, (R₀ ∩ H).card = 3 ∧ (R₀ ∩ J).card = 3 ∧ Disjoint (R₀ ∩ H) J := by
  obtain ⟨lh,lj,count,gap,three,_,q,_,qj,qh,_⟩ := pair
  have ne : H ≠ J := fun h => qh (h.symm ▸ qj)
  have many : 3 ≤ ((Z ∩ H) \ J).card := by
    have cnt := card_sdiff_add_card_inter (Z ∩ H) J
    have lim := (card_le_card (show (Z ∩ H) ∩ J ⊆ H ∩ J from
      inter_subset_inter inter_subset_right (Subset.refl _))).trans (lh.overlap lj ne)
    omega
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq many
  let V := ((Z \ e) ∩ J) \ H
  have vu : V ⊆ Z \ e := sdiff_subset.trans inter_subset_left
  have ud : U ⊆ Z \ e := by
    intro t ht
    have m := (mem_sdiff.mp (sub ht)).1
    exact mem_sdiff.mpr ⟨(mem_inter.mp m).1,disjoint_left.mp gap m⟩
  have uh : U ⊆ H := sub.trans (sdiff_subset.trans inter_subset_right)
  have uj : Disjoint U J := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2
  have vh : Disjoint V H := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have vj : V ⊆ J := sdiff_subset.trans inter_subset_right
  refine ⟨U ∪ V,union_subset ud vu,?_⟩
  rw [union_inter_distrib_right,union_inter_distrib_right,
    inter_eq_left.mpr uh,inter_eq_left.mpr vj,disjoint_iff_inter_eq_empty.mp uj,
    disjoint_iff_inter_eq_empty.mp vh,empty_union,union_empty]
  exact ⟨size,three,uj⟩

theorem Frame.shared_six (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (unique : Unique7 X)
    (le : IsLine X e) (ce : (c ∩ e).card = 1) (de : (d ∩ e).card = 1)
    (ze : (Z ∩ e).card = 2) (ud : (Users d S e).Nonempty) :
    (Users c S e).card ≤ 2 := by
  by_contra! high
  have high' := (g.user_bound v e).1
  have cc : (Users c S e).card = 3 := by omega
  obtain ⟨dd,H,J,Q,Q',uc,ud'⟩ := g.tight_both v w le ce de ze cc ud
  obtain ⟨ch,cj,cg,co⟩ := Q.side g
  obtain ⟨dh,dj,dg,doff⟩ := Q'.side g.swap
  obtain ⟨R₀,sub,zh,zj,zg⟩ := Q.mask
  have P : Balanced X c d Z e H J S R₀ :=
    ⟨sub,Q.1,Q.2.1,zh,zj,zg,Q.residual g ze,ch,cj,dh,dj,cg,dg,co,doff,uc,ud'⟩
  have av : H ∉ deck S c d e (H ∪ J) := by
    intro mh
    have nh := (P.seven_slot g v w cap mh).1
    have sh := (disjoint6 g cap unique Q.1 ch dh Q.2.2.1).1
    omega
  exact P.closed g v w cc dd av (by
    rw [union_comm H]; exact P.flipped.odd g v w cap le (by rw [union_comm J];exact av) cc dd)

theorem Frame.shared_limit (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (unique : Unique7 X)
    (le : IsLine X e) (sz : e.card = 4 + (Z ∩ e).card)
    (ce : (c ∩ e).card = 1) (de : (d ∩ e).card = 1)
    (uc : (Users c S e).Nonempty) (ud : (Users d S e).Nonempty) :
    (Users c S e).card ≤ 3 ∧ (Users d S e).card ≤ 3 ∧
    (Users c S e).card + (Users d S e).card ≤ 5 ∧
    (e.card < 7 → (Users c S e).card ≤ 2 ∧ (Users d S e).card ≤ 2) := by
  have l := g.third cap unique v w le sz ce de ud
  have r := g.swap.third cap unique w v le sz de ce uc
  have lc := (g.user_bound v e).1
  have ld := (g.swap.user_bound w e).1
  have lower (s : e.card < 7) :
      (Users c S e).card ≤ 2 ∧ (Users d S e).card ≤ 2 := by
    by_cases eq : (Z ∩ e).card = 2
    · exact ⟨g.shared_six v w cap unique le ce de eq ud,
        g.swap.shared_six w v cap unique le de ce eq uc⟩
    omega
  refine ⟨l,r,?_,lower⟩
  by_contra! bad
  have := cap _ le
  by_cases small : e.card < 7
  · have := lower small
    omega
  exact g.no_seven v w cap unique le (by omega) ce de (by omega) (by omega) (by omega)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {F T : Point → Finset Cell} {i : Cell}

def omits (c : Finset Point) (F : Point → Finset Cell) (i : Cell) :=
  c.filter fun x => i ∈ F x

def Labelled (c d : Finset Point) (T F : Point → Finset Cell) : Prop :=
  ∀ l ∈ ({c,d} : Finset _), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y → F x ∩ F y ⊆ l.biUnion T

theorem Labelled.swap (h : Labelled c d T F) : Labelled d c T F := by
  unfold Labelled
  rw [pair_comm,union_comm d]
  exact h

theorem Frame.other_label (g : Frame X a b c d Z) (grid : Grid X a b T)
    (lab : Labelled c d T F) (hi : i ∈ a ×ˢ b)
    (uc : (omits c F i).Nonempty) (ud : (omits d F i).Nonempty) :
    (c ∩ cells X a b T i).Nonempty := by
  obtain ⟨x,hx⟩ := uc
  obtain ⟨y,hy⟩ := ud
  obtain ⟨xc,xi⟩ := mem_filter.mp hx
  obtain ⟨yd,yi⟩ := mem_filter.mp hy
  have ne : x ≠ y := fun h => disjoint_left.mp g.cd xc (h.symm ▸ yd)
  have lbl := lab c (by simp) x xc y (mem_union_right _ yd) ne (mem_inter.mpr ⟨xi,yi⟩)
  obtain ⟨u,uc,ui⟩ := mem_biUnion.mp lbl
  have uu := mem_sdiff.mpr ⟨g.lc.sub uc,disjoint_right.mp g.gap (mem_union_left d uc)⟩
  exact ⟨u,mem_inter.mpr ⟨uc,(grid.inc hi uu).mpr ui⟩⟩

def activeCells (c d : Finset Point) (T F : Point → Finset Cell) (z : Point) :=
  T z ∩ (c ∪ d).biUnion F

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {J : Finset Point} {z : Point}

theorem Frame.third_gap (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (xc : x ∈ c) (fx : f ∈ S x)
    (lx : L ∈ (S x).erase f) (jx : J ∈ (S x).erase f)
    (hits : (J ∩ (rem15 c d Z f S \ L)).card = 5) :
    J.card = 7 ∧ Disjoint L J := by
  let A := rem15 c d Z f S \ L
  have jl : J ≠ L := by
    intro e
    rw [e,inter_comm] at hits
    have h : Disjoint A L := disjoint_left.mpr fun t ht => (mem_sdiff.mp ht).2
    change (A ∩ L).card = 5 at hits
    rw [disjoint_iff_inter_eq_empty.mp h,card_empty] at hits
    contradiction
  obtain ⟨cv,an,bn,_⟩ := v x xc
  obtain ⟨_,xa,xb,_⟩ := g.outside xc
  obtain ⟨u,ua,uj,_,um⟩ := slot_hit cv g.la g.na xa an fx jx
  obtain ⟨s,sb,sj,_,sm⟩ := slot_hit cv g.lb g.nb xb bn fx jx
  have us : u ≠ s := fun e => disjoint_left.mp g.ab ua (e.symm ▸ sb)
  have un : u ∉ J ∩ A := fun h => (g.rem15_off xc fx
    (mem_sdiff.mp (mem_inter.mp h).2).1).2.1 ua
  have sn : s ∉ J ∩ A := fun h => (g.rem15_off xc fx
    (mem_sdiff.mp (mem_inter.mp h).2).1).2.2.1 sb
  have sub : insert u (insert s (J ∩ A)) ⊆ J \ L := by
    apply insert_subset (mem_sdiff.mpr ⟨uj,um _ (mem_erase.mp lx).2 jl.symm⟩)
    apply insert_subset (mem_sdiff.mpr ⟨sj,sm _ (mem_erase.mp lx).2 jl.symm⟩)
    intro t ht
    exact mem_sdiff.mpr ⟨(mem_inter.mp ht).1,(mem_sdiff.mp (mem_inter.mp ht).2).2⟩
  have m := card_le_card sub
  change (J ∩ A).card = 5 at hits
  rw [card_insert_of_notMem (by simp [us,un]),card_insert_of_notMem sn,hits] at m
  have := cap J (cv.2.1 J (mem_erase.mp jx).2)
  have n := card_sdiff_add_card_inter J L
  exact ⟨by omega,(disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp
    (show (J ∩ L).card = 0 by omega))).symm⟩

theorem SplitFive.expanded (P : SplitFive X c d Z f L J K S z)
    (g : Frame X a b c d Z) (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (ze : (Z ∩ f).card = 1) (ce : (c ∩ f).card = 1) (de : (d ∩ f).card = 1)
    (cc : (Users c S f).card = 2) (dd : (Users d S f).card = 2)
    (xc : x ∈ c) (fx : f ∈ S x) (lx : L ∈ (S x).erase f) :
    let Y := rem15 c d Z f S
    (L ∩ Y).card = 5 ∧ Y ⊆ L ∪ J ∪ K ∧
    (Unique7 X → J ∉ (S x).erase f ∧ K ∉ (S x).erase f) := by
  let Y := rem15 c d Z f S
  let A := Y \ L
  let R := ((S x).erase f).erase L
  have xs := (v _ xc).1
  have rsub : R ⊆ S x := (erase_subset ..).trans (erase_subset ..)
  have sr : R.card = 5 := by
    unfold R
    rw [card_erase_of_mem lx,card_erase_of_mem fx,xs.1]
  have cover : A ⊆ R.biUnion id := by
    intro t ht
    obtain ⟨ty,tl⟩ := mem_sdiff.mp ht
    obtain ⟨tx,_,_,tf,nx⟩ := g.rem15_off xc fx ty
    obtain ⟨M,hm,tm⟩ := mem_biUnion.mp ((erased xs tx tf).mpr nx)
    exact mem_biUnion.mpr ⟨M,mem_erase.mpr ⟨fun h => tl (h ▸ (show t ∈ M from tm)),hm⟩,tm⟩
  have bound (M : Finset Point) (lm : IsLine X M) : (M ∩ A).card ≤ 5 := by
    by_cases mx : M ∈ S x
    · have sub : M ∩ A ⊆ M ∩ Y := inter_subset_inter (Subset.refl _) sdiff_subset
      have le := card_le_card sub
      have cost := g.row_slots v xc fx mx
      change (M ∩ Y).card + 2 ≤ M.card at cost
      have := cap _ lm
      omega
    have bnd := counted xs lm mx rsub
    rw [sr] at bnd
    exact (card_le_card (inter_subset_inter (Subset.refl _) cover)).trans bnd
  have comp : Y ⊆ L ∪ J ∪ K := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact P.cover h
    rcases mem_union.mp h with h|h
    · exact (mem_inter.mp (P.spareC.symm ▸ h : t ∈ c ∩ (L ∪ J ∪ K))).2
    exact (mem_inter.mp (P.spareD.symm ▸ h : t ∈ d ∩ (L ∪ J ∪ K))).2
  have sub : A ⊆ J ∩ A ∪ K ∩ A := by
    intro t ht
    obtain ⟨ty,tl⟩ := mem_sdiff.mp ht
    rcases mem_union.mp (comp ty) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_union.mp h).resolve_left tl,ht⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨h,ht⟩)
  have rem := (card_le_card sub).trans (card_union_le ..)
  have cj := bound J P.lj
  have ck := bound K P.lk
  have sy : Y.card = 15 := g.size15 v w ze ce de cc dd
  have cnt := card_sdiff_add_card_inter Y L
  rw [inter_comm Y] at cnt
  change A.card + (L ∩ Y).card = Y.card at cnt
  have cost := g.row_slots v xc fx (mem_erase.mp lx).2
  change (L ∩ Y).card + 2 ≤ L.card at cost
  have nl := cap _ P.lh

  have nj : (J ∩ A).card = 5 := by omega
  have nk : (K ∩ A).card = 5 := by omega
  have ct := card_le_card sub
  have both := card_union_add_card_inter (J ∩ A) (K ∩ A)
  have gap : Disjoint (J ∩ A) (K ∩ A) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have neq : J ≠ K := by
    intro eq
    rw [eq,union_idempotent] at ct
    omega
  have other (M N : Finset Point) (ln : IsLine X N)
      (nm : (M ∩ A).card = 5) (nn : (N ∩ A).card = 5)
      (dis : Disjoint (M ∩ A) (N ∩ A)) (mx : M ∈ (S x).erase f) :
      N ∈ (S x).erase f := by
    have ml : M ≠ L := by
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (M ∩ A).card by omega)
      exact fun h => (mem_sdiff.mp (mem_inter.mp ht).2).2 (h ▸ (mem_inter.mp ht).1)
    have mr : M ∈ R := mem_erase.mpr ⟨ml,mx⟩
    have na : N ∩ A ⊆ N ∩ (R.erase M).biUnion id := by
      intro t ht
      obtain ⟨tn,ta⟩ := mem_inter.mp ht
      obtain ⟨B,hb,tb⟩ := mem_biUnion.mp (cover ta)
      have bm : B ≠ M := fun e =>
        disjoint_right.mp dis ht (mem_inter.mpr ⟨e ▸ (show t ∈ B from tb),ta⟩)
      exact mem_inter.mpr ⟨tn,mem_biUnion.mpr ⟨B,mem_erase.mpr ⟨bm,hb⟩,tb⟩⟩
    have nx : N ∈ S x := by
      by_contra out
      have n := (card_le_card na).trans (counted xs ln out ((erase_subset _ _).trans rsub))
      rw [nn,card_erase_of_mem mr,sr] at n
      omega
    have nf : N ≠ f := by
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (N ∩ A).card by omega)
      have off := (g.rem15_off xc fx (mem_sdiff.mp (mem_inter.mp ht).2).1).2.2.2.1
      exact fun h => off (h ▸ (mem_inter.mp ht).1)
    exact mem_erase.mpr ⟨nf,nx⟩
  refine ⟨by change (L ∩ Y).card = 5;omega,comp,?_⟩
  intro unique
  have bad (jx : J ∈ (S x).erase f) (kx : K ∈ (S x).erase f) : False := by
    obtain ⟨n1,d1⟩ := g.third_gap v cap xc fx lx jx nj
    obtain ⟨n2,d2⟩ := g.third_gap v cap xc fx lx kx nk
    exact neq (unique _ _ _ P.lh P.lj P.lk (by omega) n1 n2 d1 d2)
  exact ⟨fun h => bad h (other J K P.lk nj nk gap h),
    fun h => bad (other K J P.lj nk nj gap.symm h) h⟩

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {z : Point} {T : Finset (Finset Point)}

def isFive (Z c d : Finset Point) (S : Point → Finset (Finset Point)) (L : Finset Point) :=
  (Z ∩ L).card = 1 ∧ (c ∩ L).card = 1 ∧ (d ∩ L).card = 1 ∧
    (Users c S L).card = 2 ∧ (Users d S L).card = 2 ∧ L.card = 5

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
open Finset
variable {α : Type*} [DecidableEq α]

end OMA.S_g_gasca_maeztu_7.Sparse

/- Adapted from the public H3.H1 proof, small degree argument by @drdedge. -/
section
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
class Lin (α Λ : Type) [Membership α Λ] : Prop where
  eq : ∀ {p q : α} {l m : Λ}, p ≠ q → p ∈ l → q ∈ l → p ∈ m → q ∈ m → l = m
variable {α Λ : Type} [Membership α Λ]
noncomputable def tr (A : Finset α) (l : Λ) := A.filter (· ∈ l)
noncomputable def off (A : Finset α) (l : Λ) := A.filter (· ∉ l)
theorem mem_tr {A : Finset α} {l : Λ} {p : α} : p ∈ tr A l ↔ p ∈ A ∧ p ∈ l := mem_filter
theorem mem_off {A : Finset α} {l : Λ} {p : α} : p ∈ off A l ↔ p ∈ A ∧ p ∉ l := mem_filter
theorem tr_off (A : Finset α) (l : Λ) : (tr A l).card + (off A l).card = A.card :=
  card_filter_add_card_filter_not _
structure Cov (n : ℕ) (A : Finset α) (x : α) (S : Finset Λ) : Prop where
  size : S.card ≤ n
  away : ∀ l ∈ S, x ∉ l
  hit : ∀ y ∈ A, y ≠ x → ∃ l ∈ S, y ∈ l
variable (Λ) in
def GN (n : ℕ) (A : Finset α) : Prop :=
  A.card = (n+2)*(n+1)/2 ∧ ∀ x ∈ A, ∃ S : Finset Λ, Cov n A x S
def Big (n : ℕ) (A : Finset α) (l : Λ) : Prop := (tr A l).card = n+1
variable (Λ) in
def Three (n : ℕ) (A : Finset α) : Prop :=
  ∃ a b c : Λ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Big n A a ∧ Big n A b ∧ Big n A c
theorem cover_big {T : Finset α} {S : Finset Λ} {k : ℕ} (hit : ∀ y ∈ T, ∃ l ∈ S, y ∈ l)
    (big : S.card * k < T.card) : ∃ l ∈ S, k < (tr T l).card := by
  by_contra! hh
  have sub : T ⊆ S.biUnion (tr T) := fun y hy => by
    obtain ⟨l,hl,yl⟩ := hit y hy
    exact mem_biUnion.mpr ⟨l,hl,mem_tr.mpr ⟨hy,yl⟩⟩
  exact absurd ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hh)) (by omega)
theorem Cov.ne_cov {n : ℕ} {A : Finset α} {x y : α} {S T : Finset Λ} (c : Cov n A x S)
    (d : Cov n A y T) (hy : y ∈ A) (ne : y ≠ x) : ¬ S ⊆ T := fun s => by
  obtain ⟨l,hl,yl⟩ := c.hit y hy ne
  exact d.away l (s hl) yl
variable [Lin α Λ] [Nonempty α]
theorem pack {m : Λ} {T : Finset α} {S : Finset Λ} (hm : ∀ y ∈ T, y ∈ m)
    (hit : ∀ y ∈ T, ∃ l ∈ S, y ∈ l) (no : m ∉ S) : T.card ≤ S.card ∧
    (S.card ≤ T.card → ∃ g : Λ → α, Set.InjOn g ↑S ∧ ∀ l ∈ S, g l ∈ T ∧ g l ∈ l) := by
  have : Nonempty Λ := ⟨m⟩
  choose! f hf using hit
  have inj : Set.InjOn f ↑T := fun x hx y hy e => by_contra fun ne =>
    no (Lin.eq ne (hm x hx) (hm y hy) (hf x hx).2 (e ▸ (hf y hy).2) ▸ (hf x hx).1)
  have maps : Set.MapsTo f ↑T ↑S := fun y hy => (hf y hy).1
  refine ⟨card_le_card_of_injOn f maps inj,fun le => ?_⟩
  have sur : ∀ l ∈ S, ∃ y ∈ T, f y = l := surjOn_of_injOn_of_card_le f maps inj le
  choose! g hg using sur
  refine ⟨g,fun a ha b hb e => by rw [← (hg a ha).2,← (hg b hb).2,e],fun l hl => ⟨(hg l hl).1,?_⟩⟩
  have := (hf (g l) (hg l hl).1).2
  rwa [(hg l hl).2] at this
theorem Cov.max {n : ℕ} {A T : Finset α} {x : α} {S : Finset Λ} {m : Λ} (c : Cov n A x S)
    (sub : T ⊆ A) (hm : ∀ y ∈ T, y ∈ m) (hx : x ∉ T) (big : n < T.card) : m ∈ S := by
  by_contra no
  have := (pack hm (fun y hy => c.hit y (sub hy) (fun e => hx (e ▸ hy))) no).1
  have := c.size
  omega
theorem Cov.big {n : ℕ} {A : Finset α} {x : α} {S : Finset Λ} {m : Λ} (c : Cov n A x S)
    (b : Big n A m) (hx : x ∉ m) : m ∈ S :=
  c.max (T := tr A m) (filter_subset _ _) (fun _ h => (mem_tr.mp h).2)
    (fun h => hx (mem_tr.mp h).2) (by rw [b]; omega)
theorem GN.le {n : ℕ} {A : Finset α} (h : GN Λ n A) (m : Λ) : (tr A m).card ≤ n+1 := by
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tr A m).card by omega)
  obtain ⟨S,c⟩ := h.2 x (mem_tr.mp hx).1
  exact c.away m (c.max (T := (tr A m).erase x) ((erase_subset _ _).trans (filter_subset _ _))
    (fun _ h => (mem_tr.mp (mem_of_mem_erase h)).2) (notMem_erase _ _)
    (by rw [card_erase_of_mem hx]; omega)) (mem_tr.mp hx).2
theorem GN.remove {n : ℕ} {A : Finset α} {m : Λ} (h : GN Λ (n+1) A) (b : Big (n+1) A m) :
    GN Λ n (off A m) := by
  constructor
  · have t := tr_off A m
    rw [b,h.1,show (n+1+2)*(n+1+1) = (n+2)*(n+1)+2*(n+2) by ring] at t
    omega
  · intro x hx
    obtain ⟨xa,xm⟩ := mem_off.mp hx
    obtain ⟨S,c⟩ := h.2 x xa
    refine ⟨S.erase m,?_,fun l hl => c.away l (mem_of_mem_erase hl),fun y hy ne => ?_⟩
    · have := c.size
      rw [card_erase_of_mem (c.big b xm)]
      omega
    · obtain ⟨ya,ym⟩ := mem_off.mp hy
      obtain ⟨l,hl,yl⟩ := c.hit y ya ne
      exact ⟨l,mem_erase.mpr ⟨fun e => ym (e ▸ yl),hl⟩,yl⟩
theorem GN.conc {n : ℕ} {A : Finset α} (h : GN Λ n A) {k l m : Λ} (kl : k ≠ l) (mk : m ≠ k)
    (ml : m ≠ l) (bk : Big n A k) (bl : Big n A l) (bm : Big n A m) {v : α} (hv : v ∈ A)
    (vm : v ∈ m) (vk : v ∈ k) (vl : v ∈ l) (hn : 0 < n) : False := by
  have v' : v ∈ tr A m := mem_tr.mpr ⟨hv,vm⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((tr A m).erase v).card by
    rw [card_erase_of_mem v',bm]; omega)
  obtain ⟨xv,hx'⟩ := mem_erase.mp hx
  obtain ⟨xa,xm⟩ := mem_tr.mp hx'
  obtain ⟨S,c⟩ := h.2 x xa
  have ks := c.big bk (fun e => mk (Lin.eq xv xm vm e vk))
  have ls := c.big bl (fun e => ml (Lin.eq xv xm vm e vl))
  have p := (pack (m := m) (T := ((tr A m).erase v).erase x) (S := (S.erase k).erase l)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase (mem_of_mem_erase hy))).2) (fun y hy => by
      obtain ⟨yx,hy⟩ := mem_erase.mp hy
      obtain ⟨yv,hy⟩ := mem_erase.mp hy
      obtain ⟨ya,ym⟩ := mem_tr.mp hy
      obtain ⟨j,hj,yj⟩ := c.hit y ya yx
      exact ⟨j,mem_erase.mpr ⟨fun e => ml (Lin.eq yv ym vm (e ▸ yj) vl),
        mem_erase.mpr ⟨fun e => mk (Lin.eq yv ym vm (e ▸ yj) vk),hj⟩⟩,yj⟩)
    (fun hm => c.away m (mem_of_mem_erase (mem_of_mem_erase hm)) xm)).1
  have ls' : l ∈ S.erase k := mem_erase.mpr ⟨kl.symm,ls⟩
  have two := card_pos.mpr ⟨l,ls'⟩
  rw [card_erase_of_mem hx,card_erase_of_mem v',bm,card_erase_of_mem ls'] at p
  rw [card_erase_of_mem ks] at p two
  have := c.size
  omega
theorem GN.meet {n : ℕ} {A : Finset α} (h : GN Λ n A) {l m : Λ} (_ne : m ≠ l)
    (bl : Big n A l) (bm : Big n A m) : ∃ p ∈ A, p ∈ l ∧ p ∈ m := by
  by_contra! no
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tr A m).card by rw [bm]; omega)
  obtain ⟨xa,xm⟩ := mem_tr.mp hx
  obtain ⟨S,c⟩ := h.2 x xa
  have ls := c.big bl (fun e => no x xa e xm)
  have p := (pack (m := m) (T := (tr A m).erase x) (S := S.erase l)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase hy)).2) (fun y hy => by
      obtain ⟨yx,hy⟩ := mem_erase.mp hy
      obtain ⟨ya,ym⟩ := mem_tr.mp hy
      obtain ⟨j,hj,yj⟩ := c.hit y ya yx
      exact ⟨j,mem_erase.mpr ⟨fun e => no y ya (e ▸ yj) ym,hj⟩,yj⟩)
    (fun hm => c.away m (mem_of_mem_erase hm) xm)).1
  rw [card_erase_of_mem hx,bm,card_erase_of_mem ls] at p
  have := c.size
  have := card_pos.mpr ⟨l,ls⟩
  omega
theorem two_next {A : Finset α} {m : Λ} (h : GN Λ 2 A) (b : Big 2 A m) {x : α} (xa : x ∈ A)
    (xm : x ∈ m) : ∃ l : Λ, x ∉ l ∧ Big 2 A l := by
  obtain ⟨S,c⟩ := h.2 x xa
  have ms : m ∉ S := fun e => c.away m e xm
  have t := tr_off A m
  have b' := b
  rw [Big] at b'
  rw [b,h.1] at t
  have x' : x ∈ tr A m := mem_tr.mpr ⟨xa,xm⟩
  obtain ⟨-,g⟩ := pack (m := m) (T := (tr A m).erase x) (S := S)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase hy)).2) (fun y hy =>
      c.hit y (mem_tr.mp (mem_of_mem_erase hy)).1 (ne_of_mem_erase hy)) ms
  have cs := c.size
  obtain ⟨g,-,hg⟩ := g (by rw [card_erase_of_mem x',b]; omega)
  obtain ⟨l,ls,big⟩ := cover_big (T := off A m) (S := S) (k := 1)
    (fun y hy => c.hit y (mem_off.mp hy).1 (fun e => (mem_off.mp hy).2 (e ▸ xm))) (by omega)
  obtain ⟨gm,gl⟩ := hg l ls
  have gm := mem_tr.mp (mem_of_mem_erase gm)
  refine ⟨l,c.away l ls,le_antisymm (h.le l) ?_⟩
  have := card_le_card (show insert (g l) (tr (off A m) l) ⊆ tr A l from
    insert_subset (mem_tr.mpr ⟨gm.1,gl⟩) (filter_subset_filter _ (filter_subset _ _)))
  rw [card_insert_of_notMem (fun e => (mem_off.mp (mem_tr.mp e).1).2 gm.2)] at this
  omega
theorem two_three {A : Finset α} (h : GN Λ 2 A) : Three Λ 2 A := by
  obtain ⟨x,xa⟩ := card_pos.mp (show 0 < A.card by rw [h.1]; decide)
  obtain ⟨S,c⟩ := h.2 x xa
  have cs := c.size
  obtain ⟨m,ms,big⟩ := cover_big (T := A.erase x) (S := S) (k := 2)
    (fun y hy => c.hit y (mem_of_mem_erase hy) (ne_of_mem_erase hy))
    (by rw [card_erase_of_mem xa,h.1]; omega)
  have b : Big 2 A m := le_antisymm (h.le m)
    (big.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _))))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (tr A m).card by rw [b]; decide)
  obtain ⟨ya,ym⟩ := mem_tr.mp hy
  obtain ⟨l,yl,bl⟩ := two_next h b ya ym
  obtain ⟨p,pa,pl,pm⟩ := h.meet (show m ≠ l from fun e => yl (e ▸ ym)) bl b
  obtain ⟨k,pk,bk⟩ := two_next h b pa pm
  exact ⟨m,l,k,fun e => yl (e ▸ ym),fun e => pk (e ▸ pm),fun e => pk (e ▸ pl),b,bl,bk⟩
theorem three_step {n : ℕ} {A : Finset α} {m : Λ} (h : GN Λ (n+1) A) (b : Big (n+1) A m)
    (t : Three Λ n (off A m)) (claim : ∀ k l j : Λ, k ≠ l → k ≠ j → l ≠ j →
      Big n (off A m) k → Big n (off A m) l → Big n (off A m) j →
      (∀ y ∈ A, y ∈ m → y ∉ k) → (∀ y ∈ A, y ∈ m → y ∉ l) → False) : Three Λ (n+1) A := by
  obtain ⟨k,l,j,kl,kj,lj,bk,bl,bj⟩ := t
  have up (i : Λ) (bi : Big n (off A m) i) (hi : ¬ ∀ y ∈ A, y ∈ m → y ∉ i) :
      m ≠ i ∧ Big (n+1) A i := by
    push Not at hi
    obtain ⟨y,ya,ym,yi⟩ := hi
    refine ⟨fun e => ?_,le_antisymm (h.le i) ?_⟩
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (tr (off A m) i).card by rw [bi]; omega)
      exact (mem_off.mp (mem_tr.mp hz).1).2 (e ▸ (mem_tr.mp hz).2)
    · have := card_le_card (show insert y (tr (off A m) i) ⊆ tr A i from
        insert_subset (mem_tr.mpr ⟨ya,yi⟩) (filter_subset_filter _ (filter_subset _ _)))
      rwa [card_insert_of_notMem (fun e => (mem_off.mp (mem_tr.mp e).1).2 ym),bi] at this
  by_cases hk : ∀ y ∈ A, y ∈ m → y ∉ k
  · have hl := up l bl (claim k l j kl kj lj bk bl bj hk)
    have hj := up j bj (claim k j l kj kl lj.symm bk bj bl hk)
    exact ⟨m,l,j,hl.1,hj.1,lj,b,hl.2,hj.2⟩
  · have hk' := up k bk hk
    by_cases hl : ∀ y ∈ A, y ∈ m → y ∉ l
    · have hj := up j bj (claim l j k lj kl.symm kj.symm bl bj bk hl)
      exact ⟨m,k,j,hk'.1,hj.1,kj,b,hk'.2,hj.2⟩
    · have hl := up l bl hl
      exact ⟨m,k,l,hk'.1,hl.1,kl,b,hk'.2,hl.2⟩
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7.Small
open Finset
open scoped Classical
variable {α Λ : Type} [Membership α Λ] [Lin α Λ] [Nonempty α]
omit [Nonempty α] in
theorem sep {S : Finset Λ} {k u : Λ} {p q : α} (no : k ∉ S) (hu : u ∈ S) (ne : p ≠ q)
    (pk : p ∈ k) (qk : q ∈ k) (pu : p ∈ u) : q ∉ u := fun qu =>
  no (Lin.eq ne pk qk pu qu ▸ hu)
theorem Cov.reps {n : ℕ} {A : Finset α} {x : α} {S : Finset Λ} {m : Λ} (c : Cov n A x S)
    (b : Big n A m) (hx : x ∈ tr A m) : S.card = n ∧
    ∃ g : Λ → α, Set.InjOn g ↑S ∧ ∀ l ∈ S, g l ∈ (tr A m).erase x ∧ g l ∈ l := by
  obtain ⟨le,g⟩ := pack (m := m) (T := (tr A m).erase x) (S := S)
    (fun y hy => (mem_tr.mp (mem_of_mem_erase hy)).2) (fun y hy =>
      c.hit y (mem_tr.mp (mem_of_mem_erase hy)).1 (ne_of_mem_erase hy))
    (fun e => c.away m e (mem_tr.mp hx).2)
  have cs := c.size
  have e : ((tr A m).erase x).card = n := by rw [card_erase_of_mem hx,b]; rfl
  exact ⟨by omega,g (by omega)⟩
omit [Lin α Λ] [Nonempty α] in
theorem off_comm (A : Finset α) (l m : Λ) : off (off A l) m = off (off A m) l := by
  ext
  simp only [mem_off]
  tauto
omit [Nonempty α] in
theorem share {A : Finset α} {l m : Λ} (ne : l ≠ m) : (tr A l ∩ tr A m).card ≤ 1 :=
  card_le_one.mpr fun p hp q hq => by
    by_contra pq
    simp only [mem_inter,mem_tr] at hp hq
    exact ne (Lin.eq pq hp.1.2 hq.1.2 hp.2.2 hq.2.2)
omit [Nonempty α] in
theorem peel {A : Finset α} {l m : Λ} (ne : l ≠ m) :
    (tr A l).card ≤ (tr (off A m) l).card + 1 ∧
      ((∀ y ∈ A, y ∈ m → y ∉ l) → tr (off A m) l = tr A l) := by
  constructor
  · have sub : tr A l ⊆ tr (off A m) l ∪ (tr A l ∩ tr A m) := fun y hy => by
      simp only [mem_union,mem_inter,mem_tr,mem_off] at hy ⊢
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (share ne) _))
  · intro h
    ext y
    simp only [mem_tr,mem_off]
    have := h y
    tauto
theorem Big.off {n : ℕ} {A : Finset α} {l m : Λ} (h : GN Λ (n+1) A) (bl : Big (n+1) A l)
    (bm : Big (n+1) A m) (ne : l ≠ m) : Big n (off A m) l := by
  have := (h.remove bm).le l
  have := (peel (A := A) ne).1
  rw [Big] at *
  omega
omit [Lin α Λ] [Nonempty α] in
theorem Three.third {n : ℕ} {A : Finset α} (t : Three Λ n A) (l m : Λ) :
    ∃ k : Λ, k ≠ l ∧ k ≠ m ∧ Big n A k := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := t
  by_cases al : a = l <;> by_cases am : a = m <;> by_cases bl : b = l <;> by_cases bm : b = m <;>
    grind
theorem third_side {G : Finset α} (h : GN Λ 2 G) {k l : Λ} (kl : k ≠ l) (bk : Big 2 G k)
    (bl : Big 2 G l) : ∃ o ∈ G, o ∉ k ∧ o ∉ l ∧ (∀ y ∈ G, y ∉ k → y ∉ l → y = o) ∧ ∃ e : Λ, o ∈ e ∧
      e ≠ k ∧ e ≠ l ∧ (∃ y ∈ G, y ∈ k ∧ y ∉ l ∧ y ∈ e) ∧ ∃ z ∈ G, z ∈ l ∧ z ∉ k ∧ z ∈ e := by
  obtain ⟨o,eo⟩ := card_eq_one.mp ((h.remove bk).remove (bl.off h bk kl.symm)).1
  have uniq (y) : y ∈ off (off G k) l ↔ y = o := by rw [eo,mem_singleton]
  simp only [mem_off] at uniq
  obtain ⟨⟨oG,ok⟩,ol⟩ := (uniq o).mpr rfl
  obtain ⟨e,ek,el,be⟩ := (two_three h).third k l
  have side {k l : Λ} (el : e ≠ l) (un : ∀ y ∈ G, y ∉ k → y ∉ l → y = o) :
      ∃ y ∈ G, y ∈ k ∧ y ∉ l ∧ y ∈ e := by
    by_contra! no
    have sub : tr G e ⊆ (tr G e ∩ tr G l) ∪ {o} := fun y hy => by
      obtain ⟨yG,ye⟩ := mem_tr.mp hy
      by_cases yl : y ∈ l
      · simp [mem_tr,yG,ye,yl]
      · simp [un y yG (fun yk => no y yG yk yl ye) yl]
    have := (card_le_card sub).trans (card_union_le _ _)
    have := share (A := G) el
    rw [be,card_singleton] at *
    omega
  have h1 := (peel (A := G) ek).1
  have h2 := (peel (A := off G k) el).1
  rw [be] at h1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (tr (off (off G k) l) e).card by omega)
  rw [eo,mem_tr,mem_singleton] at hy
  exact ⟨o,oG,ok,ol,fun y a b c => (uniq y).mp ⟨⟨a,b⟩,c⟩,e,hy.1 ▸ hy.2,ek,el,
    side el (fun y a b c => (uniq y).mp ⟨⟨a,b⟩,c⟩),side ek (fun y a b c => (uniq y).mp ⟨⟨a,c⟩,b⟩)⟩
omit [Lin α Λ] [Nonempty α] in
theorem last {G : Finset α} {k : Λ} (b : Big 2 G k) {p a : α} (pa : p ≠ a) : ∃ c, (c ∈ G ∧ c ∈ k) ∧ c ≠ p ∧ c ≠ a := by
  obtain ⟨c,hc,h⟩ := exists_mem_notMem_of_card_lt_card (s := {p,a}) (t := tr G k)
    (by rw [b,card_pair pa]; decide)
  simp only [mem_insert,mem_singleton,not_or] at h
  exact ⟨c,mem_tr.mp hc,h⟩
theorem claim3 {A : Finset α} {m k l : Λ} (h : GN Λ 3 A) (b : Big 3 A m) (kl : k ≠ l)
    (bk : Big 2 (off A m) k) (bl : Big 2 (off A m) l) (mk : ∀ y ∈ A, y ∈ m → y ∉ k)
    (ml : ∀ y ∈ A, y ∈ m → y ∉ l) : False := by
  have hG := h.remove b
  obtain ⟨o,oG,ok,ol,-,e,oe,ek,el,⟨a,aG,ak,al,ae⟩,d,dG,dl,dk,de⟩ := third_side hG kl bk bl
  obtain ⟨p,pG,pk,pl⟩ := hG.meet kl.symm bk bl
  have pa : p ≠ a := fun e => al (e ▸ pl)
  have pd : p ≠ d := fun e => dk (e ▸ pk)
  obtain ⟨a',⟨aG',ak'⟩,ap',aa⟩ := last bk pa
  obtain ⟨d',⟨dG',dl'⟩,dp',dd⟩ := last bl pd
  have ad : a ≠ d' := fun e => al (e ▸ dl')
  have da : a' ≠ d := fun e => dk (e ▸ ak')
  have ad' : a' ≠ d' := fun e => kl (Lin.eq ap' ak' pk (e ▸ dl') pl)
  have F (x) (hx : x ∈ tr A m) : ∃ S : Finset Λ, Cov 3 A x S ∧ ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      (∀ s ∈ S, s = u ∨ s = v ∨ s = w) ∧ p ∈ w ∧ a ∈ u ∧ a' ∈ v ∧ u ≠ v ∧
      (d ∈ u ∧ d' ∈ v ∨ d' ∈ u ∧ d ∈ v ∧ o ∈ w) := by
    obtain ⟨xa,xm⟩ := mem_tr.mp hx
    obtain ⟨S,c⟩ := h.2 x xa
    obtain ⟨S3,g,-,hg⟩ := c.reps b hx
    have no (i : Λ) (hi : ∀ y ∈ A, y ∈ m → y ∉ i) : i ∉ S := fun e => by
      obtain ⟨g1,g2⟩ := hg i e
      have := mem_tr.mp (mem_of_mem_erase g1)
      exact hi _ this.1 this.2 g2
    have kS := no k mk
    have lS := no l ml
    have hit (y) (hy : y ∈ off A m) : ∃ s ∈ S, y ∈ s :=
      c.hit y (mem_off.mp hy).1 (fun e => (mem_off.mp hy).2 (e ▸ xm))
    obtain ⟨u,us,au⟩ := hit a aG
    obtain ⟨v,vs,av⟩ := hit a' aG'
    obtain ⟨w,ws,pw⟩ := hit p pG
    have uv : u ≠ v := fun e => sep kS us aa.symm ak ak' au (e ▸ av)
    have uw : u ≠ w := fun e => sep kS us pa.symm ak pk au (e ▸ pw)
    have vw : v ≠ w := fun e => sep kS vs ap' ak' pk av (e ▸ pw)
    have eS := eq_of_subset_of_card_le (show ({u,v,w} : Finset Λ) ⊆ S by
      simp [insert_subset_iff,us,vs,ws])
      (by rw [card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩]; exact c.size)
    have three (s) (hs : s ∈ S) : s = u ∨ s = v ∨ s = w := by simpa [← eS] using hs
    have two (y) (hy : y ∈ off A m) (yl : y ∈ l) (yp : y ≠ p) : y ∈ u ∨ y ∈ v := by
      obtain ⟨s,hs,ys⟩ := hit y hy
      rcases three s hs with rfl | rfl | rfl
      · exact Or.inl ys
      · exact Or.inr ys
      · exact (sep lS ws yp.symm pl yl pw ys).elim
    refine ⟨S,c,u,us,v,vs,w,ws,three,pw,au,av,uv,?_⟩
    rcases two d dG dl pd.symm with h1 | h1 <;> rcases two d' dG' dl' dp' with h2 | h2
    · exact (sep lS us dd.symm dl dl' h1 h2).elim
    · exact Or.inl ⟨h1,h2⟩
    · refine Or.inr ⟨h2,h1,?_⟩
      obtain ⟨s,hs,os⟩ := hit o oG
      rcases three s hs with rfl | rfl | rfl
      · have := Lin.eq (show o ≠ a from fun e => ok (e ▸ ak)) os au oe ae
        exact (sep lS us dd dl' dl h2 (this ▸ de)).elim
      · have := Lin.eq (show o ≠ d from fun e => ol (e ▸ dl)) os h1 oe de
        exact (sep kS vs aa ak' ak av (this ▸ ae)).elim
      · exact os
    · exact (sep lS vs dd.symm dl dl' h1 h2).elim
  have uni {x y : α} (hx : x ∈ tr A m) (hy : y ∈ tr A m) (ne : x ≠ y)
      (nx : ∀ S : Finset Λ, Cov 3 A x S → ∀ u ∈ S, ∀ v ∈ S, a ∈ u → d ∈ u → a' ∈ v → d' ∈ v → False)
      (ny : ∀ S : Finset Λ, Cov 3 A y S → ∀ u ∈ S, ∀ v ∈ S, a ∈ u → d ∈ u → a' ∈ v → d' ∈ v → False) :
      False := by
    obtain ⟨S,c,u,us,v,vs,w,ws,all,pw,au,av,-,h1⟩ := F x hx
    obtain ⟨T,c',u',us',v',vs',w',ws',-,pw',au',av',-,h2⟩ := F y hy
    obtain ⟨d1,d2,ow⟩ := h1.resolve_left fun h => nx S c u us v vs au h.1 av h.2
    obtain ⟨d1',d2',ow'⟩ := h2.resolve_left fun h => ny T c' u' us' v' vs' au' h.1 av' h.2
    obtain rfl := Lin.eq ad au d1 au' d1'
    obtain rfl := Lin.eq da av d2 av' d2'
    obtain rfl := Lin.eq (show p ≠ o from fun e => ok (e ▸ pk)) pw ow pw' ow'
    refine c.ne_cov c' (mem_tr.mp hy).1 ne.symm fun s hs => ?_
    rcases all s hs with rfl | rfl | rfl <;> assumption
  by_cases pl : ∃ x ∈ tr A m, ∃ S : Finset Λ, Cov 3 A x S ∧ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ a ∈ u ∧ d ∈ u ∧
      a' ∈ v ∧ d' ∈ v
  · obtain ⟨x,hx,S,c,u,us,v,vs,uv,au,du,av,dv⟩ := pl
    obtain ⟨-,g,inj,hg⟩ := c.reps b hx
    refine uni (mem_of_mem_erase (hg u us).1) (mem_of_mem_erase (hg v vs).1)
      (fun e => uv (inj us vs e)) (fun T c' s hs t _ as ds _ _ => ?_)
      (fun T c' s _ t ht _ _ at' dt => ?_)
    · exact c'.away s hs (Lin.eq (show a ≠ d from fun e => al (e ▸ dl)) au du as ds ▸ (hg u us).2)
    · exact c'.away t ht (Lin.eq ad' av dv at' dt ▸ (hg v vs).2)
  · push Not at pl
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (tr A m).card by rw [b]; decide)
    have key (x) (hx : x ∈ tr A m) (S : Finset Λ) (c : Cov 3 A x S) (u) (us : u ∈ S) (v) (vs : v ∈ S)
        (h1 : a ∈ u) (h2 : d ∈ u) (h3 : a' ∈ v) (h4 : d' ∈ v) : False :=
      pl x hx S c u us v vs (fun e => (by
        obtain ⟨-,g,-,hg⟩ := c.reps b hx
        have h5 := Lin.eq aa.symm ak ak' h1 (e ▸ h3)
        have := mem_tr.mp (mem_of_mem_erase (hg u us).1)
        exact mk _ this.1 this.2 (h5 ▸ (hg u us).2))) h1 h2 h3 h4
    exact uni hx hy ne (key x hx) (key y hy)
omit [Lin α Λ] [Nonempty α] in
theorem cov_sum {n : ℕ} {A : Finset α} {x : α} {S : Finset Λ} (c : Cov n A x S) :
    A.card ≤ 1 + ∑ l ∈ S, (tr A l).card := by
  have sub : A ⊆ {x} ∪ S.biUnion (tr A) := fun y hy => by
    by_cases e : y = x
    · simp [e]
    · obtain ⟨l,hl,yl⟩ := c.hit y hy e
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_tr.mpr ⟨hy,yl⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_singleton x).le card_biUnion_le))
omit [Nonempty α] in
theorem two_users {n : ℕ} {A : Finset α} {x y : α} {S T : Finset Λ} (c : Cov n A x S)
    (d : Cov n A y T) : A.card ≤ 2 + ((S ∩ T).biUnion (tr A)).card + (S \ T).card * (T \ S).card := by
  have sub : A ⊆ ({x,y} ∪ (S ∩ T).biUnion (tr A)) ∪
      ((S \ T) ×ˢ (T \ S)).biUnion (fun p => tr A p.1 ∩ tr A p.2) := fun z hz => by
    simp only [mem_union,mem_insert,mem_singleton,mem_biUnion]
    by_cases zx : z = x
    · tauto
    by_cases zy : z = y
    · tauto
    obtain ⟨l,ls,zl⟩ := c.hit z hz zx
    obtain ⟨m,ms,zm⟩ := d.hit z hz zy
    by_cases lt : l ∈ T
    · exact Or.inl (Or.inr ⟨l,mem_inter.mpr ⟨ls,lt⟩,mem_tr.mpr ⟨hz,zl⟩⟩)
    by_cases ms' : m ∈ S
    · exact Or.inl (Or.inr ⟨m,mem_inter.mpr ⟨ms',ms⟩,mem_tr.mpr ⟨hz,zm⟩⟩)
    exact Or.inr ⟨(l,m),mem_product.mpr ⟨mem_sdiff.mpr ⟨ls,lt⟩,mem_sdiff.mpr ⟨ms,ms'⟩⟩,
      mem_inter.mpr ⟨mem_tr.mpr ⟨hz,zl⟩,mem_tr.mpr ⟨hz,zm⟩⟩⟩
  have g := card_biUnion_le_card_mul ((S \ T) ×ˢ (T \ S)) (fun p => tr A p.1 ∩ tr A p.2) 1
    (fun p hp => card_le_one.mpr fun a ha b hb => by
      by_contra ne
      simp only [mem_inter,mem_tr] at ha hb
      obtain ⟨h1,h2⟩ := mem_product.mp hp
      exact (mem_sdiff.mp h1).2 (Lin.eq ne ha.1.2 hb.1.2 ha.2.2 hb.2.2 ▸ (mem_sdiff.mp h2).1))
  rw [card_product,mul_one] at g
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right card_le_two _)) g))
omit [Nonempty α] in
theorem pair_count (A : Finset α) (F : Finset Λ) :
    ∑ l ∈ F, ((tr A l).card * (tr A l).card - (tr A l).card) ≤ A.card * A.card - A.card := by
  simp_rw [← offDiag_card]
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun l _ => offDiag_mono (filter_subset _ _))
  · intro l _ m _ ne
    refine disjoint_left.mpr fun p hp hq => ?_
    simp only [mem_offDiag,mem_tr] at hp hq
    exact ne (Lin.eq hp.2.2 hp.1.2 hp.2.1.2 hq.1.2 hq.2.1.2)
omit [Lin α Λ] [Nonempty α] in
theorem Cov.share {n : ℕ} {A : Finset α} {x y : α} {S T : Finset Λ} (c : Cov n A x S)
    (d : Cov n A y T) (hy : y ∈ A) (ne : y ≠ x) : (S ∩ T).card < S.card ∧
      (S \ T).card = S.card - (S ∩ T).card ∧ (T \ S).card = T.card - (S ∩ T).card := by
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm] at h2
  have := card_pos.mpr (sdiff_nonempty.mpr (c.ne_cov d hy ne))
  omega
theorem three_max {A : Finset α} (h : GN Λ 3 A) : ∃ l : Λ, Big 3 A l := by
  by_contra! no
  have cap (l : Λ) : (tr A l).card ≤ 3 := by
    have := h.le l
    have : (tr A l).card ≠ 4 := no l
    omega
  have hA : A.card = 10 := h.1
  choose! S hS using h.2
  have full (x) (hx : x ∈ A) : (S x).card = 3 ∧ ∀ l ∈ S x, (tr A l).card = 3 := by
    have c := hS x hx
    have s := cov_sum c
    have cs := c.size
    have u := sum_le_card_nsmul (S x) _ 3 (fun l _ => cap l)
    simp only [smul_eq_mul] at u
    refine ⟨by omega,fun l hl => ?_⟩
    rw [← add_sum_erase _ _ hl] at s
    have u := sum_le_card_nsmul ((S x).erase l) _ 3 (fun l _ => cap l)
    simp only [smul_eq_mul] at u
    rw [card_erase_of_mem hl] at u
    have := cap l
    omega
  have dis : (↑A : Set α).PairwiseDisjoint S := by
    intro x hx y hy ne
    have t := two_users (hS x hx) (hS y hy)
    obtain ⟨s1,s2,s3⟩ := (hS x hx).share (hS y hy) hy ne.symm
    have u := card_biUnion_le_card_mul (S x ∩ S y) (tr A) 3 (fun l _ => cap l)
    rw [s2,s3,(full x hx).1,(full y hy).1,hA] at t
    rw [(full x hx).1] at s1
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    generalize (S x ∩ S y).card = i at *
    interval_cases i <;> omega
  have p := pair_count A (A.biUnion S)
  rw [sum_congr rfl (fun l hl => by
    obtain ⟨x,hx,hl⟩ := mem_biUnion.mp hl
    rw [(full x hx).2 l hl]),sum_const,card_biUnion dis,
    sum_congr rfl (fun x hx => (full x hx).1),sum_const,hA] at p
  norm_num at p
theorem three_three {A : Finset α} (h : GN Λ 3 A) : Three Λ 3 A := by
  obtain ⟨m,b⟩ := three_max h
  exact three_step h b (two_three (h.remove b)) fun _ _ _ kl _ _ bk bl _ => claim3 h b kl bk bl
end OMA.S_g_gasca_maeztu_7.Small
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
namespace Small
def RLine := {s : Set Point // ∃ u : Equation, proper u ∧ s = {p | through u p}}
instance : Membership Point RLine := ⟨fun l p => p ∈ l.1⟩
def RLine.mk' (u : Equation) (g : proper u) : RLine := ⟨{p | through u p},u,g,rfl⟩
theorem RLine.out (l : RLine) : ∃ u, proper u ∧ ∀ p : Point, p ∈ l ↔ through u p := by
  obtain ⟨s,u,g,rfl⟩ := l
  exact ⟨u,g,fun _ => Iff.rfl⟩
instance : Lin Point RLine where
  eq {p q l m} ne pl ql pm qm := by
    obtain ⟨u,gu,hu⟩ := l.out
    obtain ⟨v,gv,hv⟩ := m.out
    refine Subtype.ext (Set.ext fun z => ⟨fun hz => (hv z).mpr ?_,fun hz => (hu z).mpr ?_⟩)
    · exact through_of_shared gu ne ((hu p).mp pl) ((hu q).mp ql) ((hv p).mp pm) ((hv q).mp qm)
        ((hu z).mp hz)
    · exact through_of_shared gv ne ((hv p).mp pm) ((hv q).mp qm) ((hu p).mp pl) ((hu q).mp ql)
        ((hv z).mp hz)
theorem of_gc {n : ℕ} {A : Finset Point} (h : IsGC n A) : GN RLine n A := by
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨L,good,cov⟩ := h.2 x hx
  refine ⟨univ.image fun i => RLine.mk' (L i) (good i),card_image_le.trans (by simp),
    fun l hl => ?_,fun y hy ne => ?_⟩
  · obtain ⟨i,-,rfl⟩ := mem_image.mp hl
    exact fun e => (cov x hx).mp ⟨i,e⟩ rfl
  · obtain ⟨i,hi⟩ := (cov y hy).mpr ne
    exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩
theorem line_tr {A S : Finset Point} : IsLine A S ↔ ∃ l : RLine, S = tr A l := by
  constructor
  · rintro ⟨u,g,rfl⟩
    exact ⟨RLine.mk' u g,filter_congr fun _ _ => Iff.rfl⟩
  · rintro ⟨l,rfl⟩
    obtain ⟨u,g,hu⟩ := l.out
    exact ⟨u,g,filter_congr fun p _ => hu p⟩
theorem tr_ne {A : Finset Point} {l m : RLine} (hl : 1 < (tr A l).card) (ne : l ≠ m) :
    tr A l ≠ tr A m := fun e => by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp hl
  exact ne (Lin.eq pq (mem_tr.mp hp).2 (mem_tr.mp hq).2 (mem_tr.mp (e ▸ hp)).2 (mem_tr.mp (e ▸ hq)).2)
theorem three_lines {n : ℕ} (hn : 0 < n) {A : Finset Point} (h : Three RLine n A) :
    ∃ F : Finset (Finset Point), F.card = 3 ∧ ∀ L ∈ F, IsLine A L ∧ L.card = n+1 := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := h
  have big {l : RLine} (h : Big n A l) : 1 < (tr A l).card := by rw [h]; omega
  refine ⟨{tr A a,tr A b,tr A c},card_eq_three.mpr ⟨_,_,_,tr_ne (big ha) ab,tr_ne (big ha) ac,
    tr_ne (big hb) bc,rfl⟩,fun L hL => ?_⟩
  simp only [mem_insert,mem_singleton] at hL
  rcases hL with rfl | rfl | rfl
  · exact ⟨line_tr.mpr ⟨a,rfl⟩,ha⟩
  · exact ⟨line_tr.mpr ⟨b,rfl⟩,hb⟩
  · exact ⟨line_tr.mpr ⟨c,rfl⟩,hc⟩
end Small
theorem gc3_three_maximal {A : Finset Point} (h : IsGC 3 A) :
    ∃ F : Finset (Finset Point), F.card = 3 ∧ ∀ L ∈ F, IsLine A L ∧ L.card = 4 :=
  Small.three_lines (by decide) (Small.three_three (Small.of_gc h))
end OMA.S_g_gasca_maeztu_7
end
end

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset
open scoped Classical
variable {X a b c d Z M N : Finset Point}

theorem Frame.res_gc (g : Frame X a b c d Z) : IsGC 3 Z := by
  refine ⟨g.ten, fun z hz => ?_⟩
  obtain ⟨q,nq,off⟩ := g.basis hz
  obtain ⟨A,B,C,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,⟨w,hw,rfl⟩,h⟩ := g.split_cubic hz q nq off
  refine ⟨![u,v,w], ?_, fun y hy => ?_⟩
  · change ∀ i : Fin 3, proper (![u,v,w] i)
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have eq := h y (sub hy)
  simp only [mem_union,lineSet,mem_filter,sub hy,true_and] at eq
  have hit : valAt y q.val = 0 ↔ y ≠ z := ⟨fun e yz => nq (yz ▸ e),off y hy⟩
  rw [← hit,eq]
  change (∃ i : Fin 3, through (![u,v,w] i) y) ↔ _
  simp only [Fin.exists_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.exists_fin_zero]
  tauto

theorem Frame.extendLine (g : Frame X a b c d Z) (l : IsLine Z M) :
    ∃ L, IsLine X L ∧ Z ∩ L = M := by
  obtain ⟨u,ok,rfl⟩ := l
  refine ⟨lineSet X u,⟨u,ok,rfl⟩,?_⟩
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  ext p
  simp only [lineSet,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩

theorem Frame.triad (g : Frame X a b c d Z) :
    ∃ M N R : Finset Point, IsLine X M ∧ IsLine X N ∧ IsLine X R ∧
      M ≠ N ∧ M ≠ R ∧ N ≠ R ∧ (Z ∩ M).card = 4 ∧ (Z ∩ N).card = 4 ∧ (Z ∩ R).card = 4 := by
  obtain ⟨F,sz,all⟩ := gc3_three_maximal g.res_gc
  obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  obtain ⟨la,ca⟩ := all A (by simp)
  obtain ⟨lb,cb⟩ := all B (by simp)
  obtain ⟨lc,cc⟩ := all C (by simp)
  obtain ⟨M,lm,ma⟩ := g.extendLine la
  obtain ⟨N,ln,nb⟩ := g.extendLine lb
  obtain ⟨R,lr,rc⟩ := g.extendLine lc
  refine ⟨M,N,R,lm,ln,lr,?_,?_,?_,by rw [ma,ca],by rw [nb,cb],by rw [rc,cc]⟩
  · rintro rfl; exact ab (ma.symm.trans nb)
  · rintro rfl; exact ac (ma.symm.trans rc)
  · rintro rfl; exact bc (nb.symm.trans rc)

theorem Frame.cross (g : Frame X a b c d Z) (lm : IsLine X M) (ln : IsLine X N)
    (mn : M ≠ N) (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4) :
    (Z ∩ M ∩ N).Nonempty := by
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have restr {L} (h : IsLine X L) : IsLine Z (Z ∩ L) := by
    obtain ⟨u,ok,rfl⟩ := h
    refine ⟨u,ok,?_⟩
    ext p
    simp only [lineSet,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  obtain ⟨l,el⟩ := Small.line_tr.mp (restr lm)
  obtain ⟨m,em⟩ := Small.line_tr.mp (restr ln)
  have ne : m ≠ l := by
    rintro rfl
    have h : Z ∩ M ⊆ M ∩ N := subset_inter inter_subset_right ((el.trans em.symm).subset.trans inter_subset_right)
    have := (card_le_card h).trans (lm.overlap ln mn)
    omega
  obtain ⟨p,hp,pl,pm⟩ := (Small.of_gc g.res_gc).meet ne (by rw [Small.Big,← el,sm]) (by rw [Small.Big,← em,sn])
  refine ⟨p,mem_inter.mpr ⟨?_,?_⟩⟩
  · rw [el];exact Small.mem_tr.mpr ⟨hp,pl⟩
  · exact (mem_inter.mp (show p ∈ Z ∩ N by rw [em];exact Small.mem_tr.mpr ⟨hp,pm⟩)).2
end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N : Finset Point} {S : Point → Finset (Finset Point)}
  {x y p r s : Point}

variable {z : Point} {T : Finset (Finset Point)}

variable {e : Finset Point}
structure TightAt (X Z c d : Finset Point) (S : Point → Finset (Finset Point))
    (T : Finset (Finset Point)) (z : Point) : Prop where
  hz : z ∈ Z
  slots : ∀ L ∈ T, IsLine X L ∧ z ∈ L ∧ (c ∩ L).card = 1 ∧ (d ∩ L).card = 1 ∧
      L.card = 4 + (Z ∩ L).card
  cov : ∀ x ∈ c ∪ d, ∃ L ∈ T, L ∈ S x
  price : (∑ L ∈ T, (Z ∩ L).card) = 5

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {A : Finset Point} {T : Finset (Finset Point)} {t : Point}
theorem lift_double {B : Finset Point} {F : Curve} {n : ℕ}
    (line : IsLine A a) (sub : B ⊆ a)
    (deg : F.totalDegree ≤ n+1) (sz : n+1 < B.card) (zero : ∀ y ∈ B, valAt y F = 0) :
    ∃ G : Curve, G.totalDegree ≤ n ∧ (Doubled t G → Doubled t F) ∧
      (t ∈ a → valAt t G = 0 → Doubled t F) ∧
      ∀ y ∈ A, y ∉ a → (valAt y G = 0 ↔ valAt y F = 0) := by
  obtain ⟨u,hu,rfl⟩ := line
  obtain ⟨G,rfl⟩ := line_dvd_zeros hu deg sz (fun y hy => (mem_filter.mp (sub hy)).2) zero
  refine ⟨G,?_,fun d => d.mul _,fun ht => double_product
    ((form_through u t).mpr (mem_filter.mp ht).2),?_⟩
  · by_cases z : G = 0
    · simp [z]
    rw [totalDegree_mul_of_isDomain (form_ne_zero hu) z,form_deg hu] at deg
    omega
  intro y hy hn
  have nz : valAt y (form u) ≠ 0 :=
    fun h => hn (mem_filter.mpr ⟨hy,(form_through u y).mp h⟩)
  rw [map_mul,mul_eq_zero,or_iff_right nz]

/-- A cubic vanishing on two crossing four-point lines within the residual set
has a double zero at their common residual node. -/
theorem crossed_cubic {F : Curve}
    (lm : IsLine X M) (ln : IsLine X N) (mn : M ≠ N)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4)
    (tm : t ∈ M) (tn : t ∈ N)
    (deg : F.totalDegree ≤ 3)
    (vm : ∀ y ∈ Z ∩ M, valAt y F = 0)
    (vn : ∀ y ∈ Z ∩ N, valAt y F = 0) :
    Doubled t F := by
  obtain ⟨G,dg,_,back,iff⟩ := lift_double (n := 2) (t := t) lm
    inter_subset_right deg (by omega) vm
  have many : 2 < ((Z ∩ N) \ M).card := by
    have s := card_sdiff_add_card_inter (Z ∩ N) M
    have w := (card_le_card (show Z ∩ N ∩ M ⊆ N ∩ M from
      inter_subset_inter inter_subset_right (Subset.refl _))).trans (ln.overlap lm mn.symm)
    omega
  have zero : ∀ y ∈ (Z ∩ N) \ M, valAt y G = 0 := by
    intro y hy
    obtain ⟨yn,ym⟩ := mem_sdiff.mp hy
    exact (iff y (ln.sub (mem_inter.mp yn).2) ym).mpr (vn y yn)
  exact back tm ((peel (n := 1) ln (sdiff_subset.trans inter_subset_right) dg many zero).1 t tn)

/-- A normalised product with a simple hit at t has derivative proportional
to the equation of that hit. -/
def SingleAt (T : Finset (Finset Point)) (t : Point) (K : Finset Point) : Prop :=
  K ∈ T ∧ t ∈ K ∧ ∀ L ∈ T, t ∈ L → L = K

theorem simple_sample (cover : IsCover A x T) (ha : IsLine A a) (sa : a.card = 7)
    (xa : x ∉ a) (na : a ∉ T) (ls : L ∈ T) (pa : p ∈ a) (pl : p ∈ L) (tx : t ∈ A)
    (off : t ∉ L) (one : SingleAt T t K) :
    ∃ F : Curve, F.totalDegree ≤ 6 ∧ valAt p F = 1 ∧
    (∀ z ∈ a, z ≠ p → valAt z F = 0) ∧
    (∀ z ∈ A, valAt z F = 0 ↔ z ∈ (T.erase L).biUnion id) ∧
    ∃ u : Equation, K = lineSet A u ∧ ∃ r : ℝ, r ≠ 0 ∧
      valAt t (pderiv 0 F) = u.1*r ∧ valAt t (pderiv 1 F) = u.2.1*r := by
  obtain ⟨_,_,_,ua⟩ := unique_hit cover ha sa xa na ls
  have line := cover.2.1 L ls
  obtain ⟨u,hu⟩ := eqs_exist A
  have lines : ∀ t ∈ T.erase L, IsLine A t := fun t ht => cover.2.1 t (mem_of_mem_erase ht)
  let P := lp u (T.erase L)
  have nz : valAt p P ≠ 0 := fun z => (ua p pa).mpr pl ((hu.zero lines (ha.sub pa)).mp z)
  let F := C (valAt p P)⁻¹ * P
  have test (z) (hz : z ∈ A) : valAt z F = 0 ↔ z ∈ (T.erase L).biUnion id := by
    simp only [F,map_mul,valAt,aeval_C]
    change (valAt p P)⁻¹ * valAt z P = 0 ↔ _
    rw [mul_eq_zero,or_iff_right (inv_ne_zero nz)]
    exact hu.zero lines hz
  refine ⟨F,?_,?_,?_,test,u K,(hu _ (cover.2.1 K one.1)).2,?_⟩
  · have dp : P.totalDegree = 6 := by
      unfold P lp
      rw [partner_product (fun t ht => (hu t (lines t ht)).1),card_erase_of_mem ls,cover.1]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,dp])
  · simp only [F,map_mul,valAt,aeval_C]
    exact inv_mul_cancel₀ nz
  · intro z za zp
    apply (test z (ha.sub za)).mpr
    by_contra zn
    exact zp (card_le_one.mp (ha.overlap line (fun eq => na (eq.symm ▸ ls)))
      z (mem_inter.mpr ⟨za,(ua z za).mp zn⟩) p (mem_inter.mpr ⟨pa,pl⟩))
  have kin : K ∈ T.erase L := mem_erase.mpr ⟨fun e => off (e ▸ one.2.1),one.1⟩
  let D := C (valAt p P)⁻¹ * lp u ((T.erase L).erase K)
  have did : F = form (u K) * D := by
    change C (valAt p P)⁻¹ * lp u (T.erase L) = _
    rw [show lp u (T.erase L) = form (u K) * lp u ((T.erase L).erase K) from
      (mul_prod_erase _ _ kin).symm]
    unfold D
    ring
  have nzD : valAt t D ≠ 0 := by
    simp only [D,map_mul]
    apply mul_ne_zero
    · simpa [valAt] using inv_ne_zero nz
    intro bad
    obtain ⟨H,hH,h⟩ := mem_biUnion.mp ((hu.zero (fun k hk => lines k (mem_of_mem_erase hk)) tx).mp bad)
    exact (mem_erase.mp hH).1 (one.2.2 H (mem_of_mem_erase (mem_of_mem_erase hH)) h)
  have z : valAt t (form (u K)) = 0 := (hu.mem (cover.2.1 _ one.1) tx).mpr one.2.1
  refine ⟨_,nzD,?_,?_⟩
  · rw [did,pderiv_mul,map_add,map_mul,map_mul _ (form (u K)),z,zero_mul,add_zero]
    simp [form,valAt]
  rw [did,pderiv_mul,map_add,map_mul,map_mul _ (form (u K)),z,zero_mul,add_zero]
  simp [form,valAt]

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}

/-- Two simple products with the same first-order data have the same
factor through the point. -/
theorem same_direction_at {P Q : Curve} {u v : Equation}
    {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (px : valAt t (pderiv 0 P) = u.1*r) (py : valAt t (pderiv 1 P) = u.2.1*r)
    (qx : valAt t (pderiv 0 Q) = v.1*s) (qy : valAt t (pderiv 1 Q) = v.2.1*s)
    (tu : through u t) (tv : through v t) (jet : Doubled t (P-Q)) :
    lineSet X u = lineSet X v := by
  have eq (i) := jet.2 i
  have e : u.1*r = v.1*s := by simpa [px,qx,sub_eq_zero] using eq 0
  have h : u.2.1*r = v.2.1*s := by simpa [py,qy,sub_eq_zero] using eq 1
  unfold through at tu tv
  ext z
  simp only [lineSet,mem_filter,through]
  apply and_congr_right
  intro _
  have w : (u.1*z.1+u.2.1*z.2+u.2.2)*r = (v.1*z.1+v.2.1*z.2+v.2.2)*s := by
    linear_combination r * tu - s * tv + (z.1-t.1) * e + (z.2-t.2) * h
  rw [← mul_eq_zero_iff_right hr,w,mul_eq_zero_iff_right hs]

theorem Frame.force_common (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (xc : x ∈ c) (yc : y ∈ c)
    (fx : f ∈ S x) (fy : f ∈ S y)
    (lm : IsLine X M) (ln : IsLine X N) (mn : M ≠ N)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4)
    (away : Disjoint (Z ∩ f) (M ∪ N)) (tz : t ∈ Z) (tm : t ∈ M) (tn : t ∈ N)
    (sx : SingleAt (S x) t K) (sy : SingleAt (S y) t L) : K = L := by
  obtain ⟨_,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨_,ya,yb,_,_⟩ := g.outside yc
  obtain ⟨cv,na,nb,nd⟩ := v _ xc
  obtain ⟨cw,ma,_⟩ := v _ yc
  obtain ⟨p,pa,pf,_⟩ := unique_hit cv g.la g.na xa na fx
  have tf : t ∉ f := fun h => disjoint_left.mp away (mem_inter.mpr ⟨tz,h⟩) (mem_union_left _ tm)
  have tx := lm.sub tm
  obtain ⟨P,dp,p1,ap,pp,u,ku,r,hr,px,py⟩ := simple_sample cv g.la g.na xa na fx pa pf tx tf sx
  obtain ⟨Q,dq,q1,aq,qq,w,lw,s,hs,qx,qy⟩ := simple_sample cw g.la g.na ya ma fy pa pf tx tf sy
  have tu := (mem_filter.mp (ku ▸ sx.2.1 : t ∈ lineSet X u)).2
  have tw := (mem_filter.mp (lw ▸ sy.2.1 : t ∈ lineSet X w)).2
  rw [ku,lw]
  refine same_direction_at hr hs px py qx qy tu tw ?_
  have za (z) (hz : z ∈ a) : valAt z (P-Q) = 0 := by
    rw [map_sub,sub_eq_zero]
    by_cases e : z = p
    · rw [e,p1,q1]
    rw [ap _ hz e,aq _ hz e]
  have vz (u) (uX : u ∈ X) (ue : u ∉ f) (ux : u ≠ x) (uy : u ≠ y) :
      valAt u (P-Q) = 0 := by
    rw [map_sub,(pp u uX).mpr ((erased cv uX ue).mpr ux),
      (qq u uX).mpr ((erased cw uX ue).mpr uy),sub_self]
  obtain ⟨A,da,ja,_,va⟩ := lift_double (n := 5) (t := t) g.la (Subset.refl _)
    ((totalDegree_sub P Q).trans (max_le dp dq)) (by rw [g.na];decide) za
  have szb : 5 < (b \ f).card := by
    have w1 := g.lb.overlap (cv.2.1 _ fx) (fun h => nb (h.symm ▸ fx))
    have := card_sdiff_add_card_inter b f
    have := g.nb
    omega
  have zb (z) (hz : z ∈ b \ f) : valAt z A = 0 := by
    obtain ⟨zb,zf⟩ := mem_sdiff.mp hz
    exact (va _ (g.lb.sub zb) (disjoint_right.mp g.ab zb)).mpr
      (vz _ (g.lb.sub zb) zf (fun eq => xb (eq ▸ zb)) (fun eq => yb (eq ▸ zb)))
  obtain ⟨B,db,jb,_,vb⟩ := lift_double (n := 4) (t := t) g.lb sdiff_subset da szb zb
  have szd : 4 < (d \ f).card := by
    have w1 := g.ld.overlap (cv.2.1 _ fx) (fun h => nd (h.symm ▸ fx))
    have := card_sdiff_add_card_inter d f
    have := g.nd
    omega
  have zd (z) (hz : z ∈ d \ f) : valAt z B = 0 := by
    obtain ⟨zd,zf⟩ := mem_sdiff.mp hz
    obtain ⟨zx,az,bz,cz,_⟩ := g.swap.outside zd
    rw [vb _ zx bz,va _ zx az]
    exact vz _ zx zf (fun eq => cz (eq.symm ▸ xc)) (fun eq => cz (eq.symm ▸ yc))
  obtain ⟨D,dd,jd,_,vd⟩ := lift_double (n := 3) (t := t) g.ld sdiff_subset db szd zd
  have zz (z) (hz : z ∈ Z) (hh : z ∈ M ∪ N) : valAt z D = 0 := by
    have zf : z ∉ f := fun h => disjoint_left.mp away (mem_inter.mpr ⟨hz,h⟩) hh
    have zx : z ≠ x := fun eq => (g.outside xc).2.2.2.2 (eq ▸ hz)
    have zy : z ≠ y := fun eq => (g.outside yc).2.2.2.2 (eq ▸ hz)
    rw [g.residual] at hz
    obtain ⟨zX,zo⟩ := mem_sdiff.mp hz
    simp only [mem_union,not_or] at zo
    rw [vd _ zX zo.2.2,vb _ zX zo.1.2,va _ zX zo.1.1]
    exact vz _ zX zf zx zy
  exact ja (jb (jd (crossed_cubic lm ln mn sm sn tm tn dd
    (fun _ h => zz _ (mem_inter.mp h).1 (mem_union_left _ (mem_inter.mp h).2))
    (fun _ h => zz _ (mem_inter.mp h).1 (mem_union_right _ (mem_inter.mp h).2)))))

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}

/-- A nonzero quadratic on the cubic interpolation set needs at least three
nonzero values. -/
theorem Frame.no_eight (g : Frame X a b c d Z)
    (Q : Curve) (dq : Q.totalDegree ≤ 2) (nq : Q ≠ 0)
    (T : Finset Point) (small : T.card ≤ 2)
    (van : ∀ y ∈ Z, y ∉ T → valAt y Q = 0) : False := by
  have ni : ¬ Function.Injective (samples T 1) := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Fintype.card_coe,dim_space] at this
    omega
  rw [injective_iff_map_eq_zero] at ni
  push Not at ni
  obtain ⟨P,zp,np⟩ := ni
  let F : DSpace 3 := ⟨P.val * Q,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul ..).trans (Nat.add_le_add (deg_mem P) dq))⟩
  have zero : samples Z 3 F = 0 := by
    funext y
    change valAt y.val (P.val * Q) = 0
    rw [map_mul,mul_eq_zero]
    by_cases hy : y.val ∈ T
    · exact Or.inl (congrFun zp ⟨_,hy⟩)
    exact Or.inr (van _ y.property hy)
  have eq : F = 0 := g.unique (zero.trans (map_zero _).symm)
  exact np (Subtype.ext ((mul_eq_zero.mp (show P.val * Q = 0 from
    congrArg Subtype.val eq)).resolve_right nq))

def Light (Z c : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ x ∈ c, ∀ K ∈ S x, (Z ∩ K).card ≤ 2

def Once (Z c : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ x ∈ c, ∀ t ∈ Z, ∃ K, SingleAt (S x) t K

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

/-- The set of distinct factors through z used on either six-node row. -/
def rays (c d : Finset Point) (S : Point → Finset (Finset Point)) (z : Point) :=
  ((c ∪ d).biUnion S).filter fun L => z ∈ L

def weight (c d Z : Finset Point) (S : Point → Finset (Finset Point)) (z : Point) :=
  ∑ L ∈ rays c d S z, (Z ∩ L).card

def SharedSmall (c d Z : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ L, (Z ∩ L).card = 2 → (Users d S L).Nonempty → (Users c S L).card ≤ 2

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {X a b c d Z e f L K A : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z r : Point} {T F : Point → Finset Cell}

def SharedShape (c d Z : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ L, (Users c S L).Nonempty → (Users d S L).Nonempty →
    (c ∩ L).card = 1 ∧ (d ∩ L).card = 1 ∧ L.card = 4 + (Z ∩ L).card

theorem Frame.marks (g : Frame X a b c d Z) (grid : Grid X a b T)
    (mat : Matches X a b c d F T) (lab : Labelled c d T F) :
    SharedShape c d Z (fun x => (F x).image (cells X a b T)) := by
  intro L uc ud
  obtain ⟨x,hx⟩ := uc
  obtain ⟨y,hy⟩ := ud
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨yd,fy⟩ := mem_filter.mp hy
  obtain ⟨i,ix,rfl⟩ := mem_image.mp fx
  obtain ⟨j,jy,eq⟩ := mem_image.mp fy
  have inside (p) (hp : p ∈ c ∪ d) : F p ⊆ a ×ˢ b := by
    obtain ⟨k,onto,base⟩ := (mat _ hp).1
    rw [base]
    intro s hs
    obtain ⟨u,ua,rfl⟩ := mem_image.mp hs
    exact mem_product.mpr ⟨ua,onto ▸ mem_image_of_mem k ua⟩
  have hi := inside x (mem_union_left _ xc) ix
  have hj := inside y (mem_union_right _ yd) jy
  have ji : j = i := cells_inj X g.ab T hj hi eq
  subst j
  have cc : (omits c F i).Nonempty := ⟨x,mem_filter.mpr ⟨xc,ix⟩⟩
  have dd : (omits d F i).Nonempty := ⟨y,mem_filter.mpr ⟨yd,jy⟩⟩
  have mc := g.other_label grid lab hi cc dd
  have md := g.swap.other_label grid lab.swap hi dd cc
  let M := cells X a b T i
  have lm := grid.2 i hi
  have pa : i.1 ∈ a := (mem_product.mp hi).1
  have pb : i.2 ∈ b := (mem_product.mp hi).2
  have ma : i.1 ∈ M := mem_insert_self ..
  have mb : i.2 ∈ M := mem_insert_of_mem (mem_insert_self ..)
  have aa : (a ∩ M).card = 1 := le_antisymm (g.la.overlap lm (fun h =>
      disjoint_right.mp g.ab pb (h.symm ▸ mb))) (card_pos.mpr ⟨_,mem_inter.mpr ⟨pa,ma⟩⟩)
  have bb : (b ∩ M).card = 1 := le_antisymm (g.lb.overlap lm (fun h =>
      disjoint_left.mp g.ab pa (h.symm ▸ ma))) (card_pos.mpr ⟨_,mem_inter.mpr ⟨pb,mb⟩⟩)
  have ca : (c ∩ M).card = 1 := le_antisymm (g.lc.overlap lm (fun h =>
      disjoint_left.mp g.gap (mem_union_left _ pa) (mem_union_left _ (h.symm ▸ ma)))) mc.card_pos
  have da : (d ∩ M).card = 1 := le_antisymm (g.ld.overlap lm (fun h =>
      disjoint_left.mp g.gap (mem_union_left _ pa) (mem_union_right _ (h.symm ▸ ma)))) md.card_pos
  refine ⟨ca,da,?_⟩
  have size (P Q : Finset Point) (dis : Disjoint P Q) :
      ((P ∪ Q) ∩ M).card = (P ∩ M).card + (Q ∩ M).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
  have decomp : Z ∩ M = M \ ((a ∪ b) ∪ (c ∪ d)) := by
    rw [g.residual]
    ext p
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨lm.sub h.1,h.2⟩,h.1⟩⟩
  have all := card_sdiff_add_card_inter M ((a ∪ b) ∪ (c ∪ d))
  rw [← decomp,inter_comm M,size _ _ g.gap,size _ _ g.ab,size _ _ g.cd,aa,bb,ca,da] at all
  change M.card = 4 + (Z ∩ M).card
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}

def Mild (c d Z : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ L, (Users c S L).Nonempty → (Users d S L).Nonempty →
    (Users c S L).card + (Users d S L).card ≤ 5 ∧
    (2 ≤ (Z ∩ L).card → (Users c S L).card ≤ (Z ∩ L).card)

theorem Mild.small (m : Mild c d Z S) : SharedSmall c d Z S := by
  intro L two ud
  by_cases uc : (Users c S L).Nonempty
  · exact ((m L uc ud).2 two.ge).trans_eq two
  rw [not_nonempty_iff_eq_empty.mp uc,card_empty]
  decide

def repeaters (c : Finset Point) (S : Point → Finset (Finset Point)) (t : Point) :=
  c.filter (fun x => ¬ ∃ L, SingleAt (S x) t L)

theorem repeaters_count (v : Fits X a b c d S)
    (tz : t ∈ Z) (g : Frame X a b c d Z)
    (x) (hx : x ∈ c) :
    1 + (if x ∈ repeaters c S t then 1 else 0) ≤
      ∑ L ∈ rays c d S t, (if L ∈ S x then 1 else 0 : ℕ) := by
  have h : t ∈ (S x).biUnion id := by
    rw [(v x hx).1.2.2]
    have ne : t ≠ x := fun eq => (g.outside hx).2.2.2.2 (eq ▸ tz)
    rw [g.residual] at tz
    exact mem_erase.mpr ⟨ne,(mem_sdiff.mp tz).1⟩
  obtain ⟨L,hl,tl⟩ := mem_biUnion.mp h
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  let A := (rays c d S t).filter (fun H => H ∈ S x)
  have incl (H) (hH : H ∈ S x) (th : t ∈ H) : H ∈ A :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_union_left _ hx,hH⟩,th⟩,hH⟩
  have hl' := incl L hl tl
  split
  next hr =>
    change 2 ≤ A.card
    by_contra! bad
    exact (mem_filter.mp hr).2 ⟨L,hl,tl,fun H hH th =>
      card_le_one.mp (by omega : A.card ≤ 1) H (incl _ hH th) L hl'⟩
  exact card_pos.mpr ⟨_,hl'⟩

theorem Frame.total_use (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (tz : t ∈ Z) (A : Finset Point) (ac : A ⊆ c) :
    A.card + (A ∩ repeaters c S t).card ≤
      ∑ L ∈ rays c d S t, ((Users c S L) ∩ A).card := by
  have lb := sum_le_sum (s := A) (fun x hx => repeaters_count v tz g x (ac hx))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← sum_filter,sum_const,smul_eq_mul,
    mul_one,sum_comm,filter_mem_eq_inter] at lb
  apply lb.trans
  apply sum_le_sum
  intro L _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro x hx
  obtain ⟨xa,lx⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨ac xa,lx⟩,xa⟩

def charge (W c : Finset Point) (S : Point → Finset (Finset Point)) (L : Finset Point) :=
  (Users c S L).card + (Users c S L \ W).card

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}
theorem Frame.sync_data (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (xc : x ∈ c) (yc : y ∈ c)
    (fx : f ∈ S x) (_fy : f ∈ S y)
    (lm : IsLine X M) (ln : IsLine X N) (mn : M ≠ N)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4)
    (away : Disjoint (Z ∩ f) (M ∪ N)) (tm : t ∈ M) (tn : t ∈ N)

    {P Q : Curve} (_pa : p ∈ a) (dp : P.totalDegree ≤ 6) (p1 : valAt p P = 1)
    (ap : ∀ z ∈ a, z ≠ p → valAt z P = 0)
    (pp : ∀ z ∈ X, valAt z P = 0 ↔ z ∈ ((S x).erase f).biUnion id)
    (dq : Q.totalDegree ≤ 6) (q1 : valAt p Q = 1)
    (aq : ∀ z ∈ a, z ≠ p → valAt z Q = 0)
    (qq : ∀ z ∈ X, valAt z Q = 0 ↔ z ∈ ((S y).erase f).biUnion id) :
    Doubled t (P-Q) := by
  obtain ⟨_,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨_,ya,yb,_,_⟩ := g.outside yc
  obtain ⟨cv,_,nb,nd⟩ := v _ xc
  obtain ⟨cw,_⟩ := v _ yc
  have za (z) (hz : z ∈ a) : valAt z (P-Q) = 0 := by
    rw [map_sub,sub_eq_zero]
    by_cases e : z = p
    · rw [e,p1,q1]
    rw [ap _ hz e,aq _ hz e]
  have vz (u) (uX : u ∈ X) (ue : u ∉ f) (ux : u ≠ x) (uy : u ≠ y) :
      valAt u (P-Q) = 0 := by
    rw [map_sub,(pp u uX).mpr ((erased cv uX ue).mpr ux),
      (qq u uX).mpr ((erased cw uX ue).mpr uy),sub_self]
  obtain ⟨A,da,ja,_,va⟩ := lift_double (n := 5) (t := t) g.la (Subset.refl _)
    ((totalDegree_sub P Q).trans (max_le dp dq)) (by rw [g.na];decide) za
  have szb : 5 < (b \ f).card := by
    have w1 := g.lb.overlap (cv.2.1 _ fx) (fun h => nb (h.symm ▸ fx))
    have := card_sdiff_add_card_inter b f
    have := g.nb
    omega
  have zb (z) (hz : z ∈ b \ f) : valAt z A = 0 := by
    obtain ⟨zb,zf⟩ := mem_sdiff.mp hz
    exact (va _ (g.lb.sub zb) (disjoint_right.mp g.ab zb)).mpr
      (vz _ (g.lb.sub zb) zf (fun eq => xb (eq ▸ zb)) (fun eq => yb (eq ▸ zb)))
  obtain ⟨B,db,jb,_,vb⟩ := lift_double (n := 4) (t := t) g.lb sdiff_subset da szb zb
  have szd : 4 < (d \ f).card := by
    have w1 := g.ld.overlap (cv.2.1 _ fx) (fun h => nd (h.symm ▸ fx))
    have := card_sdiff_add_card_inter d f
    have := g.nd
    omega
  have zd (z) (hz : z ∈ d \ f) : valAt z B = 0 := by
    obtain ⟨zd,zf⟩ := mem_sdiff.mp hz
    obtain ⟨zx,az,bz,cz,_⟩ := g.swap.outside zd
    rw [vb _ zx bz,va _ zx az]
    exact vz _ zx zf (fun eq => cz (eq.symm ▸ xc)) (fun eq => cz (eq.symm ▸ yc))
  obtain ⟨D,dd,jd,_,vd⟩ := lift_double (n := 3) (t := t) g.ld sdiff_subset db szd zd
  have zz (z) (hz : z ∈ Z) (hh : z ∈ M ∪ N) : valAt z D = 0 := by
    have zf : z ∉ f := fun h => disjoint_left.mp away (mem_inter.mpr ⟨hz,h⟩) hh
    have zx : z ≠ x := fun eq => (g.outside xc).2.2.2.2 (eq ▸ hz)
    have zy : z ≠ y := fun eq => (g.outside yc).2.2.2.2 (eq ▸ hz)
    rw [g.residual] at hz
    obtain ⟨zX,zo⟩ := mem_sdiff.mp hz
    simp only [mem_union,not_or] at zo
    rw [vd _ zX zo.2.2,vb _ zX zo.1.2,va _ zX zo.1.1]
    exact vz _ zX zf zx zy
  exact ja (jb (jd (crossed_cubic lm ln mn sm sn tm tn dd
    (fun _ h => zz _ (mem_inter.mp h).1 (mem_union_left _ (mem_inter.mp h).2))
    (fun _ h => zz _ (mem_inter.mp h).1 (mem_union_right _ (mem_inter.mp h).2)))))

theorem Frame.match_single (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (xc : x ∈ c) (yc : y ∈ c)
    (fx : f ∈ S x) (fy : f ∈ S y)
    (lm : IsLine X M) (ln : IsLine X N) (mn : M ≠ N)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4)
    (away : Disjoint (Z ∩ f) (M ∪ N)) (tz : t ∈ Z) (tm : t ∈ M) (tn : t ∈ N)

    (sx : SingleAt (S x) t K) : K ∈ S y := by
  obtain ⟨_,xa,_,_,_⟩ := g.outside xc
  obtain ⟨_,ya,_,_,_⟩ := g.outside yc
  obtain ⟨cv,na,_⟩ := v _ xc
  obtain ⟨cw,ma,_⟩ := v _ yc
  obtain ⟨p,pa,pf,_⟩ := unique_hit cv g.la g.na xa na fx
  have tf : t ∉ f := fun h => disjoint_left.mp away (mem_inter.mpr ⟨tz,h⟩) (mem_union_left _ tm)
  have tx := lm.sub tm
  obtain ⟨L,ly,tl⟩ := mem_biUnion.mp ((erased cw tx tf).mpr
    (fun eq => (g.outside yc).2.2.2.2 (eq ▸ tz)))
  by_cases one : SingleAt (S y) t L
  · have eq := g.force_common v xc yc fx fy lm ln mn sm sn away tz tm tn sx one
    exact eq.symm ▸ mem_of_mem_erase ly
  have many : Multiple (S y) f t := by
    by_contra bad
    apply one
    refine ⟨mem_of_mem_erase ly,tl,fun H hh th => ?_⟩
    by_contra ne
    exact bad ⟨H,L,mem_erase.mpr ⟨fun eq => tf (eq ▸ th),hh⟩,ly,ne,th,tl⟩
  obtain ⟨P,dp,p1,ap,pp,u,ku,r,hr,px,py⟩ := simple_sample cv g.la g.na xa na fx pa pf tx tf sx
  obtain ⟨Q,dq,q1,aq,qq,dbl⟩ := jet_sample cw g.la g.na ya ma fy pa pf tx many
  have sync := g.sync_data v xc yc fx fy lm ln mn sm sn away tm tn pa dp p1 ap pp dq q1 aq qq
  have zero (i) : valAt t (pderiv i P) = 0 := by
    have := sync.2 i
    rwa [map_sub,map_sub,dbl.2 i,sub_zero] at this
  have x0 := (mul_eq_zero.mp (px.symm.trans (zero _))).resolve_right hr
  have y0 := (mul_eq_zero.mp (py.symm.trans (zero _))).resolve_right hr
  have tu := (mem_filter.mp (ku ▸ sx.2.1 : t ∈ lineSet X u)).2
  have all : X ⊆ K := by
    intro z hz
    rw [ku]
    exact mem_filter.mpr ⟨hz,by simpa only [through,x0,y0,zero_mul] using tu⟩
  exact (avoid_user v xc sx.1 (all (g.lc.sub xc))).elim

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}

theorem Frame.no_concurrence (g : Frame X a b c d Z)
    (lm : IsLine X M) (ln : IsLine X N) (lr : IsLine X R)
    (mn : M ≠ N) (mr : M ≠ R) (nr : N ≠ R)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4) (sr : (Z ∩ R).card = 4)
    (tz : t ∈ Z) (tm : t ∈ M) (tn : t ∈ N) (tr : t ∈ R) : False := by
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have restr {L} (h : IsLine X L) : IsLine Z (Z ∩ L) := by
    obtain ⟨u,ok,rfl⟩ := h
    refine ⟨u,ok,?_⟩
    ext p
    simp only [lineSet,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  obtain ⟨k,ek⟩ := Small.line_tr.mp (restr lm)
  obtain ⟨l,el⟩ := Small.line_tr.mp (restr ln)
  obtain ⟨m,em⟩ := Small.line_tr.mp (restr lr)
  have diff {A B} {i j : Small.RLine} (la : IsLine X A) (lb : IsLine X B) (ab : A ≠ B)
      (sz : (Z ∩ A).card = 4) (ei : Z ∩ A = Small.tr Z i) (ej : Z ∩ B = Small.tr Z j) :
      i ≠ j := by
    rintro rfl
    have h : Z ∩ A ⊆ A ∩ B := subset_inter inter_subset_right
      ((ei.trans ej.symm).subset.trans inter_subset_right)
    have := (card_le_card h).trans (la.overlap lb ab)
    omega
  have through {A : Finset Point} {i : Small.RLine} (ta : t ∈ A) (ei : Z ∩ A = Small.tr Z i) : t ∈ i :=
    (Small.mem_tr.mp (show t ∈ Small.tr Z i by rw [← ei]; exact mem_inter.mpr ⟨tz,ta⟩)).2
  exact (Small.of_gc g.res_gc).conc (diff lm ln mn sm ek el)
    (diff lr lm mr.symm sr em ek) (diff lr ln nr.symm sr em el)
    (by rw [Small.Big,← ek,sm]) (by rw [Small.Big,← el,sn]) (by rw [Small.Big,← em,sr])
    tz (through tr em) (through tm ek) (through tn el) (by decide)

def group3 (Z M N R : Finset Point) := (Z ∩ M ∩ N) ∪ ((Z ∩ R) \ (M ∪ N))

theorem Frame.three_nodes (g : Frame X a b c d Z)
    (lm : IsLine X M) (ln : IsLine X N) (lr : IsLine X R)
    (mn : M ≠ N) (mr : M ≠ R) (nr : N ≠ R)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4) (sr : (Z ∩ R).card = 4) :
    ∃ t ∈ Z ∩ M ∩ N, ∃ u ∈ (Z ∩ R) \ (M ∪ N), ∃ v ∈ (Z ∩ R) \ (M ∪ N),
      u ≠ v ∧ group3 Z M N R = {t,u,v} := by
  obtain ⟨t,ht⟩ := g.cross lm ln mn sm sn
  have pair {A B : Finset Point} (la : IsLine X A) (lb : IsLine X B) (ab : A ≠ B)
      (sa : (Z ∩ A).card = 4) (sb : (Z ∩ B).card = 4) : (Z ∩ A ∩ B).card = 1 := by
    have up := (card_le_card (show Z ∩ A ∩ B ⊆ A ∩ B from
      inter_subset_inter inter_subset_right (Subset.refl _))).trans (la.overlap lb ab)
    exact le_antisymm up (card_pos.mpr (g.cross la lb ab sa sb))
  have first : Z ∩ M ∩ N = {t} := eq_of_subset_of_card_le (by
    intro x hx
    exact mem_singleton.mpr (card_le_one.mp (pair lm ln mn sm sn).le _ hx _ ht))
    (by rw [card_singleton,pair lm ln mn sm sn])
  have two : ((Z ∩ R) \ (M ∪ N)).card = 2 := by
    have sep : Disjoint (Z ∩ R ∩ M) (Z ∩ R ∩ N) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hh,xm⟩ := mem_inter.mp hx
      obtain ⟨xz,xr⟩ := mem_inter.mp hh
      exact g.no_concurrence lm ln lr mn mr nr sm sn sr xz xm (mem_inter.mp hy).2 xr
    have := card_sdiff_add_card_inter (Z ∩ R) (M ∪ N)
    rw [inter_union_distrib_left,card_union_of_disjoint sep,pair lr lm mr.symm sr sm,
      pair lr ln nr.symm sr sn,sr] at this
    omega
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  refine ⟨t,ht,u,by rw [eq];simp,v,by rw [eq];simp,ne,?_⟩
  rw [group3,first,eq,singleton_union]

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t u v₀ : Point}

def NoFour (c d Z : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ L, (Users c S L).Nonempty → (Users d S L).Nonempty → (Z ∩ L).card ≤ 3

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

theorem Frame.rules (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (unique : Unique7 X) (shape : SharedShape c d Z S) :
    Mild c d Z S ∧ Mild d c Z S ∧ NoFour c d Z S := by
  have all (L : Finset Point) (uc : (Users c S L).Nonempty) (ud : (Users d S L).Nonempty) :
      (Users c S L).card + (Users d S L).card ≤ 5 ∧
      (2 ≤ (Z ∩ L).card → (Users c S L).card ≤ (Z ∩ L).card ∧
        (Users d S L).card ≤ (Z ∩ L).card) ∧ (Z ∩ L).card ≤ 3 := by
    obtain ⟨ce,de,sz⟩ := shape L uc ud
    obtain ⟨x,hx⟩ := uc
    obtain ⟨xc,xl⟩ := mem_filter.mp hx
    have le := (v x xc).1.2.1 L xl
    obtain ⟨xc,yd,sum,low⟩ := g.shared_limit v w cap unique le sz ce de ⟨x,hx⟩ ud
    have := cap L le
    omega
  refine ⟨fun L uc ud => ?_,fun L ud uc => ?_,fun L uc ud => (all L uc ud).2.2⟩
  · exact ⟨(all L uc ud).1,fun n => ((all L uc ud).2.1 n).1⟩
  exact ⟨by rw [Nat.add_comm]; exact (all L uc ud).1,fun n => ((all L uc ud).2.1 n).2⟩

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {P Q : Finset Point} {D : Finset (Finset Point)}

theorem Frame.upper_any (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (pc : P ⊆ c) (np : P.card = 3) (qd : Q ⊆ d) (nq : Q.card = 3)
    (gap : ∀ p ∈ P, ∃ q ∈ Q, ∀ L ∈ (c ∪ d).biUnion S, L ∉ D → p ∈ L → q ∉ L) :
    (((c ∪ d).biUnion S).filter fun L =>
      L ∉ D ∧ (P ∩ L).Nonempty ∧ (Q ∩ L).Nonempty).card ≤ 6 := by
  let B := ((c ∪ d).biUnion S).filter fun L =>
    L ∉ D ∧ (P ∩ L).Nonempty ∧ (Q ∩ L).Nonempty
  let F := fun p : Point => B.filter fun L => p ∈ L
  have sub : B ⊆ P.biUnion F := by
    intro L hl
    obtain ⟨p,hp⟩ := (mem_filter.mp hl).2.2.1
    obtain ⟨pp,pl⟩ := mem_inter.mp hp
    exact mem_biUnion.mpr ⟨p,pp,mem_filter.mpr ⟨hl,pl⟩⟩
  have two (p) (hp : p ∈ P) : (F p).card ≤ 2 := by
    obtain ⟨q,hq,miss⟩ := gap _ hp
    have witness (L) (hl : L ∈ F p) : ∃ t ∈ Q.erase q, t ∈ L := by
      obtain ⟨hb,pl⟩ := mem_filter.mp hl
      obtain ⟨src,one,_,t,ht⟩ := mem_filter.mp hb
      obtain ⟨tq,tl⟩ := mem_inter.mp ht
      exact ⟨t,mem_erase.mpr ⟨fun e => miss L src one pl (e ▸ tl),tq⟩,tl⟩
    have line (L) (hl : L ∈ F p) : IsLine X L := by
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hl).1).1
      exact (mem_union.mp hx).elim (fun hc => (v _ hc).1.2.1 L h) (fun hd => (w _ hd).1.2.1 L h)
    choose! t out on using witness
    have inj : Set.InjOn t ↑(F p) := by
      intro L hl K hk e
      by_contra ne
      have tk : t L ∈ K := e.symm ▸ on K hk
      have pp := card_le_one.mp ((line L hl).overlap (line K hk) ne)
        _ (mem_inter.mpr ⟨(mem_filter.mp hl).2,(mem_filter.mp hk).2⟩)
        _ (mem_inter.mpr ⟨on L hl,tk⟩)
      exact disjoint_left.mp g.cd (pc hp) (pp.symm ▸ qd (mem_erase.mp (out L hl)).2)
    have src : (F p).image t ⊆ Q.erase q := by
      intro a ha
      obtain ⟨L,hl,rfl⟩ := mem_image.mp ha
      exact out L hl
    have u := card_le_card src
    rw [card_image_of_injOn inj,card_erase_of_mem hq,nq] at u
    exact u
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul P F 2 two).trans (by rw [np]))

theorem Frame.arbitrary_budget (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (pc : P ⊆ c) (np : P.card = 3) (qd : Q ⊆ d) (nq : Q.card = 3)
    (nine : D.card = 9) (users : ∀ L ∈ D, (Users c S L).card = 2)
    (sep : ∀ L ∈ D, Disjoint P L ∧ Disjoint Q L)
    (each : ∀ L ∈ (c ∪ d).biUnion S, L ∉ D → (P ∩ L).Nonempty →
      (Q ∩ L).Nonempty → (Users c S L).card ≤ 1)
    (gap : ∀ p ∈ P, ∃ q ∈ Q, ∀ L ∈ (c ∪ d).biUnion S, L ∉ D → p ∈ L → q ∉ L) :
    False := by
  let B := ((c ∪ d).biUnion S).filter fun L =>
    L ∉ D ∧ (P ∩ L).Nonempty ∧ (Q ∩ L).Nonempty
  have bound : B.card ≤ 6 := g.upper_any v w pc np qd nq gap
  have upper : (∑ x ∈ c, (B ∩ S x).card) ≤ 6 := calc
    _ = ∑ L ∈ B, (Users c S L).card := by
      simp only [Users,card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← card_filter]
      exact congrArg Finset.card (by ext L; simp)
    _ ≤ ∑ _L ∈ B, (1 : ℕ) := by
      refine sum_le_sum fun L hl => ?_
      obtain ⟨src,one,bp,bq⟩ := mem_filter.mp hl
      exact each L src one bp bq
    _ ≤ 6 := by rw [sum_const,smul_eq_mul,mul_one];exact bound
  have dis : Disjoint P Q := g.cd.mono pc qd
  have count : (P ∪ Q).card = 6 := by rw [card_union_of_disjoint dis,np,nq]
  have row (x) (hx : x ∈ c) : (D ∩ S x).card ≤ 1 + ((B ∩ S x).card + (if x ∈ P then 1 else 0 : ℕ)) := by
    have cov := (v _ hx).1
    have le (L) (hl : L ∈ S x) :
        ((P ∪ Q) ∩ L).card + (if L ∈ D then 1 else 0 : ℕ) ≤
          1 + (if L ∈ B then 1 else 0 : ℕ) := by
      have src : L ∈ (c ∪ d).biUnion S := mem_biUnion.mpr ⟨x,mem_union_left _ hx,hl⟩
      have ll := cov.2.1 _ hl
      rw [show (P ∪ Q) ∩ L = (P ∩ L) ∪ (Q ∩ L) by ext;simp;tauto]
      by_cases ld : L ∈ D
      · obtain ⟨dp,dq⟩ := sep _ ld
        rw [disjoint_iff_inter_eq_empty.mp dp,disjoint_iff_inter_eq_empty.mp dq]
        simp [ld]
      rw [if_neg ld]
      have one := ld
      have cl : c ≠ L := by
        intro h
        have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨L,hl,h ▸ hx⟩
        rw [cov.2.2] at bad
        exact (mem_erase.mp bad).1 rfl
      have dl : d ≠ L := fun e => (v _ hx).2.2.2 (e.symm ▸ hl)
      have pl := (card_le_card (inter_subset_inter pc (Subset.refl L))).trans (g.lc.overlap ll cl)
      have ql := (card_le_card (inter_subset_inter qd (Subset.refl L))).trans (g.ld.overlap ll dl)
      have := card_union_le (P ∩ L) (Q ∩ L)
      by_cases both : L ∈ B
      · rw [if_pos both];omega
      by_cases pp : 0 < (P ∩ L).card
      · have : ¬0 < (Q ∩ L).card := fun pq =>
          both (mem_filter.mpr ⟨src,one,card_pos.mp pp,card_pos.mp pq⟩)
        omega
      omega
    have total := sum_le_sum le
    have e (T : Finset (Finset Point)) : (S x).filter (fun L => L ∈ T) = T ∩ S x := by
      ext; simp [and_comm]
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,e,e,sum_const,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,mul_one,cov.1] at total
    have sub : (P ∪ Q).erase x ⊆ (S x).biUnion (fun L => (P ∪ Q) ∩ L) := by
      intro t ht
      obtain ⟨tx,tp⟩ := mem_erase.mp ht
      have tx' := (union_subset (pc.trans g.lc.sub) (qd.trans g.ld.sub)) tp
      have tc : t ∈ (S x).biUnion id := by rw [cov.2.2];exact mem_erase.mpr ⟨tx,tx'⟩
      obtain ⟨L,hl,tl⟩ := mem_biUnion.mp tc
      exact mem_biUnion.mpr ⟨L,hl,mem_inter.mpr ⟨tp,tl⟩⟩
    have lo := (card_le_card sub).trans card_biUnion_le
    split
    next xp =>
      rw [card_erase_of_mem (mem_union_left Q xp),count] at lo
      omega
    next xp =>
      have no : x ∉ P ∪ Q := fun h => (mem_union.mp h).elim xp
        (fun xq => disjoint_left.mp g.cd hx (qd xq))
      rw [erase_eq_of_notMem no,count] at lo
      omega
  have cost : (∑ x ∈ c, (D ∩ S x).card) = 18 := calc
    _ = ∑ L ∈ D, (Users c S L).card := by
      simp only [Users,card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← card_filter]
      exact congrArg Finset.card (by ext L; simp)
    _ = ∑ _L ∈ D, (2 : ℕ) := sum_congr rfl users
    _ = 18 := by rw [sum_const,smul_eq_mul,nine]
  have k := sum_le_sum row
  rw [cost,sum_add_distrib,sum_const,smul_eq_mul,mul_one,g.nc,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr pc,sum_const,smul_eq_mul,mul_one,np] at k
  omega
end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

theorem Frame.forced_factor (_g : Frame X a b c d Z)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4)
    {A B C : Finset Point} (la : IsLine X A) (lb : IsLine X B) (lc : IsLine X C)
    (sub : Z ∩ M ⊆ A ∪ B ∪ C) : M = A ∨ M = B ∨ M = C := by
  by_contra! h
  have : Z ∩ M ⊆ M ∩ A ∪ (M ∩ B) ∪ (M ∩ C) := by
    rw [← inter_union_distrib_left, ← inter_union_distrib_left]
    exact subset_inter inter_subset_right sub
  have := card_le_card this
  have := card_union_le (M ∩ A ∪ M ∩ B) (M ∩ C)
  have := card_union_le (M ∩ A) (M ∩ B)
  have := lm.overlap la h.1
  have := lm.overlap lb h.2.1
  have := lm.overlap lc h.2.2
  omega

theorem Frame.must_meet (g : Frame X a b c d Z)
    (v : Fits X a b c d S)
    (zf : (Z ∩ f).card = 1) (cf : (c ∩ f).card = 1) (two : (Users c S f).card = 2)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) (away : Disjoint (Z ∩ M) f) :
    ∃ p ∈ c, p ∈ M ∧ p ∉ Users c S f ∧ p ∉ f := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z ∩ f).card by omega)
  obtain ⟨zz,zh⟩ := mem_inter.mp hz
  obtain ⟨q,nz,off⟩ := g.basis zz
  obtain ⟨A,B,C,la,lb,lc,van⟩ := g.split_cubic zz q nz off
  obtain ⟨sp,ca,cb,cc⟩ := g.five_half v zf cf two hz q nz off la lb lc van
  have sub : Z ∩ M ⊆ A ∪ B ∪ C := by
    intro t ht
    exact (van t (lm.sub (mem_inter.mp ht).2)).mp (off t (mem_inter.mp ht).1
      (fun e => disjoint_left.mp away ht (e.symm ▸ zh)))
  have prop : (c ∩ M).card = 1 ∧ M ⊆ A ∪ B ∪ C := by
    rcases g.forced_factor lm sm la lb lc sub with e | e | e
    · rw [e];exact ⟨ca,subset_union_left.trans subset_union_left⟩
    · rw [e];exact ⟨cb,subset_union_right.trans subset_union_left⟩
    rw [e];exact ⟨cc,subset_union_right⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (c ∩ M).card from by rw [prop.1];decide)
  obtain ⟨pc,pm⟩ := mem_inter.mp hp
  have avoid := (mem_sdiff.mp (show p ∈ spare c S f by rw [← sp];exact mem_inter.mpr ⟨pc,prop.2 pm⟩)).2
  exact ⟨p,pc,pm,fun h => avoid (mem_union_left _ h),fun h => avoid (mem_union_right _ h)⟩

theorem Frame.clean_meet (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (zf : (Z ∩ f).card = 1) (cf : (c ∩ f).card = 1) (two : (Users c S f).card = 2)
    (mix : (Users d S f).Nonempty) (fx : x ∈ Users c S f)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) (away : Disjoint (Z ∩ M) f) :
    M ∉ S x ∧ ∃ t ∈ d, t ∈ M ∧ t ∉ f ∧ ∃ K, SingleAt (S x) t K := by
  obtain ⟨p,pc,pm,pn,pf⟩ := g.must_meet v zf cf two lm sm away
  obtain ⟨y,hy⟩ := mix
  obtain ⟨yd,fy⟩ := mem_filter.mp hy
  obtain ⟨xc,sx⟩ := mem_filter.mp fx
  obtain ⟨_,q,qd,qm,qf⟩ := missing g v w xc yd sx fy pc pn pf lm pm sm away
  obtain ⟨cov,na,nb,_⟩ := v x xc
  obtain ⟨_,xa,xb,xd,xz⟩ := g.outside xc
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
  obtain ⟨rz,rmark⟩ := mem_inter.mp hr
  have no : M ∉ S x := by
    intro mx
    obtain ⟨u,ua,um,_⟩ := unique_hit cov g.la g.na xa na mx
    obtain ⟨r,rb,rm,_⟩ := unique_hit cov g.lb g.nb xb nb mx
    have := g.trace_size lm rz rmark ⟨u,mem_inter.mpr ⟨ua,um⟩⟩
      ⟨r,mem_inter.mpr ⟨rb,rm⟩⟩ ⟨p,mem_inter.mpr ⟨pc,pm⟩⟩ ⟨q,mem_inter.mpr ⟨qd,qm⟩⟩
    have := cap M lm
    omega
  have tf := qf
  let t := q
  have tm : t ∈ M := qm
  obtain ⟨K,hk,tk⟩ := mem_biUnion.mp ((erased cov (lm.sub tm) tf).mpr (fun e => xd (e ▸ qd)))
  refine ⟨no,t,qd,tm,tf,K,mem_of_mem_erase hk,tk,?_⟩
  intro L hl tl
  by_contra ne
  have lk : L ∈ (S x).erase f := mem_erase.mpr ⟨fun e => tf (e ▸ tl),hl⟩
  let B := insert p (insert q (Z ∩ M))
  have size : B.card = 6 := by
    have one : p ∉ insert q (Z ∩ M) := by
      intro h
      rcases mem_insert.mp h with rfl|h
      · exact (g.outside pc).2.2.2.1 qd
      exact (g.outside pc).2.2.2.2 (mem_inter.mp h).1
    have two : q ∉ Z ∩ M := fun h => (g.swap.outside qd).2.2.2.2 (mem_inter.mp h).1
    unfold B
    rw [card_insert_of_notMem one,card_insert_of_notMem two,sm]
  have inM : B ⊆ M := insert_subset pm (insert_subset qm inter_subset_right)
  have sub : B ⊆ M ∩ (((S x).erase f).erase L).biUnion id := by
    intro u hu
    have um := inM hu
    have aux : u ∉ f ∧ u ≠ x := by
      rcases mem_insert.mp hu with rfl | h
      · exact ⟨pf,fun e => pn (e.symm ▸ fx)⟩
      rcases mem_insert.mp h with rfl | h
      · exact ⟨qf,fun e => xd (e ▸ qd)⟩
      exact ⟨disjoint_left.mp away h,fun e => xz (e ▸ (mem_inter.mp h).1)⟩
    obtain ⟨J,hj,uj⟩ := mem_biUnion.mp ((erased cov (lm.sub um) aux.1).mpr aux.2)
    refine mem_inter.mpr ⟨um,?_⟩
    by_cases e : J = L
    · subst J
      have ut := card_le_one.mp (lm.overlap (cov.2.1 _ hl) (fun h => no (h.symm ▸ hl)))
        _ (mem_inter.mpr ⟨um,uj⟩) _ (mem_inter.mpr ⟨tm,tl⟩)
      exact mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨Ne.symm ne,hk⟩,ut.symm ▸ tk⟩
    exact mem_biUnion.mpr ⟨J,mem_erase.mpr ⟨e,hj⟩,uj⟩
  have lim := (card_le_card sub).trans (counted cov lm no ((erase_subset _ _).trans (erase_subset _ _)))
  rw [card_erase_of_mem lk,card_erase_of_mem sx,cov.1,size] at lim
  omega

variable {t : Point}

theorem Frame.force_mark (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (xc : x ∈ c) (yc : y ∈ c)
    (fx : f ∈ S x) (fy : f ∈ S y)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4)
    (away : Disjoint (Z ∩ M) f) (td : t ∈ d) (tm : t ∈ M) (tf : t ∉ f)
    (sx : SingleAt (S x) t K) (sy : SingleAt (S y) t L) : K = L := by
  obtain ⟨_,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨_,ya,yb,_,_⟩ := g.outside yc
  obtain ⟨cv,na,nb,nd⟩ := v _ xc
  obtain ⟨cw,ma,_⟩ := v _ yc
  obtain ⟨p,pa,pf,_⟩ := unique_hit cv g.la g.na xa na fx
  have tx := lm.sub tm
  obtain ⟨P,dp,p1,ap,pp,u,ku,r,hr,px,py⟩ := simple_sample cv g.la g.na xa na fx pa pf tx tf sx
  obtain ⟨Q,dq,q1,aq,qq,w,lw,s,hs,qx,qy⟩ := simple_sample cw g.la g.na ya ma fy pa pf tx tf sy
  have tu := (mem_filter.mp (ku ▸ sx.2.1 : t ∈ lineSet X u)).2
  have tw := (mem_filter.mp (lw ▸ sy.2.1 : t ∈ lineSet X w)).2
  rw [ku,lw]
  refine same_direction_at hr hs px py qx qy tu tw ?_
  have za (z) (hz : z ∈ a) : valAt z (P-Q) = 0 := by
    rw [map_sub,sub_eq_zero]
    by_cases e : z = p
    · rw [e,p1,q1]
    rw [ap _ hz e,aq _ hz e]
  have vz (u) (uX : u ∈ X) (ue : u ∉ f) (ux : u ≠ x) (uy : u ≠ y) :
      valAt u (P-Q) = 0 := by
    rw [map_sub,(pp u uX).mpr ((erased cv uX ue).mpr ux),
      (qq u uX).mpr ((erased cw uX ue).mpr uy),sub_self]
  obtain ⟨A,da,ja,_,va⟩ := lift_double (n := 5) (t := t) g.la (Subset.refl _)
    ((totalDegree_sub P Q).trans (max_le dp dq)) (by rw [g.na];decide) za
  have szb : 5 < (b \ f).card := by
    have w1 := g.lb.overlap (cv.2.1 _ fx) (fun h => nb (h.symm ▸ fx))
    have := card_sdiff_add_card_inter b f
    have := g.nb
    omega
  have zb (z) (hz : z ∈ b \ f) : valAt z A = 0 := by
    obtain ⟨zb,zf⟩ := mem_sdiff.mp hz
    exact (va _ (g.lb.sub zb) (disjoint_right.mp g.ab zb)).mpr
      (vz _ (g.lb.sub zb) zf (fun eq => xb (eq ▸ zb)) (fun eq => yb (eq ▸ zb)))
  obtain ⟨B,db,jb,_,vb⟩ := lift_double (n := 4) (t := t) g.lb sdiff_subset da szb zb
  have szd : 4 < (d \ f).card := by
    have w1 := g.ld.overlap (cv.2.1 _ fx) (fun h => nd (h.symm ▸ fx))
    have := card_sdiff_add_card_inter d f
    have := g.nd
    omega
  have zd (z) (hz : z ∈ d \ f) : valAt z B = 0 := by
    obtain ⟨zd,zf⟩ := mem_sdiff.mp hz
    obtain ⟨zx,az,bz,cz,_⟩ := g.swap.outside zd
    rw [vb _ zx bz,va _ zx az]
    exact vz _ zx zf (fun eq => cz (eq.symm ▸ xc)) (fun eq => cz (eq.symm ▸ yc))
  obtain ⟨D,dd,_,jd,vd⟩ := lift_double (n := 3) (t := t) g.ld sdiff_subset db szd zd
  have zz (z) (hz : z ∈ Z) (hh : z ∈ M) : valAt z D = 0 := by
    have zf : z ∉ f := fun h => disjoint_left.mp away (mem_inter.mpr ⟨hz,hh⟩) h
    have zx : z ≠ x := fun eq => (g.outside xc).2.2.2.2 (eq ▸ hz)
    have zy : z ≠ y := fun eq => (g.outside yc).2.2.2.2 (eq ▸ hz)
    rw [g.residual] at hz
    obtain ⟨zX,zo⟩ := mem_sdiff.mp hz
    simp only [mem_union,not_or] at zo
    rw [vd _ zX zo.2.2,vb _ zX zo.1.2,va _ zX zo.1.1]
    exact vz _ zX zf zx zy
  apply ja
  apply jb
  exact jd td ((peel (n := 2) lm inter_subset_right dd (by omega)
    (fun _ h => zz _ (mem_inter.mp h).1 (mem_inter.mp h).2)).1 _ tm)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t : Point}

def ThreeRoots (Z d : Finset Point) (z : Point) : Prop :=
  ∀ q : DSpace 3, valAt z q.val ≠ 0 → (∀ p ∈ Z, p ≠ z → valAt p q.val = 0) →
  ∃ W ⊆ d, W.card = 3 ∧ ∀ p ∈ W, valAt p q.val = 0

theorem Frame.no_singular_mark (g : Frame X a b c d Z)
    (hz : z ∈ Z) (roots : ThreeRoots Z d z)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) (zm : z ∉ M)
    (lk : IsLine X K) (km : K ≠ M) (kd : K ≠ d)
    (td : t ∈ d) (tm : t ∈ M) (tk : t ∈ K)
    (Q : Curve) (dq : Q.totalDegree ≤ 2) (nq : Q ≠ 0)
    (van : ∀ p ∈ Z, p ≠ z → p ∉ K → valAt p Q = 0) : False := by
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  have size : 2 < ((Z ∩ M) \ K).card := by
    have h := card_sdiff_add_card_inter (Z ∩ M) K
    have w := (card_le_card (show Z ∩ M ∩ K ⊆ M ∩ K from
      inter_subset_inter inter_subset_right (Subset.refl _))).trans (lm.overlap lk km.symm)
    omega
  have zero (p) (hp : p ∈ (Z ∩ M) \ K) : valAt p Q = 0 := by
    obtain ⟨h,pk⟩ := mem_sdiff.mp hp
    obtain ⟨pz,pm⟩ := mem_inter.mp h
    exact van _ pz (fun e => zm (e ▸ pm)) pk
  have tq := (peel (n := 1) lm (sdiff_subset.trans inter_subset_right) dq size zero).1 _ tm
  obtain ⟨u,good⟩ := eqs_exist X
  let q : DSpace 3 := ⟨form (u K) * Q,(mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul ..).trans (Nat.add_le_add (form_degree _) dq))⟩
  have off (p) (hp : p ∈ Z) (ne : p ≠ z) : valAt p q.val = 0 := by
    change valAt p (form (u K) * Q) = 0
    rw [map_mul,mul_eq_zero,good.mem lk (sub hp)]
    exact or_iff_not_imp_left.mpr (van p hp ne)
  have nz : valAt z q.val ≠ 0 := by
    intro bad
    have eq : samples Z 3 q = 0 := by
      funext p
      change valAt p.val q.val = 0
      by_cases e : p.val = z
      · rw [e];exact bad
      exact off _ p.property e
    have same := g.unique (eq.trans (map_zero _).symm)
    exact mul_ne_zero (form_ne_zero (good K lk).1) nq (congrArg Subtype.val same)
  obtain ⟨W,wd,sz,vw⟩ := roots q nz off
  have vq (p) (hp : p ∈ W) : valAt p Q = 0 := by
    have h := vw p hp
    change valAt p (form (u K) * Q) = 0 at h
    rw [map_mul,mul_eq_zero,good.mem lk (g.ld.sub (wd hp))] at h
    rcases h with pk|pq
    · have pt := card_le_one.mp (lk.overlap g.ld kd) _ (mem_inter.mpr ⟨pk,wd hp⟩)
        _ (mem_inter.mpr ⟨tk,td⟩)
      rw [pt];exact tq
    exact pq
  have every := (peel (n := 1) g.ld wd dq (by omega) vq).1
  have all (p) (hp : p ∈ d) : valAt p q.val = 0 := by
    change valAt p (form (u K) * Q) = 0
    rw [map_mul,every p hp,mul_zero]
  have := g.swap.cubic hz nz off (Subset.refl d) all
  have := g.nd
  omega

theorem Frame.single_on (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (hz : z ∈ Z) (roots : ThreeRoots Z d z)
    (zf : (Z ∩ f).card = 1) (hit : z ∈ f) (cf : (c ∩ f).card = 1)
    (two : (Users c S f).card = 2) (mix : (Users d S f).Nonempty)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) : z ∈ M := by
  by_contra zm
  have away : Disjoint (Z ∩ M) f := by
    apply disjoint_left.mpr
    intro p hp pf
    obtain ⟨pz,pm⟩ := mem_inter.mp hp
    exact zm ((card_le_one.mp zf.le p (mem_inter.mpr ⟨pz,pf⟩) z (mem_inter.mpr ⟨hz,hit⟩)) ▸ pm)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (Users c S f).card by omega)
  obtain ⟨mx,t,td,tm,tf,K,sx⟩ := g.clean_meet v w cap zf cf two mix hx lm sm away
  obtain ⟨_,u,ud,um,_,L,sy⟩ := g.clean_meet v w cap zf cf two mix hy lm sm away
  have md : M ≠ d := by
    intro eq
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
    exact (g.swap.outside (eq ▸ (mem_inter.mp hp).2)).2.2.2.2 (mem_inter.mp hp).1
  have ut := card_le_one.mp (lm.overlap g.ld md) _ (mem_inter.mpr ⟨um,ud⟩)
    _ (mem_inter.mpr ⟨tm,td⟩)
  subst u
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨yc,fy⟩ := mem_filter.mp hy
  have kl := g.force_mark v xc yc fx fy lm sm away td tm tf sx sy
  subst L
  have kf : K ≠ f := fun e => tf (e ▸ sx.2.1)
  obtain ⟨Q,dq,nx,van⟩ := g.second_hit v xc yc ne fx fy
    (mem_erase.mpr ⟨kf,sx.1⟩) (mem_erase.mpr ⟨kf,sy.1⟩)
  apply g.no_singular_mark hz roots lm sm zm ((v _ xc).1.2.1 _ sx.1)
    (fun e => mx (e ▸ sx.1)) (fun e => (v _ xc).2.2.2 (e ▸ sx.1))
    td tm sx.2.1 Q dq (fun eq => nx (by rw [eq,map_zero]))
  intro p hp ne
  exact van _ hp (fun h => ne (card_le_one.mp zf.le _ (mem_inter.mpr ⟨hp,h⟩)
    _ (mem_inter.mpr ⟨hz,hit⟩)))

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

def Full (Z c : Finset Point) (S : Point → Finset (Finset Point)) (z : Point) (f : Finset Point) :=
  z ∈ f ∧ (Z ∩ f).card = 1 ∧ (c ∩ f).card = 1 ∧ (Users c S f).card = 2

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
open Finset MvPolynomial Module ThreeSeven
open scoped Classical
variable {X a b c d Z : Finset Point} {S : Point → Finset (Finset Point)} {z : Point}

end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

def UnitMix (c d Z : Finset Point) (S : Point → Finset (Finset Point)) :=
  ∀ L, (Z ∩ L).card = 1 → (Users c S L).Nonempty → (Users d S L).Nonempty →
    (Users c S L).card ≤ 1 ∧ (Users d S L).card ≤ 1

theorem Frame.line_budget (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (m : Mild c d Z S) (n : Mild d c Z S) (u : UnitMix c d Z S)
    (pos : 0 < (Z ∩ L).card) :
    (Users c S L).card + (Users d S L).card ≤ 2 * (Z ∩ L).card := by
  have a := (g.user_bound v L).1
  have b := (g.swap.user_bound w L).1
  by_cases hc : 0 < (Users c S L).card
  · by_cases hd : 0 < (Users d S L).card
    · have c := card_pos.mp hc
      have d := card_pos.mp hd
      by_cases t : (Z ∩ L).card = 1
      · have := u L t c d
        omega
      have := (m L c d).2 (by omega)
      have := (n L d c).2 (by omega)
      omega
    omega
  omega

theorem Frame.spending (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (hz : z ∈ Z) :
    6 + (repeaters c S z).card ≤ ∑ L ∈ rays c d S z, (Users c S L).card := by
  have h := g.total_use v hz c (Subset.refl _)
  rw [inter_eq_right.mpr (show repeaters c S z ⊆ c from filter_subset ..),g.nc] at h
  have eq (L) : Users c S L ∩ c = Users c S L := inter_eq_left.mpr (filter_subset ..)
  simp_rw [eq] at h
  exact h

theorem Frame.slope (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (m : Mild c d Z S) (n : Mild d c Z S) (u : UnitMix c d Z S)
    (hz : z ∈ Z) :
    12 + (repeaters c S z).card + (repeaters d S z).card ≤ 2 * weight c d Z S z ∧
    (weight c d Z S z = 6 →
      (∑ L ∈ rays c d S z, (Users c S L).card) = 6 ∧
      (∑ L ∈ rays c d S z, (Users d S L).card) = 6 ∧
      ∀ L ∈ rays c d S z, (Users c S L).card + (Users d S L).card = 2 * (Z ∩ L).card) := by
  have lb := g.spending v hz
  have rb := g.swap.spending w hz
  have swap : rays d c S z = rays c d S z := by unfold rays;rw [union_comm]
  rw [swap] at rb
  have ub (L) (hl : L ∈ rays c d S z) := g.line_budget (L := L) v w m n u
    (card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,(mem_filter.mp hl).2⟩⟩)
  have s := sum_le_sum ub
  rw [sum_add_distrib,← mul_sum] at s
  unfold weight
  refine ⟨by omega, fun eq => ⟨by omega,by omega,?_⟩⟩
  intro L hl
  by_contra ne
  have t := sum_lt_sum ub ⟨L,hl,lt_of_le_of_ne (ub L hl) ne⟩
  rw [sum_add_distrib,← mul_sum] at t
  omega
end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {D : Finset (Finset Point)}
theorem Frame.cover_positive (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S)
    (light : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card ≤ 2)
    (db : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card = 2 → L ∈ D)
    (hx : x ∈ c ∪ d) :
    3 ≤ (D ∩ S x).card ∧ ((D ∩ S x).card ≤ 3 → ∀ L ∈ S x, 0 < (Z ∩ L).card) := by
  have cov : IsCover X x (S x) := (mem_union.mp hx).elim (fun h => (v x h).1) (fun h => (w x h).1)
  let U := fun t => (S x).filter fun L => t ∈ L
  have pos (t) (ht : t ∈ Z) : 1 ≤ (U t).card := by
    rw [g.residual] at ht
    obtain ⟨tx,tn⟩ := mem_sdiff.mp ht
    have ne : t ≠ x := fun e => tn (mem_union_right _ (e.symm ▸ hx))
    have : t ∈ (S x).biUnion id := cov.2.2.symm ▸ mem_erase.mpr ⟨ne,tx⟩
    obtain ⟨L,hl,tl⟩ := mem_biUnion.mp this
    exact card_pos.mpr ⟨L,mem_filter.mpr ⟨hl,tl⟩⟩
  have eq : (∑ t ∈ Z, (U t).card) = ∑ L ∈ S x, (Z ∩ L).card := by
      simp only [U,card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun L _ => ?_
      rw [← card_filter]
      exact congrArg Finset.card (by ext t; simp)
  have le (L) (hl : L ∈ S x) : (Z ∩ L).card ≤ (1 + if L ∈ D then 1 else 0 : ℕ) := by
      have src : L ∈ (c ∪ d).biUnion S := mem_biUnion.mpr ⟨x,hx,hl⟩
      have := light _ src
      split
      · omega
      next no =>
        have : (Z ∩ L).card ≠ 2 := fun eq => no (db _ src eq)
        omega
  have high : (∑ L ∈ S x, (1 + if L ∈ D then 1 else 0 : ℕ)) = 7 + (D ∩ S x).card := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,cov.1,← sum_filter,sum_const,smul_eq_mul,
        mul_one,mul_one]
      congr 2
      ext L
      simp [and_comm]
  have ub := sum_le_sum le
  rw [high] at ub
  have lb := sum_le_sum pos
  rw [sum_const,smul_eq_mul,g.ten,eq] at lb
  refine ⟨by omega,fun l k h => ?_⟩
  by_contra! bad
  have t := sum_lt_sum le ⟨k,h,by omega⟩
  rw [high] at t
  omega

theorem Frame.no_empty (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (light : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card ≤ 2)
    (m : SharedSmall c d Z S) (n : SharedSmall d c Z S)
    (nine : (((c ∪ d).biUnion S).filter fun L => (Z ∩ L).card = 2).card ≤ 9) :
    9 ≤ (((c ∪ d).biUnion S).filter fun L => (Z ∩ L).card = 2).card ∧
    ∀ L ∈ (c ∪ d).biUnion S, 0 < (Z ∩ L).card := by
  let B := ((c ∪ d).biUnion S).filter fun L => (Z ∩ L).card = 2
  have bound (L) (hl : L ∈ B) : (Users (c ∪ d) S L).card ≤ 4 := by
    have two := (mem_filter.mp hl).2
    have p := (g.user_bound v L).1
    have q := (g.swap.user_bound w L).1
    have eq : Users (c ∪ d) S L = Users c S L ∪ Users d S L := filter_union _ _ _
    rw [eq]
    apply (card_union_le ..).trans
    by_cases cu : (Users c S L).Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp cu,card_empty];omega
    by_cases du : (Users d S L).Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp du,card_empty];omega
    exact Nat.add_le_add (m L two du) (n L two cu)
  have upper : (∑ x ∈ c ∪ d, (B ∩ S x).card) ≤ B.card * 4 := calc
    _ = ∑ L ∈ B, (Users (c ∪ d) S L).card := by
      simp only [Users,card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← card_filter]
      exact congrArg Finset.card (by ext L; simp)
    _ ≤ ∑ _L ∈ B, 4 := sum_le_sum bound
    _ = B.card * 4 := by
      rw [sum_const,smul_eq_mul]

  have db : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card = 2 → L ∈ B :=
    fun L h eq => mem_filter.mpr ⟨h,eq⟩
  change B.card ≤ 9 at nine
  have all := sum_le_sum (s := c ∪ d) (fun y hy => (g.cover_positive v w light db hy).1)
  rw [sum_const,smul_eq_mul,card_union_of_disjoint g.cd,g.nc,g.nd] at all
  refine ⟨show 9 ≤ B.card by omega,?_⟩
  intro L hb
  obtain ⟨x,hx',hl⟩ := mem_biUnion.mp hb
  refine (g.cover_positive v w light db hx').2 ?_ L hl
  have rem := sum_le_sum (s := (c ∪ d).erase x)
    (fun y hy => (g.cover_positive v w light db (mem_of_mem_erase hy)).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx',card_union_of_disjoint g.cd,g.nc,g.nd] at rem
  rw [← add_sum_erase _ _ hx'] at upper
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {A : Finset Point}
def GoodSide (c d Z : Finset Point) (S : Point → Finset (Finset Point)) : Prop :=
  ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card = 2 → 2 ≤ (Users c S L).card →
    (Users c S L).card = 2 ∧ (Users d S L).card = 2

def Few (c d Z : Finset Point) (S : Point → Finset (Finset Point)) (A : Finset Point) : Prop :=
  ∀ L ∈ (c ∪ d).biUnion S, 2 ≤ (Z ∩ L).card →
    (Z ∩ L).card = 2 ∧ (¬ ((Users c S L).card = 2 ∧ (Users d S L).card = 2) → Z ∩ L ⊆ A)

theorem Frame.rare (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S)
    (m : Mild c d Z S) (n : Mild d c Z S) (u : UnitMix c d Z S)
    (small : A.card ≤ 2)
    (low : ∀ z ∈ Z, z ∉ A → weight c d Z S z = 6) : Few c d Z S A := by
  intro L hl big
  by_cases e : Z ∩ L ⊆ A
  · have := card_le_card e
    exact ⟨by omega,fun _ => e⟩
  obtain ⟨z,hz,za⟩ := not_subset.mp e
  obtain ⟨zz,zl⟩ := mem_inter.mp hz
  have h : L ∈ rays c d S z := mem_filter.mpr ⟨hl,zl⟩
  have eq := ((g.slope v w m n u zz).2 (low _ zz za)).2.2 L h
  have a1 := (g.user_bound v L).1
  have a2 := (g.swap.user_bound w L).1
  have cu := card_pos.mp (show 0 < (Users c S L).card by omega)
  have du := card_pos.mp (show 0 < (Users d S L).card by omega)
  have b := (m L cu du).1
  have p := (m L cu du).2 big
  have q := (n L du cu).2 big
  exact ⟨by omega,fun bad => (bad ⟨by omega,by omega⟩).elim⟩

theorem Frame.bad_unique (_g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (small : A.card ≤ 2)
    (hl : L ∈ (c ∪ d).biUnion S) (hk : K ∈ (c ∪ d).biUnion S)
    (bl : (Z ∩ L).card = 2) (bk : (Z ∩ K).card = 2)
    (sl : Z ∩ L ⊆ A) (sk : Z ∩ K ⊆ A) : L = K := by
  have line (H) (h : H ∈ (c ∪ d).biUnion S) : IsLine X H := by
    obtain ⟨x,hx,xh⟩ := mem_biUnion.mp h
    exact (mem_union.mp hx).elim (fun hc => (v _ hc).1.2.1 _ xh) (fun hd => (w _ hd).1.2.1 _ xh)
  have kl : Z ∩ K = A := eq_of_subset_of_card_le sk (by omega)
  by_contra ne
  have sub : Z ∩ L ⊆ L ∩ K := subset_inter inter_subset_right
    (sl.trans (kl ▸ (show Z ∩ K ⊆ K from inter_subset_right)))
  have := (card_le_card sub).trans ((line L hl).overlap (line K hk) ne)
  omega
theorem Frame.orient (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (m : Mild c d Z S) (n : Mild d c Z S)
    (small : A.card ≤ 2) (few : Few c d Z S A) : GoodSide c d Z S ∨ GoodSide d c Z S := by
  by_cases h : GoodSide c d Z S
  · exact Or.inl h
  unfold GoodSide at h
  obtain ⟨L,h⟩ := not_forall.mp h
  obtain ⟨hl,h⟩ := Classical.not_imp.mp h
  obtain ⟨bl,h⟩ := Classical.not_imp.mp h
  obtain ⟨uc,bad⟩ := Classical.not_imp.mp h
  right
  intro K hk bk ud
  rw [union_comm d] at hk
  by_contra falsehood
  have eq := g.bad_unique v w small hl hk bl bk
    ((few L hl bl.ge).2 bad) ((few K hk bk.ge).2 (fun x => falsehood x.symm))
  subst K
  have a1 := m.small L bl (card_pos.mp (by omega))
  have a2 := n.small L bl (card_pos.mp (by omega))
  exact bad ⟨by omega,by omega⟩

theorem Frame.enough (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (small : A.card ≤ 2) (few : Few c d Z S A)
    (side : GoodSide c d Z S) :
    9 ≤ (((c ∪ d).biUnion S).filter fun L =>
      (Z ∩ L).card = 2 ∧ 2 ≤ (Users c S L).card).card := by
  let B := (c ∪ d).biUnion S
  let D := B.filter fun L => (Z ∩ L).card = 2
  let R := D.filter fun L => 2 ≤ (Users c S L).card
  have e : R = B.filter fun L => (Z ∩ L).card = 2 ∧ 2 ≤ (Users c S L).card := by
    ext L
    simp [R,D,and_assoc]
  change 9 ≤ (B.filter fun L => (Z ∩ L).card = 2 ∧ 2 ≤ (Users c S L).card).card
  rw [← e]
  have light (L) (hl : L ∈ B) : (Z ∩ L).card ≤ 2 := by
    by_cases h : 2 ≤ (Z ∩ L).card
    · exact (few L hl h).1.le
    omega
  have db : ∀ L ∈ B, (Z ∩ L).card = 2 → L ∈ D := fun _ hl eq => mem_filter.mpr ⟨hl,eq⟩
  have low := sum_le_sum (s := c)
    (fun x hx => (g.cover_positive v w light db (mem_union_left d hx)).1)
  rw [sum_const,smul_eq_mul,g.nc] at low
  have count : (∑ x ∈ c, (D ∩ S x).card) = ∑ L ∈ D, (Users c S L).card := by
    simp only [Users,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter]
    exact congrArg Finset.card (by ext L; simp)
  rw [count] at low
  have loose (L) (hl : L ∈ D \ R) : (Users c S L).card ≤ 1 ∧ Z ∩ L ⊆ A := by
    obtain ⟨hd,hr⟩ := mem_sdiff.mp hl
    have notwo : ¬ 2 ≤ (Users c S L).card := fun h => hr (mem_filter.mpr ⟨hd,h⟩)
    obtain ⟨hb,eq⟩ := mem_filter.mp hd
    exact ⟨by omega,(few L hb eq.ge).2 (fun h => notwo h.1.ge)⟩
  have uniq : (D \ R).card ≤ 1 := by
    apply card_le_one.mpr
    intro L hl K hk
    obtain ⟨bl,el⟩ := mem_filter.mp (mem_sdiff.mp hl).1
    obtain ⟨bk,ek⟩ := mem_filter.mp (mem_sdiff.mp hk).1
    exact g.bad_unique v w small bl bk el ek (loose _ hl).2 (loose _ hk).2
  have tall (L) (hl : L ∈ R) : (Users c S L).card ≤ 2 := by
    obtain ⟨hd,t⟩ := mem_filter.mp hl
    obtain ⟨hb,eq⟩ := mem_filter.mp hd
    exact (side L hb eq t).1.le
  have q := sum_le_sum (s := D \ R) (fun L hl => (loose L hl).1)
  have p := sum_le_sum tall
  rw [sum_const,smul_eq_mul] at q p
  have sub : R ⊆ D := filter_subset ..
  rw [← sum_sdiff sub] at low
  omega
end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

set_option maxHeartbeats 1300000 in
theorem Frame.second_spare (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (xc : x ∈ c) (yc : y ∈ c) (xy : x ≠ y) (xf : f ∈ S x) (yf : f ∈ S y)
    (lx : L ∈ (S x).erase f) (ly : L ∈ (S y).erase f) :
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ valAt x Q ≠ 0 ∧
      (∀ t ∈ Z, t ∉ f → t ∉ L → valAt t Q = 0) ∧
      (∀ t ∈ spare c S f, t ∉ L → valAt t Q = 0) := by
  obtain ⟨xX,xa,xb,_,_⟩ := g.outside xc
  obtain ⟨fx,an,bn,dn⟩ := v x xc
  obtain ⟨fy,ay,_⟩ := v y yc
  obtain ⟨_,ya,yb,_⟩ := g.outside yc
  obtain ⟨ne,lx'⟩ := mem_erase.mp lx
  obtain ⟨p,pa,pl,_⟩ := unique_hit fx g.la g.na xa an lx'
  obtain ⟨P,dp,p1,pp⟩ := reduced_sample fx g.la g.na xa an (xf) lx' ne pa pl
  obtain ⟨R,dr,r1,rr⟩ := reduced_sample fy g.la g.na ya ay yf (mem_erase.mp ly).2 ne pa pl
  have ll := fx.2.1 _ lx'
  have skips (u : Finset Point) (lu : IsLine X u) (nu : u.card=7) (avoid : u ∉ S x) :
      4 < (u \ (f ∪ L)).card := by
    have lf := lu.overlap (fx.2.1 _ xf) (fun e => avoid (e.symm ▸ xf))
    have hl := lu.overlap ll (fun e => avoid (e.symm ▸ lx'))
    have n := card_sdiff_add_card_inter u (f ∪ L)
    rw [inter_union_distrib_left] at n
    have q := card_union_le (u ∩ f) (u ∩ L)
    omega
  have vz (t) (tX : t ∈ X) (tn : t ∉ f ∪ L) (tx : t ≠ x) (ty : t ≠ y) :
      valAt t (P - R) = 0 := by
    have tf : t ∉ f := fun h => tn (mem_union_left _ h)
    have tl : t ∉ L := fun h => tn (mem_union_right _ h)
    rw [map_sub,(pp t tX tf tl).mpr tx,(rr t tX tf tl).mpr ty,sub_self]
  have np : p ∉ a \ (f ∪ L) := fun h => (mem_sdiff.mp h).2 (mem_union_right _ pl)
  have sa : 5 < (insert p (a \ (f ∪ L))).card := by
    rw [card_insert_of_notMem np]
    have := skips a g.la g.na an
    omega
  have za (t) (ht : t ∈ insert p (a \ (f ∪ L))) : valAt t (P - R) = 0 := by
    rcases mem_insert.mp ht with rfl | h
    · rw [map_sub,p1,r1,sub_self]
    obtain ⟨ta,tn⟩ := mem_sdiff.mp h
    exact vz t (g.la.sub ta) tn (fun e => xa (e ▸ ta)) (fun e => ya (e ▸ ta))
  obtain ⟨_,A,da,oa⟩ := peel (n := 4) g.la (insert_subset pa sdiff_subset)
    ((totalDegree_sub _ _).trans (max_le dp dr)) sa za
  have zb (t) (ht : t ∈ b \ (f ∪ L)) : valAt t A = 0 := by
    obtain ⟨tb,tn⟩ := mem_sdiff.mp ht
    exact (oa _ (g.lb.sub tb) (disjoint_right.mp g.ab tb)).mpr
      (vz t (g.lb.sub tb) tn (fun e => xb (e ▸ tb)) (fun e => yb (e ▸ tb)))
  obtain ⟨_,B,db,ob⟩ := peel (n := 3) g.lb sdiff_subset da (skips b g.lb g.nb bn) zb
  have many : 3 < (d \ (f ∪ L)).card := by
    have df := g.ld.overlap (fx.2.1 _ xf) (fun h => dn (h.symm ▸ xf))
    have dl := g.ld.overlap ll (fun h => dn (h.symm ▸ lx'))
    have cnt := card_sdiff_add_card_inter d (f ∪ L)
    rw [inter_union_distrib_left] at cnt
    have := card_union_le (d ∩ f) (d ∩ L)
    have := g.nd
    omega
  have vd (t) (ht : t ∈ d \ (f ∪ L)) : valAt t B = 0 := by
    obtain ⟨td,tn⟩ := mem_sdiff.mp ht
    obtain ⟨tx,ta,tb,tc,_⟩ := g.swap.outside td
    rw [ob _ tx tb,oa _ tx ta]
    exact vz _ tx tn (fun h => tc (h.symm ▸ xc)) (fun h => tc (h.symm ▸ yc))
  obtain ⟨_,Q,dq,oq⟩ := peel (n := 2) g.ld sdiff_subset db many vd
  refine ⟨Q,dq,?_,?_,?_⟩
  · have xo := avoid_user v xc xf
    have xl := avoid_user v xc lx'
    rw [Ne,oq _ xX (g.outside xc).2.2.2.1,ob _ xX xb,oa _ xX xa,map_sub,
      (rr x xX xo xl).mpr xy,sub_zero]
    exact fun h => (pp x xX xo xl).mp h rfl
  · intro t tz tf tl
    have nx : t ≠ x := fun h => (g.outside xc).2.2.2.2 (h ▸ tz)
    have ny : t ≠ y := fun h => (g.outside yc).2.2.2.2 (h ▸ tz)
    rw [g.residual] at tz
    obtain ⟨tx,tn⟩ := mem_sdiff.mp tz
    simp only [mem_union,not_or] at tn
    rw [oq _ tx tn.2.2,ob _ tx tn.1.2,oa _ tx tn.1.1]
    exact vz _ tx (fun h => (mem_union.mp h).elim tf tl) nx ny
  intro t ht tl
  obtain ⟨tc,tn⟩ := mem_sdiff.mp ht
  obtain ⟨tx,ta,tb,td,_⟩ := g.outside tc
  rw [oq _ tx td,ob _ tx tb,oa _ tx ta]
  exact vz _ tx (fun h => (mem_union.mp h).elim (fun tf => tn (mem_union_right _ tf)) tl)
    (fun h => tn (mem_union_left _ (mem_filter.mpr ⟨tc,h.symm ▸ xf⟩)))
    (fun h => tn (mem_union_left _ (mem_filter.mpr ⟨tc,h.symm ▸ yf⟩)))

theorem Frame.must_mark (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (cf : (c ∩ f).card = 1) (two : (Users c S f).card = 2)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) (away : Disjoint (Z ∩ M) f) :
    ∃ p ∈ c, p ∈ M ∧ p ∉ Users c S f ∧ p ∉ f := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (Users c S f).card by omega)
  obtain ⟨xc,ex⟩ := mem_filter.mp hx
  obtain ⟨yc,ey⟩ := mem_filter.mp hy
  obtain ⟨cx,xn,xb,xd⟩ := v x xc
  obtain ⟨cy,yn,_,_⟩ := v y yc
  obtain ⟨xx,xa,xb',xd',_⟩ := g.outside xc
  obtain ⟨_,ya,yb',yd',_⟩ := g.outside yc
  obtain ⟨P,deg,nz,zr⟩ := common g.la g.lb g.ld g.na g.nb g.nd g.ab
    (g.gap.mono subset_union_left subset_union_right)
    (g.gap.mono subset_union_right subset_union_right)
    cx xa xb' xd' xn xb xd ex cy ya yb' yd' yn ey ne xx
  have vz (p) (hp : p ∈ Z ∩ M) : valAt p P = 0 := by
    have pf := disjoint_left.mp away hp
    obtain ⟨pz,_⟩ := mem_inter.mp hp
    have px : p ≠ x := fun h => (g.outside xc).2.2.2.2 (h ▸ pz)
    have py : p ≠ y := fun h => (g.outside yc).2.2.2.2 (h ▸ pz)
    rw [g.residual] at pz
    simp only [mem_sdiff,mem_union,not_or] at pz
    exact (zr p pz.1 pz.2.1.1 pz.2.1.2 pz.2.2.2).1
      ((erased cx pz.1 pf).mpr px) ((erased cy pz.1 pf).mpr py)
  obtain ⟨zero,Q,dq,iff⟩ := peel (n := 2) lm inter_subset_right deg (by omega) vz
  have n : x ∉ M := fun h => nz (zero _ h)
  by_contra! bad
  have vs (p) (hp : p ∈ spare c S f) : valAt p Q = 0 := by
    obtain ⟨pc,po⟩ := mem_sdiff.mp hp
    have pf : p ∉ f := fun h => po (mem_union_right _ h)
    have pn : p ∉ Users c S f := fun h => po (mem_union_left _ h)
    obtain ⟨px,pa,pb,pd,_⟩ := g.outside pc
    apply (iff _ px (fun h => pf (bad _ pc h pn))).mpr
    exact (zr p px pa pb pd).1
      ((erased cx px pf).mpr (fun e => pn (e.symm ▸ hx)))
      ((erased cy px pf).mpr (fun e => pn (e.symm ▸ hy)))
  have sz := g.spare_three v cf two
  exact nz ((iff x xx n).mp ((peel (n := 1) g.lc (show spare c S f ⊆ c from sdiff_subset) dq (by omega) vs).1 _ xc))

theorem Frame.mark_clean (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (cf : (c ∩ f).card = 1) (two : (Users c S f).card = 2)
    (mix : (Users d S f).Nonempty) (fx : x ∈ Users c S f)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) (away : Disjoint (Z ∩ M) f) :
    M ∉ S x ∧ ∃ t ∈ d, t ∈ M ∧ t ∉ f ∧ ∃ K, SingleAt (S x) t K := by
  obtain ⟨p,pc,pm,pn,pf⟩ := g.must_mark v cf two lm sm away
  obtain ⟨y,hy⟩ := mix
  obtain ⟨yd,fy⟩ := mem_filter.mp hy
  obtain ⟨xc,sx⟩ := mem_filter.mp fx
  obtain ⟨_,q,qd,qm,qf⟩ := missing g v w xc yd sx fy pc pn pf lm pm sm away
  obtain ⟨cov,na,nb,_⟩ := v x xc
  obtain ⟨_,xa,xb,xd,xz⟩ := g.outside xc
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
  obtain ⟨rz,rmark⟩ := mem_inter.mp hr
  have no : M ∉ S x := by
    intro mx
    obtain ⟨u,ua,um,_⟩ := unique_hit cov g.la g.na xa na mx
    obtain ⟨r,rb,rm,_⟩ := unique_hit cov g.lb g.nb xb nb mx
    have := g.trace_size lm rz rmark ⟨u,mem_inter.mpr ⟨ua,um⟩⟩
      ⟨r,mem_inter.mpr ⟨rb,rm⟩⟩ ⟨p,mem_inter.mpr ⟨pc,pm⟩⟩ ⟨q,mem_inter.mpr ⟨qd,qm⟩⟩
    have := cap M lm
    omega
  have tf := qf
  let t := q
  have tm : t ∈ M := qm
  obtain ⟨K,hk,tk⟩ := mem_biUnion.mp ((erased cov (lm.sub tm) tf).mpr (fun e => xd (e ▸ qd)))
  refine ⟨no,t,qd,tm,tf,K,mem_of_mem_erase hk,tk,?_⟩
  intro L hl tl
  by_contra ne
  have lk : L ∈ (S x).erase f := mem_erase.mpr ⟨fun e => tf (e ▸ tl),hl⟩
  let B := insert p (insert q (Z ∩ M))
  have size : B.card = 6 := by
    have one : p ∉ insert q (Z ∩ M) := by
      intro h
      rcases mem_insert.mp h with rfl|h
      · exact (g.outside pc).2.2.2.1 qd
      exact (g.outside pc).2.2.2.2 (mem_inter.mp h).1
    have two : q ∉ Z ∩ M := fun h => (g.swap.outside qd).2.2.2.2 (mem_inter.mp h).1
    unfold B
    rw [card_insert_of_notMem one,card_insert_of_notMem two,sm]
  have inM : B ⊆ M := insert_subset pm (insert_subset qm inter_subset_right)
  have sub : B ⊆ M ∩ (((S x).erase f).erase L).biUnion id := by
    intro u hu
    have um := inM hu
    have aux : u ∉ f ∧ u ≠ x := by
      rcases mem_insert.mp hu with rfl | h
      · exact ⟨pf,fun e => pn (e.symm ▸ fx)⟩
      rcases mem_insert.mp h with rfl | h
      · exact ⟨qf,fun e => xd (e ▸ qd)⟩
      exact ⟨disjoint_left.mp away h,fun e => xz (e ▸ (mem_inter.mp h).1)⟩
    obtain ⟨J,hj,uj⟩ := mem_biUnion.mp ((erased cov (lm.sub um) aux.1).mpr aux.2)
    refine mem_inter.mpr ⟨um,?_⟩
    by_cases e : J = L
    · subst J
      have ut := card_le_one.mp (lm.overlap (cov.2.1 _ hl) (fun h => no (h.symm ▸ hl)))
        _ (mem_inter.mpr ⟨um,uj⟩) _ (mem_inter.mpr ⟨tm,tl⟩)
      exact mem_biUnion.mpr ⟨K,mem_erase.mpr ⟨Ne.symm ne,hk⟩,ut.symm ▸ tk⟩
    exact mem_biUnion.mpr ⟨J,mem_erase.mpr ⟨e,hj⟩,uj⟩
  have lim := (card_le_card sub).trans (counted cov lm no ((erase_subset _ _).trans (erase_subset _ _)))
  rw [card_erase_of_mem lk,card_erase_of_mem sx,cov.1,size] at lim
  omega

theorem Frame.shared_mark (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (cf : (c ∩ f).card = 1)
    (two : (Users c S f).card = 2) (mix : (Users d S f).Nonempty)
    (lm : IsLine X M) (sm : (Z ∩ M).card = 4) (away : Disjoint (Z ∩ M) f) :
    ∃ t ∈ d, t ∈ M ∧ ∃ K, IsLine X K ∧ K ≠ d ∧ t ∈ K ∧ K ≠ M ∧
    ∃ Q : Curve, Q.totalDegree ≤ 2 ∧ Q ≠ 0 ∧ (∀ p ∈ Z, p ∉ f → p ∉ K → valAt p Q = 0) ∧
    (∀ p ∈ spare c S f, p ∉ K → valAt p Q = 0) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (Users c S f).card by omega)
  obtain ⟨mx,t,td,tm,tf,K,sx⟩ := g.mark_clean v w cap cf two mix hx lm sm away
  obtain ⟨_,u,ud,um,_,L,sy⟩ := g.mark_clean v w cap cf two mix hy lm sm away
  have md : M ≠ d := by
    intro eq
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
    exact (g.swap.outside (eq ▸ (mem_inter.mp hp).2)).2.2.2.2 (mem_inter.mp hp).1
  have ut := card_le_one.mp (lm.overlap g.ld md) _ (mem_inter.mpr ⟨um,ud⟩)
    _ (mem_inter.mpr ⟨tm,td⟩)
  subst u
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨yc,fy⟩ := mem_filter.mp hy
  have kl := g.force_mark v xc yc fx fy lm sm away td tm tf sx sy
  subst L
  have kf : K ≠ f := fun e => tf (e ▸ sx.2.1)
  obtain ⟨Q,dq,nx,van,vs⟩ := g.second_spare v xc yc ne fx fy
    (mem_erase.mpr ⟨kf,sx.1⟩) (mem_erase.mpr ⟨kf,sy.1⟩)
  exact ⟨t,td,tm,K,(v _ xc).1.2.1 _ sx.1,fun e => (v _ xc).2.2.2 (e ▸ sx.1),
    sx.2.1,fun e => mx (e ▸ sx.1),Q,dq,fun eq => nx (by rw [eq,map_zero]),van,vs⟩

theorem Frame.pair_support (g : Frame X a b c d Z)
    (lm : IsLine X M) (ln : IsLine X N) (mn : M ≠ N)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4)
    (am : Disjoint (Z ∩ M) f) (an : Disjoint (Z ∩ N) f)
    (lk : IsLine X K) (km : K ≠ M) (kn : K ≠ N)
    (Q : Curve) (dq : Q.totalDegree ≤ 2) (nq : Q ≠ 0)
    (van : ∀ p ∈ Z, p ∉ f → p ∉ K → valAt p Q = 0)
    (vs : ∀ p ∈ spare c S f, p ∉ K → valAt p Q = 0) :
    ((Z \ f) ∪ spare c S f) \ (M ∪ N) ⊆ K := by
  have full {A} (la : IsLine X A) (sa : (Z ∩ A).card = 4) (aa : Disjoint (Z ∩ A) f)
      (ka : K ≠ A) : ∀ p ∈ A, valAt p Q = 0 := by
    have many : 2 < ((Z ∩ A) \ K).card := by
      have h := card_sdiff_add_card_inter (Z ∩ A) K
      have w := (card_le_card (show Z ∩ A ∩ K ⊆ A ∩ K from
        inter_subset_inter inter_subset_right (Subset.refl _))).trans (la.overlap lk ka.symm)
      omega
    have zero (p) (hp : p ∈ (Z ∩ A) \ K) : valAt p Q = 0 := by
      obtain ⟨h,pk⟩ := mem_sdiff.mp hp
      exact van _ (mem_inter.mp h).1 (disjoint_left.mp aa h) pk
    exact (peel (n := 1) la (sdiff_subset.trans inter_subset_right) dq many zero).1
  obtain ⟨_,R,dr,vr⟩ := peel (n := 1) lm inter_subset_right dq (show 2 < (Z ∩ M).card by omega)
    (fun _ h => full lm sm am km _ (mem_inter.mp h).2)
  have enough : 1 < ((Z ∩ N) \ M).card := by
    have h := card_sdiff_add_card_inter (Z ∩ N) M
    have w := (card_le_card (show Z ∩ N ∩ M ⊆ N ∩ M from
      inter_subset_inter inter_subset_right (Subset.refl _))).trans (ln.overlap lm mn.symm)
    omega
  have vz (p) (hp : p ∈ (Z ∩ N) \ M) : valAt p R = 0 := by
    obtain ⟨h,pm⟩ := mem_sdiff.mp hp
    have pn := (mem_inter.mp h).2
    exact (vr _ (ln.sub pn) pm).mpr (full ln sn an kn _ pn)
  intro p hp
  obtain ⟨hu,po⟩ := mem_sdiff.mp hp
  by_contra pk
  have hv : p ∈ X ∧ valAt p Q = 0 := by
    rcases mem_union.mp hu with h | h
    · obtain ⟨pz,pf⟩ := mem_sdiff.mp h
      rw [g.residual] at pz
      exact ⟨(mem_sdiff.mp pz).1,van p (mem_sdiff.mp h).1 pf pk⟩
    exact ⟨g.lc.sub (mem_sdiff.mp h).1,vs _ h pk⟩
  obtain ⟨_,D,dd,vd⟩ := peel (n := 0) ln (sdiff_subset.trans inter_subset_right) dr enough vz
  have hvd := (vd _ hv.1 (fun h => po (mem_union_right _ h))).mpr
    ((vr _ hv.1 (fun h => po (mem_union_left _ h))).mpr hv.2)
  have dd' := (totalDegree_eq_zero_iff_eq_C (p := D)).mp (by omega)
  have nil : D = 0 := by
    rw [dd'] at hvd ⊢
    have : coeff 0 D = 0 := by simpa [valAt] using hvd
    rw [this,map_zero]
  apply g.no_eight Q dq nq ∅ (by simp)
  intro z hz _
  by_cases zm : z ∈ M
  · exact full lm sm am km _ zm
  by_cases zn : z ∈ N
  · exact full ln sn an kn _ zn
  rw [g.residual] at hz
  have zx := (mem_sdiff.mp hz).1
  exact (vr _ zx zm).mp ((vd _ zx zn).mp (by rw [nil,map_zero]))

theorem Frame.two_maximal (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (zf : (Z ∩ f).card ≤ 2) (cf : (c ∩ f).card = 1)
    (two : (Users c S f).card = 2) (mix : (Users d S f).Nonempty)
    (lm : IsLine X M) (ln : IsLine X N) (mn : M ≠ N)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4)
    (am : Disjoint (Z ∩ M) f) (an : Disjoint (Z ∩ N) f) : False := by
  obtain ⟨p,hp⟩ := g.cross lm ln mn sm sn
  obtain ⟨pz,pm,pn⟩ : p ∈ Z ∧ p ∈ M ∧ p ∈ N :=
    ⟨(mem_inter.mp (mem_inter.mp hp).1).1,(mem_inter.mp (mem_inter.mp hp).1).2,(mem_inter.mp hp).2⟩
  have single := lm.overlap ln mn
  have avoid (q) (qd : q ∈ d) (qm : q ∈ M) (qn : q ∈ N) : False := by
    have qp := card_le_one.mp single _ (mem_inter.mpr ⟨qm,qn⟩) _ (mem_inter.mpr ⟨pm,pn⟩)
    exact (g.swap.outside qd).2.2.2.2 (qp.symm ▸ pz)
  have size : 2 ≤ (((Z \ f) ∪ spare c S f) \ (M ∪ N)).card := by
    have dis : Disjoint (Z \ f) (spare c S f) := disjoint_left.mpr fun _ h h' =>
      (g.outside (mem_sdiff.mp h').1).2.2.2.2 (mem_sdiff.mp h).1
    have big := card_sdiff_add_card_inter ((Z \ f) ∪ spare c S f) (M ∪ N)
    rw [card_union_of_disjoint dis,g.spare_three v cf two,union_inter_distrib_right] at big
    have lim := card_union_le ((Z \ f) ∩ (M ∪ N)) (spare c S f ∩ (M ∪ N))
    have res := card_le_card (show (Z \ f) ∩ (M ∪ N) ⊆ Z ∩ (M ∪ N) from
      inter_subset_inter sdiff_subset (Subset.refl _))
    rw [inter_union_distrib_left Z] at res
    have i := card_union_add_card_inter (Z ∩ M) (Z ∩ N)
    have pos := card_pos.mpr (show ((Z ∩ M) ∩ (Z ∩ N)).Nonempty from
      ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pz,pm⟩,mem_inter.mpr ⟨pz,pn⟩⟩⟩)
    have extra := card_le_card (show spare c S f ∩ (M ∪ N) ⊆ c ∩ (M ∪ N) from
      inter_subset_inter sdiff_subset (Subset.refl _))
    rw [inter_union_distrib_left c] at extra
    have := card_union_le (c ∩ M) (c ∩ N)
    have pc : p ∉ c := fun h => (g.outside h).2.2.2.2 pz
    have := g.lc.overlap lm (fun h => pc (h.symm ▸ pm))
    have := g.lc.overlap ln (fun h => pc (h.symm ▸ pn))
    have := card_sdiff_add_card_inter Z f
    have := g.ten
    omega
  obtain ⟨t,td,tm,K,lk,kd,tk,km,Q,dq,nq,vq,sq⟩ :=
    g.shared_mark v w cap cf two mix lm sm am
  obtain ⟨u,ud,un,L,ll,_,ul,ln',P,dp,np,vp,sp⟩ :=
    g.shared_mark v w cap cf two mix ln sn an
  have ksub := g.pair_support lm ln mn sm sn am an lk km (fun h => avoid t td tm (h ▸ tk))
    Q dq nq vq sq
  have lsub := g.pair_support lm ln mn sm sn am an ll (fun h => avoid u ud (h ▸ ul) un) ln'
    P dp np vp sp
  have kl : K = L := by
    by_contra ne
    have lim := (card_le_card (subset_inter ksub lsub)).trans (lk.overlap ll ne)
    omega
  subst L
  have ut := card_le_one.mp (lk.overlap g.ld kd) _ (mem_inter.mpr ⟨ul,ud⟩) _
    (mem_inter.mpr ⟨tk,td⟩)
  exact avoid t td tm (ut ▸ un)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

structure UniformSix (_X c d Z : Finset Point) (S : Point → Finset (Finset Point)) : Prop where
  shape : SharedShape c d Z S
  light : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card ≤ 2
  full : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card = 2 →
    2 ≤ (Users c S L).card → (Users c S L).card = 2 ∧ (Users d S L).card = 2

def doubles6 (c d Z : Finset Point) (S : Point → Finset (Finset Point)) :=
  ((c ∪ d).biUnion S).filter fun L => (Z ∩ L).card = 2 ∧ 2 ≤ (Users c S L).card

theorem Frame.double_info (_g : Frame X a b c d Z)
    (v : Fits X a b c d S) (_w : Fits X a b d c S) (U : UniformSix X c d Z S)
    (hf : f ∈ doubles6 c d Z S) :
    IsLine X f ∧ (c ∩ f).card = 1 ∧ (d ∩ f).card = 1 ∧
    (Users c S f).card = 2 ∧ (Users d S f).card = 2 := by
  obtain ⟨used,r,big⟩ := mem_filter.mp hf
  obtain ⟨cc,dd⟩ := U.full _ used r big
  have uc : (Users c S f).Nonempty := card_pos.mp (by omega)
  have ud : (Users d S f).Nonempty := card_pos.mp (by omega)
  obtain ⟨cm,dm,_⟩ := U.shape _ uc ud
  obtain ⟨x,hx⟩ := uc
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  exact ⟨(v x xc).1.2.1 _ fx,cm,dm,by omega,by omega⟩

theorem Frame.double_outside (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S) (U : UniformSix X c d Z S)
    (hf : f ∈ doubles6 c d Z S) (lm : IsLine X M) (sm : (Z ∩ M).card = 4)
    (am : Disjoint (Z ∩ M) f) :
    (∃ p ∈ c, p ∈ M ∧ p ∉ Users c S f ∧ p ∉ f) ∧
    (∃ q ∈ d, q ∈ M ∧ q ∉ Users d S f ∧ q ∉ f) := by
  obtain ⟨_,cf,df,cc,dd⟩ := g.double_info v w U hf
  exact ⟨g.must_mark v cf cc lm sm am, g.swap.must_mark w df dd lm sm am⟩

theorem Frame.marked_away (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S) (U : UniformSix X c d Z S)
    (hf : f ∈ doubles6 c d Z S) (lm : IsLine X M) (sm : (Z ∩ M).card = 4)
    (pc : p ∈ c) (pm : p ∈ M) : p ∉ f := by
  intro pf
  obtain ⟨lf,_,_,_,_⟩ := g.double_info v w U hf
  have fm : f ≠ M := by
    have h : (Z ∩ f).card = 2 := (mem_filter.mp hf).2.1
    rintro rfl
    omega
  have am : Disjoint (Z ∩ M) f := by
    apply disjoint_left.mpr
    intro t ht tf
    obtain ⟨tz,tm⟩ := mem_inter.mp ht
    have tp := card_le_one.mp (lf.overlap lm fm) _ (mem_inter.mpr ⟨tf,tm⟩)
      _ (mem_inter.mpr ⟨pf,pm⟩)
    exact (g.outside pc).2.2.2.2 (tp ▸ tz)
  obtain ⟨q,qc,qm,_,qf⟩ := (g.double_outside v w U hf lm sm am).1
  have cm : c ≠ M := by
    intro eq
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
    exact (g.outside (eq.symm ▸ (mem_inter.mp ht).2)).2.2.2.2 (mem_inter.mp ht).1
  have pq := card_le_one.mp (g.lc.overlap lm cm) _ (mem_inter.mpr ⟨pc,pm⟩)
    _ (mem_inter.mpr ⟨qc,qm⟩)
  exact qf (pq ▸ pf)

theorem Frame.double_token (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (U : UniformSix X c d Z S)
    (hf : f ∈ doubles6 c d Z S) (lm : IsLine X M) (sm : (Z ∩ M).card = 4)
    (am : Disjoint (Z ∩ M) f) (ln : IsLine X N) (lr : IsLine X R)
    (mn : M ≠ N) (mr : M ≠ R) (sn : (Z ∩ N).card = 4) (sr : (Z ∩ R).card = 4) :
    ∃ t ∈ d, t ∈ M ∧ ∃ s ∈ Z ∩ N ∩ R, ∃ K, IsLine X K ∧ t ∈ K ∧ s ∈ K ∧
      Users c S f = Users c S K := by
  obtain ⟨_,cf,_,two,dd⟩ := g.double_info v w U hf
  have mix := card_pos.mp (show 0 < (Users d S f).card by omega)
  obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp two
  have hx : x ∈ Users c S f := by rw [pair];simp
  have hy : y ∈ Users c S f := by rw [pair];simp
  obtain ⟨mx,t,td,tm,tf,K,sx⟩ := g.mark_clean v w cap cf two mix hx lm sm am
  obtain ⟨_,u,ud,um,_,L,sy⟩ := g.mark_clean v w cap cf two mix hy lm sm am
  have md : M ≠ d := by
    intro eq
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
    exact (g.swap.outside (eq ▸ (mem_inter.mp hp).2)).2.2.2.2 (mem_inter.mp hp).1
  have ut := card_le_one.mp (lm.overlap g.ld md) _ (mem_inter.mpr ⟨um,ud⟩)
    _ (mem_inter.mpr ⟨tm,td⟩)
  subst u
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨yc,fy⟩ := mem_filter.mp hy
  have kl := g.force_mark v xc yc fx fy lm sm am td tm tf sx sy
  subst L
  have sub : Users c S f ⊆ Users c S K := by
    rw [pair]
    exact insert_subset (mem_filter.mpr ⟨xc,sx.1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨yc,sy.1⟩))
  have used : K ∈ (c ∪ d).biUnion S := mem_biUnion.mpr ⟨x,mem_union_left _ xc,sx.1⟩
  have lc := (v _ xc).1.2.1 _ sx.1
  have km : K ≠ M := fun e => mx (e ▸ sx.1)
  have lim := (g.user_bound v K).1
  have bound := card_le_card sub
  have one : (Z ∩ K).card = 1 := by
    by_contra bad
    have up := U.light K used
    have hk : K ∈ doubles6 c d Z S := mem_filter.mpr ⟨used,by omega,by omega⟩
    have gap : Disjoint (Z ∩ M) K := by
      apply disjoint_left.mpr
      intro s hs sk
      obtain ⟨sz,sm'⟩ := mem_inter.mp hs
      have st := card_le_one.mp (lc.overlap lm km) _ (mem_inter.mpr ⟨sk,sm'⟩)
        _ (mem_inter.mpr ⟨sx.2.1,tm⟩)
      exact (g.swap.outside td).2.2.2.2 (st ▸ sz)
    obtain ⟨q,qd,qm,_,qk⟩ := (g.double_outside v w U hk lm sm gap).2
    have tq := card_le_one.mp (lm.overlap g.ld md) _ (mem_inter.mpr ⟨tm,td⟩)
      _ (mem_inter.mpr ⟨qm,qd⟩)
    exact qk (tq ▸ sx.2.1)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (Z ∩ K).card by omega)
  obtain ⟨sz,sk⟩ := mem_inter.mp hs
  have so : s ∉ M := by
    intro h
    have st := card_le_one.mp (lc.overlap lm km) _ (mem_inter.mpr ⟨sk,h⟩)
      _ (mem_inter.mpr ⟨sx.2.1,tm⟩)
    exact (g.swap.outside td).2.2.2.2 (st ▸ sz)
  have cover {J} (lj : IsLine X J) (mj : M ≠ J) (sj : (Z ∩ J).card = 4) : s ∈ J := by
    by_contra sj'
    have hit : ¬ Disjoint (Z ∩ J) f :=
      fun gap => g.two_maximal v w cap (mem_filter.mp hf).2.1.le cf two mix lm lj mj sm sj am gap
    obtain ⟨p,hp,pf⟩ := not_disjoint_iff.mp hit
    obtain ⟨pz,pj⟩ := mem_inter.mp hp
    have fk : f ≠ K := fun h => tf (h.symm ▸ sx.2.1)
    obtain ⟨Q,dq,nx,van⟩ := g.second_hit v xc yc ne sx.1 sy.1
      (mem_erase.mpr ⟨fk,fx⟩) (mem_erase.mpr ⟨fk,fy⟩)
    have many : 2 < ((Z ∩ J) \ f).card := by
      have jf : J ≠ f := by
        have h : (Z ∩ f).card = 2 := (mem_filter.mp hf).2.1
        rintro rfl;omega
      have h := card_sdiff_add_card_inter (Z ∩ J) f
      have lim' := (card_le_card (show Z ∩ J ∩ f ⊆ J ∩ f from
        inter_subset_inter inter_subset_right (Subset.refl _))).trans (lj.overlap ((v _ xc).1.2.1 _ fx) jf)
      omega
    have zero (r) (hr : r ∈ (Z ∩ J) \ f) : valAt r Q = 0 := by
      obtain ⟨h,rf⟩ := mem_sdiff.mp hr
      obtain ⟨rz,rj⟩ := mem_inter.mp h
      exact van _ rz (fun rk => sj' ((card_le_one.mp one.le _ (mem_inter.mpr ⟨rz,rk⟩)
        _ (mem_inter.mpr ⟨sz,sk⟩)) ▸ rj)) rf
    have atp := (peel (n := 1) lj (sdiff_subset.trans inter_subset_right) dq many zero).1 p pj
    have size : (Z ∩ K ∪ (Z ∩ f).erase p).card ≤ 2 := by
      have r : (Z ∩ f).card = 2 := (mem_filter.mp hf).2.1
      have h := card_union_le (Z ∩ K) ((Z ∩ f).erase p)
      rw [card_erase_of_mem (mem_inter.mpr ⟨pz,pf⟩)] at h
      omega
    apply g.no_eight Q dq (fun e => nx (by rw [e,map_zero])) _ size
    intro r rz ro
    by_cases eq : r = p
    · rw [eq];exact atp
    exact van _ rz (fun rk => ro (mem_union_left _ (mem_inter.mpr ⟨rz,rk⟩)))
      (fun rf => ro (mem_union_right _ (mem_erase.mpr ⟨eq,mem_inter.mpr ⟨rz,rf⟩⟩)))
  have sn' := cover ln mn sn
  have sr' := cover lr mr sr
  exact ⟨t,td,tm,s,mem_inter.mpr ⟨mem_inter.mpr ⟨sz,sn'⟩,sr'⟩,
    K,lc,sx.2.1,sk,eq_of_subset_of_card_le sub (by omega)⟩

theorem Frame.only_skipping (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7) (U : UniformSix X c d Z S)
    (lm : IsLine X M) (ln : IsLine X N) (lr : IsLine X R)
    (mn : M ≠ N) (mr : M ≠ R) (nr : N ≠ R)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4) (sr : (Z ∩ R).card = 4)
    (hf : f ∈ doubles6 c d Z S) (am : Disjoint (Z ∩ M) f)
    (hh : H ∈ doubles6 c d Z S) (ah : Disjoint (Z ∩ M) H) : f = H := by
  obtain ⟨t,td,tm,s,hs,K,lk,tk,sk,kf⟩ :=
    g.double_token v w cap U hf lm sm am ln lr mn mr sn sr
  obtain ⟨u,ud,um,r,hr,L,ll,ul,rl,lh⟩ :=
    g.double_token v w cap U hh lm sm ah ln lr mn mr sn sr
  have md : M ≠ d := by
    intro eq
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
    exact (g.swap.outside (eq ▸ (mem_inter.mp hp).2)).2.2.2.2 (mem_inter.mp hp).1
  have ut := card_le_one.mp (lm.overlap g.ld md) _ (mem_inter.mpr ⟨um,ud⟩)
    _ (mem_inter.mpr ⟨tm,td⟩)
  subst u
  have rs := card_le_one.mp (ln.overlap lr nr)
    _ (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hr).1).2,(mem_inter.mp hr).2⟩)
    _ (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hs).1).2,(mem_inter.mp hs).2⟩)
  subst r
  have kl : K = L := by
    by_contra ne
    have st := card_le_one.mp (lk.overlap ll ne) _ (mem_inter.mpr ⟨sk,rl⟩)
      _ (mem_inter.mpr ⟨tk,ul⟩)
    exact (g.swap.outside td).2.2.2.2 (st ▸ (mem_inter.mp (mem_inter.mp hs).1).1)
  subst L
  obtain ⟨_,cf,_,cc,dd⟩ := g.double_info v w U hf
  obtain ⟨x,fx⟩ := card_pos.mp (show 0 < (Users c S f).card by omega)
  have hx : x ∈ Users c S H := by rw [lh,← kf];exact fx
  obtain ⟨xc,sx⟩ := mem_filter.mp fx
  obtain ⟨_,xa,xb,xd,xz⟩ := g.outside xc
  have cov := (v _ xc).1
  have no := (g.mark_clean v w cap cf cc (card_pos.mp (by omega)) fx lm sm am).1
  obtain ⟨⟨p,pc,pm,pn,pf⟩,q,qd,qm,_,qf⟩ := g.double_outside v w U hf lm sm am
  have ph := g.marked_away v w U hh lm sm pc pm
  have qh : q ∉ H := by
    obtain ⟨j,jd,jm,_,jh⟩ := (g.double_outside v w U hh lm sm ah).2
    have qj := card_le_one.mp (lm.overlap g.ld md) _ (mem_inter.mpr ⟨qm,qd⟩)
      _ (mem_inter.mpr ⟨jm,jd⟩)
    exact fun e => jh (qj ▸ e)
  by_contra ne
  have hf' : H ∈ (S x).erase f := mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp hx).2⟩
  let B := insert p (insert q (Z ∩ M))
  have size : B.card = 6 := by
    have one : p ∉ insert q (Z ∩ M) := by
      intro h
      rcases mem_insert.mp h with rfl|h
      · exact (g.outside pc).2.2.2.1 qd
      exact (g.outside pc).2.2.2.2 (mem_inter.mp h).1
    have two : q ∉ Z ∩ M := fun h => (g.swap.outside qd).2.2.2.2 (mem_inter.mp h).1
    unfold B
    rw [card_insert_of_notMem one,card_insert_of_notMem two,sm]
  have inM : B ⊆ M := insert_subset pm (insert_subset qm inter_subset_right)
  have sub : B ⊆ M ∩ (((S x).erase f).erase H).biUnion id := by
    intro u hu
    have um := inM hu
    have aux : u ∉ f ∧ u ≠ x ∧ u ∉ H := by
      rcases mem_insert.mp hu with rfl | h
      · exact ⟨pf,fun e => pn (e.symm ▸ fx),ph⟩
      rcases mem_insert.mp h with rfl | h
      · exact ⟨qf,fun e => xd (e ▸ qd),qh⟩
      exact ⟨disjoint_left.mp am h,fun e => xz (e ▸ (mem_inter.mp h).1),disjoint_left.mp ah h⟩
    obtain ⟨J,hj,uj⟩ := mem_biUnion.mp ((erased cov (lm.sub um) aux.1).mpr aux.2.1)
    refine mem_inter.mpr ⟨um,mem_biUnion.mpr ⟨J,mem_erase.mpr ⟨?_,hj⟩,uj⟩⟩
    exact fun e => aux.2.2 (e ▸ uj)
  have lim := (card_le_card sub).trans (counted cov lm no ((erase_subset _ _).trans (erase_subset _ _)))
  rw [card_erase_of_mem hf',card_erase_of_mem sx,cov.1,size] at lim
  omega

end
end OMA.S_g_gasca_maeztu_7.Sparse
namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

def spans6 (Z M N R : Finset Point) (L : Finset Point) : Prop :=
  ((Z ∩ M ∩ N) ∩ L).Nonempty ∧ ((Z ∩ R) ∩ L).Nonempty

theorem Frame.spans_bound (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S) (U : UniformSix X c d Z S)
    (lm : IsLine X M) (ln : IsLine X N) (lr : IsLine X R)
    (mn : M ≠ N) (mr : M ≠ R) (nr : N ≠ R)
    (sm : (Z ∩ M).card = 4) (sn : (Z ∩ N).card = 4) (sr : (Z ∩ R).card = 4) :
    ((doubles6 c d Z S).filter (spans6 Z M N R)).card ≤ 2 := by
  obtain ⟨t,ht,u,hu,s,hs,_,group⟩ := g.three_nodes lm ln lr mn mr nr sm sn sr
  obtain ⟨tm,tn⟩ := mem_inter.mp ht
  obtain ⟨tz,tm⟩ := mem_inter.mp tm
  have tr : t ∉ R := fun h => g.no_concurrence lm ln lr mn mr nr sm sn sr tz tm tn h
  let D := (doubles6 c d Z S).filter (spans6 Z M N R)
  have mark {L} (hl : L ∈ D) : t ∈ L ∧ (u ∈ L ∨ s ∈ L) := by
    obtain ⟨hd,⟨p,hp⟩,q,hq⟩ := mem_filter.mp hl
    have line := (g.double_info v w U hd).1
    have sz : (Z ∩ L).card = 2 := (mem_filter.mp hd).2.1
    obtain ⟨pm,pl⟩ := mem_inter.mp hp
    obtain ⟨hpn,pn⟩ := mem_inter.mp pm
    have pt := card_le_one.mp (lm.overlap ln mn) _ (mem_inter.mpr ⟨(mem_inter.mp hpn).2,pn⟩)
      _ (mem_inter.mpr ⟨tm,tn⟩)
    subst p
    obtain ⟨qr,ql⟩ := mem_inter.mp hq
    have qt : q ≠ t := fun e => tr (e ▸ (mem_inter.mp qr).2)
    have gap : q ∉ M ∪ N := by
      intro h
      apply qt
      rcases mem_union.mp h with qm | qn
      · have ne : L ≠ M := by rintro rfl;omega
        exact card_le_one.mp (line.overlap lm ne) _ (mem_inter.mpr ⟨ql,qm⟩)
          _ (mem_inter.mpr ⟨pl,tm⟩)
      have ne : L ≠ N := by rintro rfl;omega
      exact card_le_one.mp (line.overlap ln ne) _ (mem_inter.mpr ⟨ql,qn⟩)
        _ (mem_inter.mpr ⟨pl,tn⟩)
    have hq' : q ∈ group3 Z M N R := mem_union_right _ (mem_sdiff.mpr ⟨qr,gap⟩)
    rw [group,mem_insert,mem_insert,mem_singleton] at hq'
    exact ⟨pl,(hq'.resolve_left qt).elim (fun e => Or.inl (e ▸ ql)) (fun e => Or.inr (e ▸ ql))⟩
  have one (p : Point) (hp : p ∈ (Z ∩ R) \ (M ∪ N)) :
      (D.filter fun L => p ∈ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro L hl K hk
    obtain ⟨hL,pl⟩ := mem_filter.mp hl
    obtain ⟨hK,pk⟩ := mem_filter.mp hk
    by_contra ne
    have ll := (g.double_info v w U (mem_filter.mp hL).1).1
    have lk := (g.double_info v w U (mem_filter.mp hK).1).1
    have pt := card_le_one.mp (ll.overlap lk ne) _ (mem_inter.mpr ⟨pl,pk⟩)
      _ (mem_inter.mpr ⟨(mark hL).1,(mark hK).1⟩)
    exact tr (pt ▸ (mem_inter.mp (mem_sdiff.mp hp).1).2)
  have sub : D ⊆ (D.filter fun L => u ∈ L) ∪ (D.filter fun L => s ∈ L) := by
    intro L hl
    rcases (mark hl).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hl,h⟩)
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add (one u hu) (one s hs))

theorem covers_three (size : (Z ∩ L).card = 2)
    (am : ¬ Disjoint (Z ∩ M) L) (an : ¬ Disjoint (Z ∩ N) L)
    (ar : ¬ Disjoint (Z ∩ R) L) :
    spans6 Z M N R L ∨ spans6 Z M R N L ∨ spans6 Z N R M L := by
  obtain ⟨p,hp,pl⟩ := not_disjoint_iff.mp am
  obtain ⟨q,hq,ql⟩ := not_disjoint_iff.mp an
  obtain ⟨t,ht,tl⟩ := not_disjoint_iff.mp ar
  by_cases pq : p = q
  · subst q
    exact Or.inl ⟨⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨hp,(mem_inter.mp hq).2⟩,pl⟩⟩,
      ⟨t,mem_inter.mpr ⟨ht,tl⟩⟩⟩
  have eq : ({p,q} : Finset Point) = Z ∩ L :=
    eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp).1,pl⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hq).1,ql⟩))) (by rw [size,card_pair pq])
  have tt : t ∈ ({p,q} : Finset Point) := by rw [eq];exact mem_inter.mpr ⟨(mem_inter.mp ht).1,tl⟩
  rw [mem_insert,mem_singleton] at tt
  rcases tt with rfl | rfl
  · exact Or.inr (Or.inl ⟨⟨_,mem_inter.mpr ⟨mem_inter.mpr ⟨hp,(mem_inter.mp ht).2⟩,pl⟩⟩,
      ⟨q,mem_inter.mpr ⟨hq,ql⟩⟩⟩)
  exact Or.inr (Or.inr ⟨⟨_,mem_inter.mpr ⟨mem_inter.mpr ⟨hq,(mem_inter.mp ht).2⟩,ql⟩⟩,
    ⟨p,mem_inter.mpr ⟨hp,pl⟩⟩⟩)

theorem Frame.opposite_away (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S) (U : UniformSix X c d Z S)
    (hf : f ∈ doubles6 c d Z S) (lm : IsLine X M) (sm : (Z ∩ M).card = 4)
    (pc : p ∈ d) (pm : p ∈ M) : p ∉ f := by
  intro pf
  obtain ⟨lf,_,_,_,_⟩ := g.double_info v w U hf
  have fm : f ≠ M := by
    have h : (Z ∩ f).card = 2 := (mem_filter.mp hf).2.1
    rintro rfl
    omega
  have am : Disjoint (Z ∩ M) f := by
    apply disjoint_left.mpr
    intro t ht tf
    obtain ⟨tz,tm⟩ := mem_inter.mp ht
    have tp := card_le_one.mp (lf.overlap lm fm) _ (mem_inter.mpr ⟨tf,tm⟩)
      _ (mem_inter.mpr ⟨pf,pm⟩)
    exact (g.swap.outside pc).2.2.2.2 (tp ▸ tz)
  obtain ⟨q,qc,qm,_,qf⟩ := (g.double_outside v w U hf lm sm am).2
  have cm : d ≠ M := by
    intro eq
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z ∩ M).card by omega)
    exact (g.swap.outside (eq.symm ▸ (mem_inter.mp ht).2)).2.2.2.2 (mem_inter.mp ht).1
  have pq := card_le_one.mp (g.ld.overlap lm cm) _ (mem_inter.mpr ⟨pc,pm⟩)
    _ (mem_inter.mpr ⟨qc,qm⟩)
  exact qf (pq ▸ pf)

theorem Frame.nine_ordered (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (U : UniformSix X c d Z S) : ∀ M, IsLine X M → (Z ∩ M).card = 4 →
    let D := doubles6 c d Z S
    D.card ≤ 9 ∧ (9 ≤ D.card → ∃ p ∈ c, p ∈ M ∧ ∃ q ∈ d, q ∈ M ∧
      ∀ L ∈ D, p ∉ L ∧ q ∉ L) := by
  intro M lm sm
  obtain ⟨N,R,ln,lr,mn,mr,nr,sn,sr⟩ :
      ∃ N R, IsLine X N ∧ IsLine X R ∧ M ≠ N ∧ M ≠ R ∧ N ≠ R ∧
      (Z ∩ N).card = 4 ∧ (Z ∩ R).card = 4 := by
    obtain ⟨A,B,C,la,lb,lc,ab,ac,bc,sa,sb,sc⟩ := g.triad
    by_cases e : M = A
    · subst M; exact ⟨B,C,lb,lc,ab,ac,bc,sb,sc⟩
    by_cases h : M = B
    · subst M; exact ⟨A,C,la,lc,ab.symm,bc,ac,sa,sc⟩
    exact ⟨A,B,la,lb,e,h,ab,sa,sb⟩
  let D := doubles6 c d Z S
  let A := fun B : Finset Point => D.filter fun L => Disjoint (Z ∩ B) L
  let B := fun F G H : Finset Point => D.filter (spans6 Z F G H)
  have small {F G H} (lf : IsLine X F) (lg : IsLine X G) (lh : IsLine X H)
      (fg : F ≠ G) (fh : F ≠ H) (gh : G ≠ H)
      (sf : (Z ∩ F).card = 4) (sg : (Z ∩ G).card = 4) (sh : (Z ∩ H).card = 4) :
      (A F).card ≤ 1 := by
    apply card_le_one.mpr
    intro L hl K hk
    obtain ⟨hd,am⟩ := mem_filter.mp hl
    obtain ⟨kd,ak⟩ := mem_filter.mp hk
    exact g.only_skipping v w cap U lf lg lh fg fh gh sf sg sh hd am kd ak
  have am := small lm ln lr mn mr nr sm sn sr
  have an := small ln lm lr mn.symm nr mr sn sm sr
  have ar := small lr lm ln mr.symm nr.symm mn sr sm sn
  have bm : (B M N R).card ≤ 2 := g.spans_bound v w U lm ln lr mn mr nr sm sn sr
  have bn : (B M R N).card ≤ 2 := g.spans_bound v w U lm lr ln mr mn nr.symm sm sr sn
  have br : (B N R M).card ≤ 2 := g.spans_bound v w U ln lr lm nr mn.symm mr.symm sn sr sm
  have sub : D ⊆ (A M ∪ A N ∪ A R) ∪ (B M N R ∪ B M R N ∪ B N R M) := by
    intro L hl
    by_cases h : Disjoint (Z ∩ M) L
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,h⟩)))
    by_cases k : Disjoint (Z ∩ N) L
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,k⟩)))
    by_cases j : Disjoint (Z ∩ R) L
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,j⟩))
    apply mem_union_right
    rcases covers_three (mem_filter.mp hl).2.1 h k j with hh | hh | hh
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,hh⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,hh⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hl,hh⟩)
  have lim := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le (A M) (A N)
  have := card_union_le (A M ∪ A N) (A R)
  have := card_union_le (B M N R) (B M R N)
  have := card_union_le (B M N R ∪ B M R N) (B N R M)
  refine ⟨show D.card ≤ 9 by omega,?_⟩
  intro high
  change 9 ≤ D.card at high
  obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (A M).card by omega)
  obtain ⟨hd,away⟩ := mem_filter.mp hl
  obtain ⟨⟨p,pc,pm,_,_⟩,q,qd,qm,_,_⟩ := g.double_outside v w U hd lm sm away
  exact ⟨p,pc,pm,q,qd,qm,fun _ hk => ⟨g.marked_away v w U hk lm sm pc pm,
    g.opposite_away v w U hk lm sm qd qm⟩⟩

theorem Frame.rich_marks (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (shape : SharedShape c d Z S)
    (light : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card ≤ 2)
    (enough : 9 ≤ (((c ∪ d).biUnion S).filter fun L =>
      (Z ∩ L).card = 2 ∧ 2 ≤ (Users c S L).card).card)
    (full : ∀ L ∈ (c ∪ d).biUnion S, (Z ∩ L).card = 2 →
      2 ≤ (Users c S L).card → (Users c S L).card = 2 ∧ (Users d S L).card = 2) :
    let T := (c ∪ d).biUnion S
    ∃ D ⊆ T, D.card = 9 ∧ (∀ L ∈ D, (Users c S L).card = 2) ∧
    ∃ P ⊆ c, P.card = 3 ∧ ∃ Q ⊆ d, Q.card = 3 ∧
      (∀ L ∈ D, Disjoint P L ∧ Disjoint Q L) ∧
      (∀ L ∈ T, (P ∩ L).Nonempty → (Q ∩ L).Nonempty → (Users c S L).card ≤ 1) ∧
      (∀ p ∈ P, ∃ q ∈ Q, ∀ L ∈ T, p ∈ L → q ∉ L) := by
  obtain ⟨M,N,R,lm,ln,lr,mn,mr,nr,sm,sn,sr⟩ := g.triad
  have U : UniformSix X c d Z S := ⟨shape,light,full⟩
  have all := g.nine_ordered v w cap U
  have high : 9 ≤ (doubles6 c d Z S).card := enough
  refine ⟨doubles6 c d Z S,filter_subset ..,le_antisymm (all _ lm sm).1 high,
    fun _ h => (g.double_info v w U h).2.2.2.1,?_⟩
  obtain ⟨p,pc,pm,q,qd,qm,moff⟩ := (all M lm sm).2 high
  obtain ⟨r,rc,rn,s,sd,sn',noff⟩ := (all N ln sn).2 high
  obtain ⟨t,tc,tr,u,ud,ur,roff⟩ := (all R lr sr).2 high
  let P : Finset Point := {p,r,t}
  let Q : Finset Point := {q,s,u}
  have cp : P ⊆ c := insert_subset pc (insert_subset rc (singleton_subset_iff.mpr tc))
  have dq : Q ⊆ d := insert_subset qd (insert_subset sd (singleton_subset_iff.mpr ud))
  have diff {A B : Finset Point} {e i : Point}
      (la : IsLine X A) (lb : IsLine X B) (ab : A ≠ B)
      (sa : (Z ∩ A).card = 4) (sb : (Z ∩ B).card = 4)
      (ea : e ∈ A) (ib : i ∈ B) (ez : e ∉ Z) : e ≠ i := by
    rintro rfl
    obtain ⟨j,hj⟩ := g.cross la lb ab sa sb
    obtain ⟨ja,jb⟩ := mem_inter.mp hj
    have je := card_le_one.mp (la.overlap lb ab) _ (mem_inter.mpr ⟨(mem_inter.mp ja).2,jb⟩)
      _ (mem_inter.mpr ⟨ea,ib⟩)
    exact ez (je ▸ (mem_inter.mp ja).1)
  have np : P.card = 3 := by
    have pr := diff lm ln mn sm sn pm rn (g.outside pc).2.2.2.2
    have pt := diff lm lr mr sm sr pm tr (g.outside pc).2.2.2.2
    have rt := diff ln lr nr sn sr rn tr (g.outside rc).2.2.2.2
    unfold P
    rw [card_insert_of_notMem (by simp [pr,pt]),card_pair rt]
  have nq : Q.card = 3 := by
    have qs := diff lm ln mn sm sn qm sn' (g.swap.outside qd).2.2.2.2
    have qu := diff lm lr mr sm sr qm ur (g.swap.outside qd).2.2.2.2
    have su := diff ln lr nr sn sr sn' ur (g.swap.outside sd).2.2.2.2
    unfold Q
    rw [card_insert_of_notMem (by simp [qs,qu]),card_pair su]
  have pair (i) (hi : i ∈ P) : ∃ j ∈ Q, ∃ A, IsLine X A ∧ (Z ∩ A).card = 4 ∧
      i ∈ A ∧ j ∈ A := by
    simp only [P,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact ⟨q,by simp [Q],M,lm,sm,pm,qm⟩
    · exact ⟨s,by simp [Q],N,ln,sn,rn,sn'⟩
    exact ⟨u,by simp [Q],R,lr,sr,tr,ur⟩
  have line (L) (h : L ∈ (c ∪ d).biUnion S) : IsLine X L := by
    obtain ⟨i,hi,li⟩ := mem_biUnion.mp h
    rcases mem_union.mp hi with ic | id'
    · exact (v _ ic).1.2.1 _ li
    exact (w _ id').1.2.1 _ li
  refine ⟨P,cp,np,Q,dq,nq,?_,?_,?_⟩
  · intro L hl
    constructor
    · apply disjoint_left.mpr
      intro i hi h
      simp only [P,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact (moff L hl).1 h
      · exact (noff L hl).1 h
      exact (roff L hl).1 h
    apply disjoint_left.mpr
    intro i hi h
    simp only [Q,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (moff L hl).2 h
    · exact (noff L hl).2 h
    exact (roff L hl).2 h
  · intro L hl hP _
    obtain ⟨i,hi⟩ := hP
    obtain ⟨ip,il⟩ := mem_inter.mp hi
    obtain ⟨_,_,A,la,sa,ia,_⟩ := pair i ip
    have ic := cp ip
    have ll := line L hl
    have low := light _ hl
    have al : A ≠ L := by rintro rfl;omega
    have gap : Disjoint (Z ∩ A) L := by
      apply disjoint_left.mpr
      intro j hj jl
      obtain ⟨jz,ja⟩ := mem_inter.mp hj
      have ji := card_le_one.mp (la.overlap ll al) _ (mem_inter.mpr ⟨ja,jl⟩)
        _ (mem_inter.mpr ⟨ia,il⟩)
      exact (g.outside ic).2.2.2.2 (ji ▸ jz)
    by_contra! big
    have bound := (g.user_bound v L).1
    have two : (Users c S L).card = 2 := by
      by_cases h : (Z ∩ L).card = 2
      · exact (full _ hl h (by omega)).1
      omega
    have cl : (c ∩ L).card = 1 := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Z ∩ L).card by omega)
      have ne : c ≠ L := fun e => (g.outside (e.symm ▸ (mem_inter.mp hj).2)).2.2.2.2
        (mem_inter.mp hj).1
      exact le_antisymm (g.lc.overlap ll ne) (card_pos.mpr ⟨i,mem_inter.mpr ⟨ic,il⟩⟩)
    obtain ⟨j,jc,ja,_,jl⟩ := g.must_mark v cl two la sa gap
    have ca : c ≠ A := by
      intro e
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z ∩ A).card by omega)
      exact (g.outside (e.symm ▸ (mem_inter.mp hz).2)).2.2.2.2 (mem_inter.mp hz).1
    have ij := card_le_one.mp (g.lc.overlap la ca) _ (mem_inter.mpr ⟨ic,ia⟩)
      _ (mem_inter.mpr ⟨jc,ja⟩)
    exact jl (ij ▸ il)
  intro i hi
  obtain ⟨j,hj,A,la,sa,ia,ja⟩ := pair i hi
  refine ⟨j,hj,?_⟩
  intro L hl il jl
  have low := light _ hl
  have al : A ≠ L := by rintro rfl;omega
  have ij := card_le_one.mp (la.overlap (line L hl) al) _ (mem_inter.mpr ⟨ia,il⟩)
    _ (mem_inter.mpr ⟨ja,jl⟩)
  exact disjoint_left.mp g.cd (cp hi) (ij.symm ▸ dq hj)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {t u : Point}

/-- On the ten residual nodes plus five samples of c, a quartic is determined.
In particular a quartic vanishing on all residual samples but z and on the
three spare roots of z's cubic is a linear multiple of that cubic. -/
theorem Frame.interpolate_mixed (g : Frame X a b c d Z)
    (hz : z ∈ Z) (xc : x ∈ c) (ne : t ≠ x)
    (cf : (c ∩ f).card = 1)
    (q : DSpace 3) (nz : valAt z q.val ≠ 0) (nx : valAt x q.val ≠ 0)
    (off : ∀ p ∈ Z, p ≠ z → valAt p q.val = 0)
    (sp : ∀ p ∈ c, p ∉ f → p ≠ x → p ≠ t → valAt p q.val = 0)
    (P : Curve) (dp : P.totalDegree ≤ 4)
    (van : ∀ p ∈ Z, p ≠ z → valAt p P = 0)
    (vc : ∀ p ∈ c, p ∉ f → p ≠ x → valAt p P = 0)
    (tc : t ∈ c) : ∃ L : Curve, L.totalDegree ≤ 1 ∧ P = L * q.val := by
  obtain ⟨R,dr,rt,rx⟩ := line_separates_two ne
  obtain ⟨u,good⟩ := eqs_exist X
  have sub : Z ⊆ X := by rw [g.residual];exact sdiff_subset
  let H := form (u c)
  have hc (p) (pc : p ∈ c) : valAt p H = 0 := (good.mem g.lc (g.lc.sub pc)).mpr pc
  have hZ (p) (pz : p ∈ Z) : valAt p H ≠ 0 := fun h =>
    (g.outside ((good.mem g.lc (sub pz)).mp h)).2.2.2.2 pz
  let α := valAt x P / (valAt x R * valAt x q.val)
  let β := (valAt z P / valAt z q.val - α * valAt z R) / valAt z H
  let L : Curve := C α * R + C β * H
  have dl : L.totalDegree ≤ 1 := by
    refine (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add];exact dr)
    exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add];exact form_degree _)
  have evalL (p : Point) : valAt p L = α * valAt p R + β * valAt p H := by
    simp [L,valAt]
  have atX : valAt x L * valAt x q.val = valAt x P := by
    rw [evalL,hc _ xc,mul_zero,add_zero,mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero rx nx)
  have atZ : valAt z L * valAt z q.val = valAt z P := by
    rw [evalL,show β * valAt z H = valAt z P / valAt z q.val - α * valAt z R from div_mul_cancel₀ _ (hZ z hz),add_comm,sub_add_cancel,
      div_mul_cancel₀ _ nz]
  let D := P - L * q.val
  have dd : D.totalDegree ≤ 4 := (totalDegree_sub ..).trans
    (max_le dp ((totalDegree_mul ..).trans (Nat.add_le_add dl (deg_mem q))))
  have cc (p) (hp : p ∈ c \ f) : valAt p D = 0 := by
    obtain ⟨pc,pf⟩ := mem_sdiff.mp hp
    unfold D
    rw [map_sub,map_mul,sub_eq_zero]
    by_cases e : p = x
    · rw [e,atX]
    rw [vc p pc pf e]
    by_cases et : p = t
    · rw [et,evalL,rt,hc _ tc,mul_zero,mul_zero,add_zero,zero_mul]
    rw [sp p pc pf e et,mul_zero]
  have zz (p) (pz : p ∈ Z) : valAt p D = 0 := by
    unfold D
    rw [map_sub,map_mul,sub_eq_zero]
    by_cases e : p = z
    · rw [e,atZ]
    rw [off _ pz e,van _ pz e,mul_zero]
  have size : 4 < (c \ f).card := by
    have := card_sdiff_add_card_inter c f
    have := g.nc
    omega
  obtain ⟨B,eq⟩ := line_dvd_zeros (good c g.lc).1 dd size
    (fun p hp => (form_through ..).mp (hc p (mem_sdiff.mp hp).1)) cc
  change D = H * B at eq
  refine ⟨L,dl,sub_eq_zero.mp ?_⟩
  change D = 0
  rw [eq]
  by_cases b0 : B = 0
  · rw [b0,mul_zero]
  have db : B.totalDegree ≤ 3 := by
    rw [eq,totalDegree_mul_of_isDomain (form_ne_zero (good c g.lc).1) b0,
      form_deg (good c g.lc).1] at dd
    omega
  let b' : DSpace 3 := ⟨B,(mem_restrictTotalDegree _ _ _).mpr db⟩
  have bv : samples Z 3 b' = 0 := by
    funext p
    change valAt p.val B = 0
    have h := zz p.val p.property
    rw [eq,map_mul,mul_eq_zero] at h
    exact h.resolve_left (hZ p.val p.property)
  exact (b0 (congrArg Subtype.val (g.unique (bv.trans (map_zero _).symm)))).elim

theorem Frame.mixed_roots (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (hz : z ∈ Z) (hit : z ∈ f)
    (zf : (Z ∩ f).card = 1) (cf : (c ∩ f).card = 1) (two : (Users c S f).card = 2)
    (mix : (Users d S f).Nonempty) : ThreeRoots Z d z := by
  intro q nz off
  obtain ⟨x,t,ne,xt⟩ := card_eq_two.mp two
  have hx : x ∈ Users c S f := by rw [xt];simp
  have ht : t ∈ Users c S f := by rw [xt];simp
  obtain ⟨xc,fx⟩ := mem_filter.mp hx
  obtain ⟨tc,_⟩ := mem_filter.mp ht
  obtain ⟨y,hy⟩ := mix
  obtain ⟨yd,fy⟩ := mem_filter.mp hy
  obtain ⟨P,dp,ny,van⟩ := mixed_core g v w xc yd fx fy
  have zq : q ∈ I (Z \ f) 3 := mem_I.mpr fun p hp =>
    off _ (mem_sdiff.mp hp).1 (fun e => (mem_sdiff.mp hp).2 (e.symm ▸ hit))
  have zeros := (g.user_bound v f).2 (by omega) q zq
  have nx : valAt x q.val ≠ 0 := by
    intro bad
    have ns : x ∉ spare c S f := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hx)
    have ss : insert x (spare c S f) ⊆ c := insert_subset xc sdiff_subset
    have many := g.cubic hz nz off ss (by
      intro p hp
      rcases mem_insert.mp hp with rfl | h
      · exact bad
      obtain ⟨pc,po⟩ := mem_sdiff.mp h
      exact zeros p pc (fun e => po (mem_union_right _ e)) (fun e => po (mem_union_left _ e)))
    rw [card_insert_of_notMem ns,g.spare_three v cf two] at many
    omega
  have sp (p) (pc : p ∈ c) (pf : p ∉ f) (px : p ≠ x) (pt : p ≠ t) : valAt p q.val = 0 := by
    apply zeros p pc pf
    rw [xt,mem_insert,mem_singleton]
    exact fun h => h.elim px pt
  have vz (p) (pz : p ∈ Z) (pn : p ≠ z) : valAt p P = 0 := by
    have px : p ≠ x := fun e => (g.outside xc).2.2.2.2 (e ▸ pz)
    have py : p ≠ y := fun e => (g.swap.outside yd).2.2.2.2 (e ▸ pz)
    have pf : p ∉ f := fun h => pn (card_le_one.mp zf.le _ (mem_inter.mpr ⟨pz,h⟩)
      _ (mem_inter.mpr ⟨hz,hit⟩))
    rw [g.residual] at pz
    obtain ⟨pX,po⟩ := mem_sdiff.mp pz
    simp only [mem_union,not_or] at po
    exact van _ pX po.1.1 po.1.2 pf px py
  have vc (p) (pc : p ∈ c) (pf : p ∉ f) (px : p ≠ x) : valAt p P = 0 := by
    obtain ⟨pX,pa,pb,pd,_⟩ := g.outside pc
    exact van _ pX pa pb pf px (fun e => pd (e.symm ▸ yd))
  obtain ⟨L,dl,mul⟩ := g.interpolate_mixed hz xc ne.symm cf q nz nx off sp P dp vz vc tc
  rw [mul,map_mul] at ny
  have nl := left_ne_zero_of_mul ny
  let A := (d \ f).erase y
  have many : 4 ≤ A.card := by
    have b := g.ld.overlap ((v x xc).1.2.1 f fx) (fun e => (v x xc).2.2.2 (e.symm ▸ fx))
    have h := card_sdiff_add_card_inter d f
    have := g.nd
    have pos : y ∈ d \ f := mem_sdiff.mpr ⟨yd,avoid_user w yd fy⟩
    unfold A
    rw [card_erase_of_mem pos]
    omega
  let B := A.filter fun p => valAt p L = 0
  have sub : B ⊆ A := filter_subset ..
  have ad : A ⊆ d := (erase_subset ..).trans sdiff_subset
  have small : B.card ≤ 1 := by
    by_contra! big
    exact nl ((peel (n := 0) g.ld (sub.trans ad) dl big (fun p hp => (mem_filter.mp hp).2)).1 _ yd)
  have wd : A \ B ⊆ d := sdiff_subset.trans ad
  have zero (p) (hp : p ∈ A \ B) : valAt p q.val = 0 := by
    obtain ⟨pa,pb⟩ := mem_sdiff.mp hp
    obtain ⟨py,hd⟩ := mem_erase.mp pa
    obtain ⟨pd,pf⟩ := mem_sdiff.mp hd
    obtain ⟨pX,pna,pnb,pc,_⟩ := g.swap.outside pd
    have h := van p pX pna pnb pf (fun e => pc (e.symm ▸ xc)) py
    rw [mul,map_mul,mul_eq_zero] at h
    exact h.resolve_left (fun e => pb (mem_filter.mpr ⟨pa,e⟩))
  refine ⟨_,wd,le_antisymm (g.swap.cubic hz nz off wd zero) ?_,zero⟩
  rw [card_sdiff_of_subset sub]
  omega

theorem Frame.mixed_single (g : Frame X a b c d Z)
    (v : Fits X a b c d S) (w : Fits X a b d c S)
    (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (zf : (Z ∩ f).card = 1) (cf : (c ∩ f).card = 1)
    (mix : (Users d S f).Nonempty) : (Users c S f).card ≤ 1 := by
  by_contra! big
  have two : (Users c S f).card = 2 := by
    have := (g.user_bound v f).1
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z ∩ f).card by omega)
  obtain ⟨zz,hit⟩ := mem_inter.mp hz
  have roots := g.mixed_roots v w zz hit zf cf two mix
  have all (M) (lm : IsLine X M) (sm : (Z ∩ M).card = 4) : z ∈ M :=
    g.single_on v w cap zz roots zf hit cf two mix lm sm
  obtain ⟨M,N,R,lm,ln,lr,mn,mr,nr,sm,sn,sr⟩ := g.triad
  exact g.no_concurrence lm ln lr mn mr nr sm sn sr zz (all M lm sm) (all N ln sn) (all R lr sr)

end
end OMA.S_g_gasca_maeztu_7.Sparse

namespace OMA.S_g_gasca_maeztu_7.Sparse
noncomputable section
open Finset MvPolynomial Module ThreeSeven
open scoped Classical

variable {X a b c d Z f H L K M N R : Finset Point} {S : Point → Finset (Finset Point)}
  {x y z p r s : Point}

variable {A : Finset Point}
theorem Frame.ordered_exclusion (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (shape : SharedShape c d Z S) (small : A.card ≤ 2)
    (few : Few c d Z S A) (side : GoodSide c d Z S) : False := by
  have light (L) (hl : L ∈ (c ∪ d).biUnion S) : (Z ∩ L).card ≤ 2 := by
    by_cases h : 2 ≤ (Z ∩ L).card
    · exact (few L hl h).1.le
    omega
  obtain ⟨D,_,nine,users,P,pc,np,Q,qd,nq,sep,each,gap⟩ :=
    g.rich_marks v w cap shape light (g.enough v w small few side) side
  refine g.arbitrary_budget v w pc np qd nq nine users sep (fun L hl _ => each L hl) ?_
  intro p hp
  obtain ⟨q,hq,h⟩ := gap p hp
  exact ⟨q,hq,fun L hl _ => h L hl⟩

theorem Frame.three_heavy (g : Frame X a b c d Z) (v : Fits X a b c d S)
    (w : Fits X a b d c S) (cap : ∀ l, IsLine X l → l.card ≤ 7)
    (m : Mild c d Z S) (n : Mild d c Z S) (u : UnitMix c d Z S)
    (shape : SharedShape c d Z S) : 3 ≤ (Z.filter fun z => 6 < weight c d Z S z).card := by
  let H := Z.filter fun z => 6 < weight c d Z S z
  by_contra! bad
  have small : H.card ≤ 2 := Nat.le_of_lt_succ bad
  have low (z) (hz : z ∈ Z) (zh : z ∉ H) : weight c d Z S z = 6 := by
    have := (g.slope v w m n u hz).1
    have : ¬ 6 < weight c d Z S z := fun h => zh (mem_filter.mpr ⟨hz,h⟩)
    omega
  have few := g.rare v w m n u small low
  rcases g.orient v w m n small few with side|side
  · exact g.ordered_exclusion v w cap shape small few side
  have flip : Few d c Z S H := by
    intro L hl big
    rw [union_comm d] at hl
    have h := few L hl big
    exact ⟨h.1,fun ne => h.2 (fun t => ne t.symm)⟩
  have ss : SharedShape d c Z S := by
    intro L hd hc
    obtain ⟨cl,dl,len⟩ := shape L hc hd
    exact ⟨dl,cl,len⟩
  exact g.swap.ordered_exclusion w v cap ss small flip side
end
end OMA.S_g_gasca_maeztu_7.Sparse

open Finset OMA.S_g_gasca_maeztu_7 OMA.S_g_gasca_maeztu_7.Sparse
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro X gc P line cap a b c d la lb lc ld na nb nc nd ab gap cd U Z T sub L traces
    F picked unique share S B W nu rep
  have g : Frame X a b c d Z := ⟨gc,la,lb,lc,ld,na,nb,nc,nd,ab,gap,cd,rfl⟩
  have grid : Grid X a b T := ⟨sub,traces⟩
  have mat : Matches X a b c d F T := picked
  have lab : Labelled c d T F := share
  obtain ⟨_,_,v,w,_⟩ := g.strong grid mat
  have shape := g.marks grid mat lab
  obtain ⟨m,n,_⟩ := g.rules v w cap unique shape
  have u : UnitMix c d Z S := by
    intro L one uc ud
    obtain ⟨cl,dl,_⟩ := shape L uc ud
    exact ⟨g.mixed_single v w cap one cl ud,g.swap.mixed_single w v cap one dl uc⟩
  have same (E : Finset Point) (z : Point) : rep E z = (repeaters E S z).card := by
    unfold rep repeaters
    apply congrArg Finset.card
    apply Finset.ext
    intro t
    refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
    exact Iff.rfl
  refine ⟨fun _ _ pos => g.line_budget v w m n u pos,?_,?_⟩
  · intro z hz
    rw [same,same]
    exact (g.slope v w m n u hz).1
  exact g.three_heavy v w cap m n u shape
