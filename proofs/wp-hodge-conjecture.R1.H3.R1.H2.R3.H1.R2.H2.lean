import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R2
import Mathlib

-- Credit: @William7743. Apache License 2.0.
-- Geometric slice hypothesis H2 of @jangsa, reduction #406498.
-- A sphere chain in the projective line, a rational two-cocycle and
-- integration over a square give a Hodge-preserving product and retraction.
-- Cutting supported cycles by a fibre lets the retraction lower the support
-- bound. Iteration and permutations separate the active subsets by rational
-- functionals. Their common kernel contains the supported classes. Rank one
-- projectors on the chosen representatives give the required intersections.
-- The orbit rank upper bound H1 is a separate hypothesis.
-- Adapted sources and credits are retained at their respective sections.

-- LineTop
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

theorem transport {n : ℕ} {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V]
    (s : Simplex n Y) (Good : Y → Prop) (hs : ∀ x, Good (s x))
    (P : Y → V → Prop) (R : Y → Y → Prop)
    (hopen : IsOpen {p : Y × Y | R p.1 p.2})
    (hr : ∀ y, Good y → R y y)
    (point : ∀ y, Good y → ∃ a, P y a)
    (step : ∀ (f g : Simplex n Y), (∀ x, Good (f x)) → (∀ x, Good (g x)) →
      (∀ x, R (f x) (g x)) → (∀ x, R (g x) (f x)) →
      (∃ u : Simplex n V, ∀ x, P (f x) (u x)) →
      (∃ u : Simplex n V, ∀ x, P (g x) (u x))) :
    ∃ u : Simplex n V, ∀ x, P (s x) (u x) := by
  let o : BarySimplex n := Classical.arbitrary _
  let F (p : unitInterval × BarySimplex n) : BarySimplex n :=
    ⟨(1 - p.1.val) • o.val + p.1.val • p.2.val,
      convex_stdSimplex ℝ _ o.property p.2.property
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)⟩
  have hF : Continuous F := by unfold F; fun_prop
  let f (t : unitInterval) : Simplex n Y :=
    ⟨fun x => s (F (t,x)), s.continuous.comp (hF.comp (continuous_const.prodMk continuous_id))⟩
  let A (t : unitInterval) := ∃ u : Simplex n V, ∀ x, P (f t x) (u x)
  have near (t : unitInterval) : ∀ᶠ t' in 𝓝 t, A t ↔ A t' := by
    let U := {p : unitInterval × BarySimplex n |
      R (f t p.2) (s (F p)) ∧ R (s (F p)) (f t p.2)}
    have op : IsOpen U := (hopen.preimage (((f t).continuous.comp continuous_snd).prodMk
      (s.continuous.comp hF))).inter (hopen.preimage ((s.continuous.comp hF).prodMk
      ((f t).continuous.comp continuous_snd)))
    have sub : ({t} : Set unitInterval) ×ˢ (univ : Set (BarySimplex n)) ⊆ U := by
      rintro ⟨t',x⟩ ⟨ht,_⟩
      change t' = t at ht
      subst t'
      exact ⟨hr _ (hs _), hr _ (hs _)⟩
    obtain ⟨a,b,oa,_,ha,hb,hu⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ op sub
    filter_upwards [oa.mem_nhds (ha (mem_singleton t))] with t' ht'
    have rel (x : BarySimplex n) : R (f t x) (f t' x) ∧ R (f t' x) (f t x) :=
      hu (show (t',x) ∈ a ×ˢ b from ⟨ht', hb (mem_univ _)⟩)
    exact ⟨step _ _ (fun _ => hs _) (fun _ => hs _) (fun x => (rel x).1) (fun x => (rel x).2),
      step _ _ (fun _ => hs _) (fun _ => hs _) (fun x => (rel x).2) (fun x => (rel x).1)⟩
  have H : A 0 ↔ A 1 := isPreconnected_univ.induction₂ (fun a b => A a ↔ A b)
    (fun t _ => by simpa using near t) (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (mem_univ _) (mem_univ _)
  obtain ⟨v,hv⟩ := point _ (hs o)
  obtain ⟨u,hu⟩ := H.mp ⟨ContinuousMap.const _ v, fun x => by simpa [f,F] using hv⟩
  exact ⟨u, fun x => by simpa [f,F] using hu x⟩

end Route02.Line
end
end

-- LineCover
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

theorem log_lift {n : ℕ} {a : BarySimplex n → ℂ}
    (h : Continuous a) (ne : ∀ x, a x ≠ 0) :
    ∃ u : Simplex n ℂ, ∀ x, Complex.exp (u x) = a x := by
  have pos (z : ℂ) (hz : z ≠ 0) : 0 < (z * star z).re := by
    simpa [Complex.mul_conj] using Complex.normSq_pos.mpr hz
  refine transport (n := n) (V := ℂ) ⟨a,h⟩ (fun y => y ≠ 0) ne
    (fun y v => Complex.exp v = y) (fun y z => 0 < (z * star y).re)
    (isOpen_lt continuous_const (by fun_prop)) pos
    (fun y hy => ⟨_,Complex.exp_log hy⟩) ?_
  rintro f g hf hg rel _ ⟨u,hu⟩
  have m : ∀ x, g x * star (f x) ∈ Complex.slitPlane :=
    fun x => Complex.mem_slitPlane_iff.mpr (Or.inl (rel x))
  have p : ∀ x, f x * star (f x) ∈ Complex.slitPlane :=
    fun x => Complex.mem_slitPlane_iff.mpr (Or.inl (pos _ (hf x)))
  refine ⟨⟨fun x => u x + Complex.log (g x * star (f x)) -
      Complex.log (f x * star (f x)),
    (u.continuous.add ((g.continuous.mul f.continuous.star).clog m)).sub
      ((f.continuous.mul f.continuous.star).clog p)⟩, ?_⟩
  intro x
  change Complex.exp (u x + Complex.log (g x * star (f x)) - Complex.log (f x * star (f x))) = g x
  rw [Complex.exp_sub,Complex.exp_add,hu,
    Complex.exp_log (mul_ne_zero (hg x) (star_ne_zero.mpr (hf x))),
    Complex.exp_log (mul_ne_zero (hf x) (star_ne_zero.mpr (hf x)))]
  apply (div_eq_iff (mul_ne_zero (hf x) (star_ne_zero.mpr (hf x)))).mpr
  ring

theorem exp_const {n : ℕ} {f : BarySimplex n → ℂ}
    (hf : Continuous f) (he : ∀ x, Complex.exp (f x) = 1)
    (x y : BarySimplex n) : f x = f y := by
  apply isPreconnected_univ.induction₂ (fun a b => f a = f b) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ x) (mem_univ y)
  intro a _
  rw [nhdsWithin_univ]
  have hc : Continuous (fun b => (f a - f b).im) := by fun_prop
  have ha : (f a - f a).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
  filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds ha)] with b hb
  change -Real.pi < (f a - f b).im ∧ (f a - f b).im < Real.pi at hb
  have h := Complex.log_exp hb.1 hb.2.le
  rw [Complex.exp_sub,he,he,div_one,Complex.log_one] at h
  exact sub_eq_zero.mp h.symm

end Route02.Line
end
end

-- LineRatio
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
variable {n : ℕ}

def line (n : ℕ) : Set (HSpace n) := {x | ∃ u : Vec n, u ≠ 0 ∧ projPt u = x}

def rho (u v : Vec n) : ℂ :=
  (∑ j, v j * star (u j)) / ∑ j, u j * star (u j)

def act (z : HSpace n) (v : Vec n) : Vec n := fun i => ∑ j, z (i,j) * v j

lemma act_eq (u v : Vec n) : act (projPt u) v = rho u v • u := by
  ext i : 1
  simp only [act, projPt, rho, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma act_refl {u : Vec n} (hu : u ≠ 0) : act (projPt u) u = u := by
  rw [act_eq]
  unfold rho
  rw [div_self (normSum_ne_zero' hu),one_smul]

lemma act_mul (x : HSpace n) (v : Vec n) (a : ℂ) : act x (a • v) = a • act x v := by
  ext i : 1
  simp only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma scale_proj {u : Vec n} (hu : u ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    projPt (a • u) = projPt u := by
  have h (i j : Fin (n+1)) :
      (a • u) i * star ((a • u) j) = a * star a * (u i * star (u j)) := by
    simp only [Pi.smul_apply,smul_eq_mul,star_mul]
    ring
  funext p
  unfold projPt
  simp_rw [h,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_ne_zero ha (star_ne_zero.mpr ha))

lemma rho_eq {u v : Vec n} (eq : projPt u = projPt v) (hv : v ≠ 0) :
    rho u v • u = v := by rw [← act_eq,eq,act_refl hv]

lemma rho_ne {u v : Vec n} (eq : projPt u = projPt v) (hv : v ≠ 0) :
    rho u v ≠ 0 := by
  intro h
  apply hv
  exact (rho_eq eq hv).symm.trans (by rw [h,zero_smul])

lemma rho_cont {D : Type} [TopologicalSpace D] {u v : D → Vec n}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, u x ≠ 0) :
    Continuous fun x => rho (u x) (v x) := by
  unfold rho
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => normSum_ne_zero' (h x))

end Route02.Line
end
end

-- LineLift
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n j : ℕ}

def Represents (x : HSpace n) (v : Vec n) := v ≠ 0 ∧ projPt v = x

def Lift (s : Simplex j (HSpace n)) (u : Simplex j (Vec n)) :=
  ∀ x, Represents (s x) (u x)

theorem line_lift {s : Simplex j (HSpace n)} (hs : ∀ x, s x ∈ line n) :
    ∃ u : Simplex j (Vec n), Lift s u := by
  refine transport s (fun y => y ∈ line n) hs Represents
    (fun a b => ∃ v : Vec n, act b (act a v) ≠ 0) ?_ ?_ (fun _ h => h) ?_
  · simp only [setOf_exists]
    refine isOpen_iUnion fun v => isOpen_ne_fun (by unfold act; fun_prop) continuous_const
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨u, by rw [act_refl hu,act_refl hu]; exact hu⟩
  · rintro f g _ hg rel _ ⟨u,hu⟩
    refine ⟨⟨fun x => act (g x) (u x), by unfold act; fun_prop⟩,fun x => ?_⟩
    change Represents (g x) (act (g x) (u x))
    obtain ⟨v,hv⟩ := rel x
    rw [← (hu x).2,act_eq,act_mul] at hv
    have h : act (g x) (u x) ≠ 0 := fun eq => hv (by rw [eq,smul_zero])
    refine ⟨h,?_⟩
    obtain ⟨w,hw,ew⟩ := hg x
    rw [← ew,act_eq] at h ⊢
    exact scale_proj hw (fun a => h (by rw [a,zero_smul]))

theorem compare_lift {s : Simplex j (HSpace n)} {u v : Simplex j (Vec n)}
    (hu : Lift s u) (hv : Lift s v) :
    ∃ f : Simplex j ℂ, ∀ x, Complex.exp (f x) • u x = v x := by
  have eq (x) : projPt (u x) = projPt (v x) := (hu x).2.trans (hv x).2.symm
  obtain ⟨f,hf⟩ := log_lift (rho_cont u.continuous v.continuous (fun x => (hu x).1))
    (fun x => rho_ne (eq x) (hv x).1)
  exact ⟨f,fun x => by rw [hf]; exact rho_eq (eq x) (hv x).1⟩

lemma phase_unique {u v : Simplex j (Vec n)} (ne : ∀ x, u x ≠ 0)
    {f g : Simplex j ℂ}
    (hf : ∀ x, Complex.exp (f x) • u x = v x)
    (hg : ∀ x, Complex.exp (g x) • u x = v x)
    (a b : BarySimplex j) : f b - f a = g b - g a := by
  have he (x) : Complex.exp (f x - g x) = 1 := by
    rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _),one_mul]
    exact (smul_left_injective ℂ (ne x)) ((hf x).trans (hg x).symm)
  have h := exp_const (f.continuous.sub g.continuous) he b a
  change f b - g b = f a - g a at h
  linear_combination h

end Route02.Line
end
end

-- LineEdge
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {j : ℕ}
def basis0 : Vec 1 := ![1,0]
lemma basis0_ne : basis0 ≠ 0 := fun e => one_ne_zero (congrFun e 0)

def base : HSpace 1 := projPt basis0

def chooseLift (s : Simplex j (HSpace 1)) : Simplex j (Vec 1) := by
  classical
  exact if s = ContinuousMap.const _ base then ContinuousMap.const _ basis0
    else if h : ∃ u, Lift s u then h.choose else 0

lemma chooseLift_base : chooseLift (ContinuousMap.const (BarySimplex j) base) =
    ContinuousMap.const _ basis0 := by simp [chooseLift]

lemma chooseLift_good {s : Simplex j (HSpace 1)} (h : ∀ x, s x ∈ line 1) :
    Lift s (chooseLift s) := by
  unfold chooseLift
  split_ifs with e a
  · subst s; exact fun _ => ⟨basis0_ne,rfl⟩
  · exact a.choose_spec
  · exact (a (line_lift h)).elim

def delta (f : Simplex 1 ℂ) : ℂ := f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0)

def phase (u v : Simplex 1 (Vec 1)) (f : Simplex 1 ℂ) : Prop :=
  ∀ x, Complex.exp (f x) • u x = v x

def winding (u v : Simplex 1 (Vec 1)) : ℂ := by
  classical
  exact if h : ∃ f, phase u v f then delta h.choose else 0

lemma winding_eq {u v : Simplex 1 (Vec 1)} (ne : ∀ x, u x ≠ 0)
    {f : Simplex 1 ℂ} (h : phase u v f) : winding u v = delta f := by
  have hex : ∃ g, phase u v g := ⟨f,h⟩
  unfold winding
  rw [dif_pos hex]
  exact phase_unique ne hex.choose_spec h _ _

def edge (s : Simplex 1 (HSpace 1)) (u : Simplex 1 (Vec 1)) := winding (chooseLift s) u

lemma edge_change {s : Simplex 1 (HSpace 1)} {u v : Simplex 1 (Vec 1)}
    (hu : Lift s u) {f : Simplex 1 ℂ} (h : phase u v f) :
    edge s v = edge s u + delta f := by
  have hh : ∀ x, s x ∈ line 1 := fun x => ⟨u x,hu x⟩
  have h0 := chooseLift_good hh
  obtain ⟨g,hg⟩ := compare_lift h0 hu
  have ne := fun x => (h0 x).1
  have add : phase (chooseLift s) v (f + g) := by
    intro x
    rw [ContinuousMap.add_apply,Complex.exp_add,mul_smul,hg,h x]
  unfold edge
  rw [winding_eq ne add,winding_eq ne (f := g) hg]
  simp only [delta,ContinuousMap.add_apply]
  ring

end Route02.Line
end
end

-- LineTriangle
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

lemma lift_face {j : ℕ} {s : Simplex (j+1) (HSpace 1)} {u : Simplex (j+1) (Vec 1)}
    (h : Lift s u) (i : Fin (j+2)) : Lift (simplexFace s i) (simplexFace u i) :=
  fun x => h (_root_.stdSimplex.map i.succAbove x)

def tri (s : Simplex 2 (HSpace 1)) (u : Simplex 2 (Vec 1)) :=
  edge (simplexFace s 0) (simplexFace u 0) -
  edge (simplexFace s 1) (simplexFace u 1) +
  edge (simplexFace s 2) (simplexFace u 2)

lemma delta_faces (f : Simplex 2 ℂ) : delta (simplexFace f 0) -
    delta (simplexFace f 1) + delta (simplexFace f 2) = 0 := by
  simp only [delta, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    _root_.stdSimplex.map_vertex]
  change (f (_root_.stdSimplex.vertex 2) - f (_root_.stdSimplex.vertex 1)) -
    (f (_root_.stdSimplex.vertex 2) - f (_root_.stdSimplex.vertex 0)) +
    (f (_root_.stdSimplex.vertex 1) - f (_root_.stdSimplex.vertex 0)) = 0
  ring

lemma tri_eq {s : Simplex 2 (HSpace 1)} {u v : Simplex 2 (Vec 1)}
    (hu : Lift s u) (hv : Lift s v) : tri s v = tri s u := by
  obtain ⟨f,hf⟩ := compare_lift hu hv
  have h (i : Fin 3) : phase (simplexFace u i) (simplexFace v i) (simplexFace f i) :=
    fun x => hf (_root_.stdSimplex.map i.succAbove x)
  unfold tri
  rw [edge_change (lift_face hu 0) (h 0),edge_change (lift_face hu 1) (h 1),
    edge_change (lift_face hu 2) (h 2)]
  linear_combination delta_faces f

def angle (s : Simplex 2 (HSpace 1)) := tri s (chooseLift s)
lemma angle_eq {s : Simplex 2 (HSpace 1)} {u : Simplex 2 (Vec 1)}
    (hu : Lift s u) : angle s = tri s u :=
  tri_eq hu (chooseLift_good fun x => ⟨u x,hu x⟩)

lemma double_face {D : Type} [TopologicalSpace D] (s : Simplex 3 D)
    {a b : Fin 4} {i j : Fin 3}
    (eq : a.succAbove ∘ i.succAbove = b.succAbove ∘ j.succAbove) :
    simplexFace (simplexFace s a) i = simplexFace (simplexFace s b) j := by
  ext x
  change s (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    s (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply,eq]

end Route02.Line
end
end

-- LineFace
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

lemma angle_four {s : Simplex 3 (HSpace 1)} (hs : ∀ x, s x ∈ line 1) :
    angle (simplexFace s 0) - angle (simplexFace s 1) +
    angle (simplexFace s 2) - angle (simplexFace s 3) = 0 := by
  obtain ⟨u,hu⟩ := line_lift hs
  rw [angle_eq (lift_face hu 0),angle_eq (lift_face hu 1),
    angle_eq (lift_face hu 2),angle_eq (lift_face hu 3)]
  unfold tri
  rw [double_face s (a := 0) (i := 0) (b := 1) (j := 0) (by decide),
    double_face u (a := 0) (i := 0) (b := 1) (j := 0) (by decide)]
  rw [double_face s (a := 0) (i := 1) (b := 2) (j := 0) (by decide),
    double_face u (a := 0) (i := 1) (b := 2) (j := 0) (by decide)]
  rw [double_face s (a := 0) (i := 2) (b := 3) (j := 0) (by decide),
    double_face u (a := 0) (i := 2) (b := 3) (j := 0) (by decide)]
  rw [double_face s (a := 1) (i := 1) (b := 2) (j := 1) (by decide),
    double_face u (a := 1) (i := 1) (b := 2) (j := 1) (by decide)]
  rw [double_face s (a := 1) (i := 2) (b := 3) (j := 1) (by decide),
    double_face u (a := 1) (i := 2) (b := 3) (j := 1) (by decide)]
  rw [double_face s (a := 2) (i := 2) (b := 3) (j := 2) (by decide),
    double_face u (a := 2) (i := 2) (b := 3) (j := 2) (by decide)]
  ring

def tau : ℂ := 2 * Real.pi * Complex.I

lemma tau_ne : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma exists_turn : ∃ L : ℂ →ₗ[ℚ] ℚ, L tau = 1 := by
  let f := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight tau
  have h : Function.Injective f := smul_left_injective ℚ tau_ne
  obtain ⟨L,hL⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  exact ⟨L,by simpa [f] using LinearMap.congr_fun hL 1⟩

def turn := exists_turn.choose

def alpha : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun s => turn (angle s)

lemma alpha_boundary (c : Chain 3 (HSpace 1)) (hc : ChainIn (line 1) c) :
    alpha (boundary 2 c) = 0 := by
  rw [boundary,Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul]
  suffices alpha (∑ i : Fin 4, Finsupp.single (simplexFace s i)
      ((-1:ℚ)^i.val)) = 0 by rw [this,smul_zero]
  have he := congrArg turn (angle_four (hc s (Finsupp.mem_support_iff.mp hs)))
  rw [map_sub,map_add,map_sub,map_zero] at he
  simp only [alpha,map_sum,Finsupp.linearCombination_single,smul_eq_mul,Fin.sum_univ_four]
  norm_num
  linear_combination he

end Route02.Line
end
end

-- LineSquare
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

def point (t u : ℝ) : Vec 1 :=
  ![1 - (t:ℂ) + t * Complex.exp (tau * u), (t:ℂ)*(1-t)*u*(1-u)]

lemma left (u : ℝ) : point 0 u = basis0 := by
  simp [point,basis0]

lemma right (u : ℝ) : point 1 u = Complex.exp (tau * u) • basis0 := by
  funext i
  fin_cases i <;> simp [point,basis0]

lemma low (t : ℝ) : point t 0 = basis0 := by
  simp [point,basis0]

lemma high (t : ℝ) : point t 1 = basis0 := by
  simp [point,basis0,tau,Complex.exp_two_pi_mul_I]

lemma point_ne (t u : ℝ) : point t u ≠ 0 := by
  by_cases a : t = 0
  · rw [a,left]; exact basis0_ne
  by_cases b : t = 1
  · rw [b,right]; exact smul_ne_zero (Complex.exp_ne_zero _) basis0_ne
  by_cases c : u = 0
  · rw [c,low]; exact basis0_ne
  by_cases d : u = 1
  · rw [d,high]; exact basis0_ne
  intro h
  have ht : 1-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm b)
  have hu : 1-(u:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm d)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr a) ht)
    (Complex.ofReal_ne_zero.mpr c)) hu) (congrFun h 1)

def square (t u : ℝ) := projPt (point t u)

lemma square_mem (t u : ℝ) : square t u ∈ line 1 := ⟨point t u,point_ne t u,rfl⟩

lemma border (t u : ℝ) (h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1) : square t u = base := by
  unfold square base
  rcases h with a | b | c | d
  · rw [a,left]
  · rw [b,right,scale_proj basis0_ne (Complex.exp_ne_zero _)]
  · rw [c,low]
  · rw [d,high]

lemma point_diff (r : ℕ) : ContDiff ℝ r fun y : ℝ × ℝ => point y.1 y.2 := by
  have a : ContDiff ℝ r fun y : ℝ × ℝ => (y.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have b : ContDiff ℝ r fun y : ℝ × ℝ => (y.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ r fun y : ℝ × ℝ =>
      1 - (y.1:ℂ) + y.1 * Complex.exp (tau * y.2)
    fun_prop
  · change ContDiff ℝ r fun y : ℝ × ℝ =>
      (y.1:ℂ)*(1-y.1)*y.2*(1-y.2)
    fun_prop

lemma square_diff (r : ℕ) : ContDiff ℝ r fun y : ℝ × ℝ => square y.1 y.2 := by
  apply contDiff_pi.mpr
  intro i
  have h := point_diff r
  unfold square projPt
  have k (a : Fin (1+1)) := contDiff_pi.mp h a
  have g (a : Fin (1+1)) : ContDiff ℝ r (fun y : ℝ × ℝ => star (point y.1 y.2 a)) :=
    Complex.conjCLE.contDiff.comp (k a)
  have hsum : ContDiff ℝ r (fun y : ℝ × ℝ =>
      ∑ j, point y.1 y.2 j * star (point y.1 y.2 j)) := by
    apply ContDiff.sum
    exact fun j _ => (k j).mul (g j)
  simp only [div_eq_mul_inv]
  apply contDiff_iff_contDiffAt.mpr
  intro y
  exact ((k i.1).contDiffAt.mul (g i.2).contDiffAt).mul
    (hsum.contDiffAt.inv (OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3.normSum_ne_zero'
      (point_ne y.1 y.2)))

end Route02.Line
end
end

-- LinePath
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

-- Adapted from @PythonProgrammer77, public proof #409002, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c729f8aae49817939ccfd3330250c3732f9093d0/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H3.lean
lemma stdSimplex_map_val_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (x : ↥(_root_.stdSimplex ℝ X)) (l : Y) :
    (_root_.stdSimplex.map f x).val l = ∑ j : X, if f j = l then x.val j else 0 := by
  change (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm x.val)) l = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finsupp.single_apply]
def coords (b : Bool) (x : BarySimplex 2) : ℝ × ℝ :=
  if b then (x.val 1 + x.val 2, x.val 2) else (x.val 2, x.val 1 + x.val 2)

lemma coords_cont (b : Bool) : Continuous (coords b) := by
  have h (i : Fin 3) : Continuous (fun x : BarySimplex 2 => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  cases b
  · change Continuous (fun x : BarySimplex 2 => (x.val 2,x.val 1 + x.val 2))
    exact (h 2).prodMk ((h 1).add (h 2))
  · change Continuous (fun x : BarySimplex 2 => (x.val 1 + x.val 2,x.val 2))
    exact ((h 1).add (h 2)).prodMk (h 2)

def triLift (b : Bool) : Simplex 2 (Vec 1) :=
  ⟨fun x => point (coords b x).1 (coords b x).2,
    (point_diff 1).continuous.comp (coords_cont b)⟩

def triangle (b : Bool) : Simplex 2 (HSpace 1) :=
  ⟨fun x => square (coords b x).1 (coords b x).2,
    (square_diff 1).continuous.comp (coords_cont b)⟩

lemma triLift_good (b : Bool) : Lift (triangle b) (triLift b) :=
  fun _ => ⟨point_ne _ _, rfl⟩

lemma coords_face (x : BarySimplex 1) :
    coords true (_root_.stdSimplex.map (0 : Fin 3).succAbove x) = (1, x.val 1) ∧
    coords false (_root_.stdSimplex.map (0 : Fin 3).succAbove x) = (x.val 1,1) ∧
    coords true (_root_.stdSimplex.map (1 : Fin 3).succAbove x) = (x.val 1,x.val 1) ∧
    coords false (_root_.stdSimplex.map (1 : Fin 3).succAbove x) = (x.val 1,x.val 1) ∧
    coords true (_root_.stdSimplex.map (2 : Fin 3).succAbove x) = (x.val 1,0) ∧
    coords false (_root_.stdSimplex.map (2 : Fin 3).succAbove x) = (0,x.val 1) := by
  have eq := x.property.2
  rw [Fin.sum_univ_two] at eq
  simp only [coords, Bool.false_eq_true, ↓reduceIte, stdSimplex_map_val_apply,
    Fin.sum_univ_two]
  norm_num [Fin.succAbove,Fin.lt_def,eq,show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide]

end Route02.Line
end
end

-- LinePhase
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

lemma edge_base {s : Simplex 1 (HSpace 1)} {u : Simplex 1 (Vec 1)}
    (hu : Lift s u) (f : Simplex 1 ℂ) (h : phase (ContinuousMap.const _ basis0) u f) :
    edge s u = delta f := by
  have e : s = ContinuousMap.const _ base := by
    apply ContinuousMap.ext
    intro x
    rw [← (hu x).2,← h x,ContinuousMap.const_apply,scale_proj basis0_ne (Complex.exp_ne_zero _)]
    rfl
  unfold edge
  rw [e,chooseLift_base]
  exact winding_eq (fun _ => basis0_ne) h

def revol : Simplex 1 ℂ := ⟨fun x => tau * x.val 1,
  continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_subtype_val))⟩

lemma rev_delta : delta revol = tau := by
  simp [delta,revol,_root_.stdSimplex.vertex]

lemma edge_revol :
    edge (simplexFace (triangle true) 0) (simplexFace (triLift true) 0) = tau := by
  rw [← rev_delta]
  refine edge_base (lift_face (triLift_good true) 0) revol ?_
  intro x
  simp only [simplexFace,triLift,revol,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,ContinuousMap.const_apply,(coords_face x).1,right]

lemma edge_fixed {s : Simplex 1 (HSpace 1)} {u : Simplex 1 (Vec 1)}
    (hu : Lift s u) (h : ∀ x, u x = basis0) : edge s u = 0 := by
  have ph : phase (ContinuousMap.const _ basis0) u 0 := fun x => by simp [h]
  rw [edge_base hu 0 ph]
  simp [delta]

lemma diagonal : simplexFace (triLift true) 1 = simplexFace (triLift false) 1 ∧
    simplexFace (triangle true) 1 = simplexFace (triangle false) 1 := by
  constructor <;> apply ContinuousMap.ext <;> intro x <;>
    simp only [simplexFace,triLift,triangle,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      (coords_face x).2.2.1,(coords_face x).2.2.2.1]

end Route02.Line
end
end

-- LineChern
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

lemma edge_other :
    edge (simplexFace (triangle false) 0) (simplexFace (triLift false) 0) = 0 ∧
    edge (simplexFace (triangle false) 2) (simplexFace (triLift false) 2) = 0 ∧
    edge (simplexFace (triangle true) 2) (simplexFace (triLift true) 2) = 0 := by
  refine ⟨edge_fixed (lift_face (triLift_good false) 0) ?_,
    edge_fixed (lift_face (triLift_good false) 2) ?_,
    edge_fixed (lift_face (triLift_good true) 2) ?_⟩
  all_goals
    intro x
    simp only [simplexFace,triLift,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      (coords_face x).2.1,(coords_face x).2.2.2.2.1,(coords_face x).2.2.2.2.2,
      left,low,high]

lemma angle_sub : angle (triangle true) - angle (triangle false) = tau := by
  rw [angle_eq (triLift_good _),angle_eq (triLift_good _)]
  unfold tri
  rw [edge_revol,edge_other.1,edge_other.2.1,edge_other.2.2,diagonal.1,diagonal.2]
  ring

def sphereChain : Chain 2 (HSpace 1) :=
  Finsupp.single (triangle true) 1 - Finsupp.single (triangle false) 1

theorem alpha_sphere : alpha sphereChain = 1 := by
  simp only [sphereChain,map_sub,alpha,Finsupp.linearCombination_single,one_smul]
  rw [← map_sub,angle_sub]
  exact exists_turn.choose_spec

lemma angle_const : angle (ContinuousMap.const _ base) = 0 := by
  unfold angle tri
  rw [chooseLift_base]
  have h : Lift (ContinuousMap.const (BarySimplex 1) base) (ContinuousMap.const _ basis0) :=
    fun _ => ⟨basis0_ne,rfl⟩
  have he := edge_fixed h (fun _ => rfl)
  change edge (ContinuousMap.const _ base) (ContinuousMap.const _ basis0)
    - edge (ContinuousMap.const _ base) (ContinuousMap.const _ basis0)
    + edge (ContinuousMap.const _ base) (ContinuousMap.const _ basis0) = 0
  rw [he,sub_zero,add_zero]

lemma alpha_const : alpha (Finsupp.single (ContinuousMap.const _ base) 1) = 0 := by
  simp [alpha,angle_const]

end Route02.Line
end
end

-- LineSphere
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

lemma const_faces (b : Bool) :
    simplexFace (triangle b) 0 = ContinuousMap.const _ base ∧
    simplexFace (triangle b) 2 = ContinuousMap.const _ base := by
  cases b <;> constructor <;> apply ContinuousMap.ext <;> intro x <;>
    simp only [simplexFace,triangle,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      ContinuousMap.const_apply,(coords_face x).1,(coords_face x).2.1,
      (coords_face x).2.2.2.2.1,(coords_face x).2.2.2.2.2] <;>
    apply border <;> simp

lemma sphere_cycle : IsCycle sphereChain := by
  change boundary 1 sphereChain = 0
  simp only [sphereChain,map_sub,boundary,Finsupp.linearCombination_single,one_smul]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : simplexFace (triangle true) i = simplexFace (triangle false) i := by
    fin_cases i
    · exact (const_faces true).1.trans (const_faces false).1.symm
    · exact diagonal.2
    · exact (const_faces true).2.trans (const_faces false).2.symm
  rw [eq]

lemma triangle_smooth (b : Bool) : IsSmoothSimplex (triangle b) := by
  let g (x : Param 2) := if b then (x 0 + x 1,x 1) else (x 1,x 0 + x 1)
  have h (r : ℕ) : ContDiff ℝ r g := by
    cases b <;> unfold g <;> simp <;> fun_prop
  refine ⟨fun x => square (g x).1 (g x).2,fun r => (square_diff r).comp (h r),?_⟩
  intro x
  rfl

lemma on_sphere {s : Simplex 2 (HSpace 1)} (h : sphereChain s ≠ 0) :
    ∃ b : Bool, s = triangle b := by
  by_cases a : s = triangle true
  · exact ⟨_,a⟩
  by_cases d : s = triangle false
  · exact ⟨_,d⟩
  exact False.elim (h (by simp [sphereChain,Finsupp.single_apply,Ne.symm a,Ne.symm d]))

theorem sphere_certificate :
    ChainIn (line 1) sphereChain ∧ IsSmoothChain sphereChain ∧ IsCycle sphereChain ∧
    alpha sphereChain = 1 ∧
    (∀ v, ChainIn (line 1) v → alpha (boundary 2 v) = 0) ∧
    ¬ (∃ b, ChainIn (line 1) b ∧ boundary 2 b = sphereChain) := by
  refine ⟨?_,?_,sphere_cycle,alpha_sphere,alpha_boundary,?_⟩
  · intro s hs x
    obtain ⟨b,rfl⟩ := on_sphere hs
    exact square_mem _ _
  · intro s hs
    obtain ⟨b,rfl⟩ := on_sphere hs
    exact triangle_smooth _
  · rintro ⟨b,hb,e⟩
    have h := alpha_boundary b hb
    rw [e,alpha_sphere] at h
    exact one_ne_zero h

end Route02.Line
end
end

-- LinePrism
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology
-- Adapted from @PythonProgrammer77, public proof #409002, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c729f8aae49817939ccfd3330250c3732f9093d0/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H3.lean
-- Source and target may now differ.
open scoped Classical

lemma skip_val {m : ℕ} (a : Fin (m + 1)) (u : Fin m) :
    (a.succAbove u).val = if u.val < a.val then u.val else u.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

/-- Natural simplicial prism operator for a simplex-indexed homotopy. -/
def projIdx {m : ℕ} (j : Fin (m + 1)) (l : Fin (m + 2)) : Fin (m + 1) :=
  if h : l.val ≤ j.val then ⟨l.val, by omega⟩ else ⟨l.val - 1, by omega⟩

lemma projIdx_val {m : ℕ} (j : Fin (m + 1)) (l : Fin (m + 2)) :
    (projIdx j l).val = if l.val ≤ j.val then l.val else l.val - 1 := by
  simp only [projIdx]; split_ifs <;> rfl

def tauCoord {m : ℕ} (j : Fin (m + 1)) (w : BarySimplex (m + 1)) : ℝ :=
  ∑ l : Fin (m + 2), if j.val < l.val then w.val l else 0

lemma continuous_tauCoord {m : ℕ} (j : Fin (m + 1)) : Continuous (tauCoord j) := by
  refine continuous_finsetSum Finset.univ fun l _ => ?_
  by_cases h : j.val < l.val
  · simp only [h, ↓reduceIte]; exact (continuous_apply l).comp continuous_subtype_val
  · simp only [h, ↓reduceIte]; exact continuous_const

lemma tauCoord_face {m : ℕ} (j : Fin (m + 1)) (i : Fin (m + 2)) (w : BarySimplex m) :
    tauCoord j (_root_.stdSimplex.map i.succAbove w) =
      ∑ r : Fin (m + 1), if j.val < (i.succAbove r).val then w.val r else 0 := by
  simp only [tauCoord]
  have h1 : ∀ l : Fin (m + 2),
      (if j.val < l.val then (_root_.stdSimplex.map i.succAbove w).val l else 0) =
      ∑ r : Fin (m + 1), if i.succAbove r = l then (if j.val < l.val then w.val r else 0) else 0 := by
    intro l
    rw [stdSimplex_map_val_apply]
    by_cases hjl : j.val < l.val
    · simp only [hjl, ↓reduceIte]
    · simp only [hjl, ↓reduceIte, ite_self, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (i.succAbove r)]
  · simp
  · intro l _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

def prismSimpNat {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {m : ℕ} (s : Simplex m E) (j : Fin (m + 1)) : Simplex (m + 1) W :=
  ⟨fun w => H s (tauCoord j w, _root_.stdSimplex.map (projIdx j) w),
    (H s).continuous.comp ((continuous_tauCoord j).prodMk
      (_root_.stdSimplex.continuous_map (projIdx j)))⟩

def prismOpNat {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W)) (m : ℕ) :
    Chain m E →ₗ[ℚ] Chain (m + 1) W :=
  Finsupp.linearCombination ℚ fun s : Simplex m E =>
    ∑ j : Fin (m + 1), Finsupp.single (prismSimpNat H s j) ((-1 : ℚ) ^ j.val)

lemma prismSimpNat_face_zero {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {m : ℕ} (s : Simplex m E) (G : Simplex m W) (hG : ∀ w, H s (1, w) = G w) :
    simplexFace (prismSimpNat H s 0) 0 = G := by
  ext w
  change H s (tauCoord 0 (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w),
    _root_.stdSimplex.map (projIdx 0) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w)) = G w
  have htau : tauCoord (0 : Fin (m + 1)) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w) = 1 := by
    rw [tauCoord_face]
    have hall : ∀ r : Fin (m + 1), (0 : Fin (m + 1)).val < ((0 : Fin (m + 2)).succAbove r).val := fun r => by
      rw [skip_val]; simp
    simp only [hall, ↓reduceIte]
    exact w.property.2
  have hmap : _root_.stdSimplex.map (projIdx 0) (_root_.stdSimplex.map (0 : Fin (m + 2)).succAbove w) = w := by
    rw [_root_.stdSimplex.map_comp_apply]
    have hid : projIdx (0 : Fin (m + 1)) ∘ (0 : Fin (m + 2)).succAbove = id := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val, Fin.val_zero, id_eq,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  rw [htau, hmap, hG]

lemma prismSimpNat_face_last {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {m : ℕ} (s : Simplex m E) (F : Simplex m W) (hF : ∀ w, H s (0, w) = F w) :
    simplexFace (prismSimpNat H s (Fin.last m)) (Fin.last (m + 1)) = F := by
  ext w
  change H s (tauCoord (Fin.last m) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w),
    _root_.stdSimplex.map (projIdx (Fin.last m)) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w)) = F w
  have htau : tauCoord (Fin.last m) (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w) = 0 := by
    rw [tauCoord_face]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot : ¬ (Fin.last m).val < ((Fin.last (m + 1)).succAbove r).val := by
      rw [skip_val]; simp only [Fin.val_last]; split_ifs <;> omega
    rw [if_neg hnot]
  have hmap : _root_.stdSimplex.map (projIdx (Fin.last m))
      (_root_.stdSimplex.map (Fin.last (m + 1)).succAbove w) = w := by
    rw [_root_.stdSimplex.map_comp_apply]
    have hid : projIdx (Fin.last m) ∘ (Fin.last (m + 1)).succAbove = id := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val, Fin.val_last, id_eq]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  rw [htau, hmap, hF]

lemma prismSimpNat_face_glue {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {m : ℕ} (s : Simplex m E) (j : Fin m) :
    simplexFace (prismSimpNat H s j.castSucc) j.succ.castSucc =
      simplexFace (prismSimpNat H s j.succ) j.succ.castSucc := by
  ext w
  change H s (tauCoord j.castSucc (_root_.stdSimplex.map j.succ.castSucc.succAbove w),
    _root_.stdSimplex.map (projIdx j.castSucc) (_root_.stdSimplex.map j.succ.castSucc.succAbove w)) =
    H s (tauCoord j.succ (_root_.stdSimplex.map j.succ.castSucc.succAbove w),
    _root_.stdSimplex.map (projIdx j.succ) (_root_.stdSimplex.map j.succ.castSucc.succAbove w))
  have htau : tauCoord j.castSucc (_root_.stdSimplex.map j.succ.castSucc.succAbove w) =
      tauCoord j.succ (_root_.stdSimplex.map j.succ.castSucc.succAbove w) := by
    rw [tauCoord_face, tauCoord_face]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : j.castSucc.val < (j.succ.castSucc.succAbove r).val ↔
        j.succ.val < (j.succ.castSucc.succAbove r).val := by
      rw [skip_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
    simp only [hiff]
  have hmap : _root_.stdSimplex.map (projIdx j.castSucc) (_root_.stdSimplex.map j.succ.castSucc.succAbove w) =
      _root_.stdSimplex.map (projIdx j.succ) (_root_.stdSimplex.map j.succ.castSucc.succAbove w) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have hfn : projIdx j.castSucc ∘ j.succ.castSucc.succAbove = projIdx j.succ ∘ j.succ.castSucc.succAbove := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    rw [hfn]
  rw [htau, hmap]

lemma prismSimpNat_face_lt {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {q : ℕ} (s : Simplex (q + 1) E)
    (hnat : ∀ (a : Fin (q + 2)) (τ : ℝ) (w : BarySimplex q),
      H (simplexFace s a) (τ, w) = H s (τ, _root_.stdSimplex.map a.succAbove w))
    (j : Fin (q + 2)) (i : Fin (q + 3)) (hij : i.val < j.val) :
    simplexFace (prismSimpNat H s j) i =
      prismSimpNat H (simplexFace s ⟨i.val, by omega⟩) ⟨j.val - 1, by omega⟩ := by
  ext w
  change H s (tauCoord j (_root_.stdSimplex.map i.succAbove w),
    _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w)) =
    H (simplexFace s ⟨i.val, by omega⟩) (tauCoord ⟨j.val - 1, by omega⟩ w,
      _root_.stdSimplex.map (projIdx ⟨j.val - 1, by omega⟩) w)
  rw [hnat]
  have htau : tauCoord j (_root_.stdSimplex.map i.succAbove w) = tauCoord ⟨j.val - 1, by omega⟩ w := by
    rw [tauCoord_face]; simp only [tauCoord]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : j.val < (i.succAbove r).val ↔ j.val - 1 < r.val := by
      rw [skip_val]; split_ifs <;> omega
    simp only [hiff]
  have hmap : _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w) =
      _root_.stdSimplex.map (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove
        (_root_.stdSimplex.map (projIdx ⟨j.val - 1, by omega⟩) w) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have hfn : projIdx j ∘ i.succAbove =
        (⟨i.val, by omega⟩ : Fin (q + 2)).succAbove ∘ projIdx ⟨j.val - 1, by omega⟩ := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val]
      split_ifs <;> omega
    rw [hfn]
  rw [htau, hmap]

lemma prismSimpNat_face_gt {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {q : ℕ} (s : Simplex (q + 1) E)
    (hnat : ∀ (a : Fin (q + 2)) (τ : ℝ) (w : BarySimplex q),
      H (simplexFace s a) (τ, w) = H s (τ, _root_.stdSimplex.map a.succAbove w))
    (j : Fin (q + 2)) (i : Fin (q + 3)) (hji : j.val + 1 < i.val) :
    simplexFace (prismSimpNat H s j) i =
      prismSimpNat H (simplexFace s ⟨i.val - 1, by omega⟩) ⟨j.val, by omega⟩ := by
  ext w
  change H s (tauCoord j (_root_.stdSimplex.map i.succAbove w),
    _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w)) =
    H (simplexFace s ⟨i.val - 1, by omega⟩) (tauCoord ⟨j.val, by omega⟩ w,
      _root_.stdSimplex.map (projIdx ⟨j.val, by omega⟩) w)
  rw [hnat]
  have htau : tauCoord j (_root_.stdSimplex.map i.succAbove w) = tauCoord ⟨j.val, by omega⟩ w := by
    rw [tauCoord_face]; simp only [tauCoord]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : j.val < (i.succAbove r).val ↔ j.val < r.val := by
      rw [skip_val]; split_ifs <;> omega
    simp only [hiff]
  have hmap : _root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map i.succAbove w) =
      _root_.stdSimplex.map (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove
        (_root_.stdSimplex.map (projIdx ⟨j.val, by omega⟩) w) := by
    rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
    have hfn : projIdx j ∘ i.succAbove =
        (⟨i.val - 1, by omega⟩ : Fin (q + 2)).succAbove ∘ projIdx ⟨j.val, by omega⟩ := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, projIdx_val, skip_val]
      split_ifs <;> omega
    rw [hfn]
  rw [htau, hmap]

lemma prismNat_boundary_zero {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    (s : Simplex 0 E) (F G : Simplex 0 W) (hF : ∀ w, H s (0, w) = F w) (hG : ∀ w, H s (1, w) = G w) :
    boundary 0 (prismOpNat H 0 (Finsupp.single s 1)) =
      Finsupp.single G 1 - Finsupp.single F 1 := by
  have hp : prismOpNat H 0 (Finsupp.single s 1) = Finsupp.single (prismSimpNat H s 0) 1 := by
    simp [prismOpNat]
  rw [hp, boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have h0 : simplexFace (prismSimpNat H s 0) 0 = G := prismSimpNat_face_zero H s G hG
  have h1 : simplexFace (prismSimpNat H s 0) 1 = F := prismSimpNat_face_last H s F hF
  rw [h0, h1, Finsupp.single_neg, sub_eq_add_neg]

lemma prismNat_boundary_succ {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    (H : ∀ {m : ℕ}, Simplex m E → C(ℝ × BarySimplex m, W))
    {q : ℕ} (s : Simplex (q + 1) E) (F G : Simplex (q + 1) W)
    (hF : ∀ w, H s (0, w) = F w) (hG : ∀ w, H s (1, w) = G w)
    (hnat : ∀ (a : Fin (q + 2)) (τ : ℝ) (w : BarySimplex q),
      H (simplexFace s a) (τ, w) = H s (τ, _root_.stdSimplex.map a.succAbove w)) :
    boundary (q + 1) (prismOpNat H (q + 1) (Finsupp.single s 1)) +
      prismOpNat H q (boundary q (Finsupp.single s 1)) =
      Finsupp.single G 1 - Finsupp.single F 1 := by
  have hL : boundary (q + 1) (prismOpNat H (q + 1) (Finsupp.single s 1)) =
      ∑ j : Fin (q + 2), ∑ i : Fin (q + 3),
        Finsupp.single (simplexFace (prismSimpNat H s j) i) ((-1 : ℚ) ^ (j.val + i.val)) := by
    simp only [prismOpNat, boundary, Finsupp.linearCombination_single, one_smul, map_sum, pow_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.smul_single, smul_eq_mul]
  have hR : prismOpNat H q (boundary q (Finsupp.single s 1)) =
      ∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1),
        Finsupp.single (prismSimpNat H (simplexFace s i') j') ((-1 : ℚ) ^ (i'.val + j'.val)) := by
    simp only [prismOpNat, boundary, Finsupp.linearCombination_single, one_smul, map_sum, pow_add]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [Finsupp.smul_single, smul_eq_mul]
  rw [hL, hR]
  let term (j : Fin (q + 2)) (i : Fin (q + 3)) : Chain (q + 1) W :=
    Finsupp.single (simplexFace (prismSimpNat H s j) i) ((-1 : ℚ) ^ (j.val + i.val))
  have hsplit_i : ∀ j : Fin (q + 2), (∑ i : Fin (q + 3), term j i) =
      (term j j.castSucc + term j j.succ) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val), term j i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val), term j i) := by
    intro j
    have hdisj : ∀ i : Fin (q + 3),
        term j i =
        (if i = j.castSucc then term j i else 0) +
        (if i = j.succ then term j i else 0) +
        (if i.val < j.val then term j i else 0) +
        (if j.val + 1 < i.val then term j i else 0) := by
      intro i
      by_cases h1 : i = j.castSucc
      · subst h1
        have hne : j.castSucc ≠ j.succ := fun h => by have := congrArg Fin.val h; simp at this
        simp [hne, Fin.val_castSucc]
      · by_cases h2 : i = j.succ
        · subst h2; simp [Fin.val_succ, h1]
        · have hne1 : i.val ≠ j.val := fun h => h1 (Fin.ext h)
          have hne2 : i.val ≠ j.val + 1 := fun h => h2 (Fin.ext h)
          by_cases h3 : i.val < j.val
          · have h4 : ¬ j.val + 1 < i.val := by omega
            simp [h1, h2, h3, h4]
          · have h4 : j.val + 1 < i.val := by omega
            simp [h1, h2, h3, h4]
    conv_lhs => arg 2; ext i; rw [hdisj i]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_filter]
  have hdiag : (∑ j : Fin (q + 2), (term j j.castSucc + term j j.succ)) =
      Finsupp.single G 1 - Finsupp.single F 1 := by
    have hsq : ∀ k : ℕ, (-1 : ℚ) ^ (k + k) = 1 := fun k => by rw [← two_mul, pow_mul]; norm_num
    have hodd : ∀ k : ℕ, (-1 : ℚ) ^ (k + (k + 1)) = -1 := fun k => by
      rw [← add_assoc, pow_succ, hsq]; norm_num
    have hterm_diag : ∀ j : Fin (q + 2),
        term j j.castSucc = Finsupp.single (simplexFace (prismSimpNat H s j) j.castSucc) 1 ∧
        term j j.succ = - Finsupp.single (simplexFace (prismSimpNat H s j) j.succ) 1 := fun j =>
      ⟨by simp only [term, Fin.val_castSucc, hsq],
       by simp only [term, Fin.val_succ, hodd, ← Finsupp.single_neg]⟩
    simp_rw [fun j => (hterm_diag j).1, fun j => (hterm_diag j).2]
    rw [Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun j : Fin (q + 2) => Finsupp.single (simplexFace (prismSimpNat H s j) j.castSucc) 1)]
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (q + 2) => - Finsupp.single (simplexFace (prismSimpNat H s j) j.succ) 1)]
    have hglue : ∀ j : Fin (q + 1),
        Finsupp.single (simplexFace (prismSimpNat H s j.succ) j.succ.castSucc) (1 : ℚ) =
        Finsupp.single (simplexFace (prismSimpNat H s j.castSucc) j.castSucc.succ) 1 := fun j => by
      have hsucc : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; simp
      rw [hsucc, prismSimpNat_face_glue H s j]
    simp_rw [hglue]
    rw [Finset.sum_neg_distrib]
    have h0 : simplexFace (prismSimpNat H s 0) (0 : Fin (q + 2)).castSucc = G :=
      prismSimpNat_face_zero H s G hG
    have hlast : simplexFace (prismSimpNat H s (Fin.last (q + 1))) (Fin.last (q + 1)).succ = F :=
      prismSimpNat_face_last H s F hF
    rw [h0, hlast]; abel
  let rterm (i' : Fin (q + 2)) (j' : Fin (q + 1)) : Chain (q + 1) W :=
    Finsupp.single (prismSimpNat H (simplexFace s i') j') ((-1 : ℚ) ^ (i'.val + j'.val))
  have hlt_eq : (∑ j : Fin (q + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val), term j i) =
      - ∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => i'.val ≤ j'.val), rterm i' j' := by
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun a ha => ⟨⟨a.2.val, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩,
        ⟨a.1.val - 1, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ ha
      have hij : i.val < j.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
    · rintro ⟨j₁, i₁⟩ ha₁ ⟨j₂, i₂⟩ ha₂ heq
      have h1 : i₁.val < j₁.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₁).2).2
      have h2 : i₂.val < j₂.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₂).2).2
      have hi_eq : i₁.val = i₂.val := congrArg (fun p => p.1.val) heq
      have hj_eq : j₁.val - 1 = j₂.val - 1 := congrArg (fun p => p.2.val) heq
      have hj : j₁ = j₂ := Fin.ext (by omega)
      have hi : i₁ = i₂ := Fin.ext hi_eq
      subst hj; subst hi; rfl
    · rintro ⟨i', j'⟩ hmem
      have hij : i'.val ≤ j'.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      refine ⟨⟨⟨j'.val + 1, by omega⟩, ⟨i'.val, by omega⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]; omega
      · ext <;> simp
    · rintro ⟨j, i⟩ ha
      have hij : i.val < j.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      dsimp only [term, rterm]
      rw [prismSimpNat_face_lt H s hnat j i hij, ← Finsupp.single_neg]
      congr 1
      have hexp : j.val + i.val = (i.val + (j.val - 1)) + 1 := by omega
      rw [hexp, pow_succ]; ring
  have hgt_eq : (∑ j : Fin (q + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val), term j i) =
      - ∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => j'.val < i'.val), rterm i' j' := by
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun a ha => ⟨⟨a.2.val - 1, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩,
        ⟨a.1.val, by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2; omega⟩⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ ha
      have hji : j.val + 1 < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; omega
    · rintro ⟨j₁, i₁⟩ ha₁ ⟨j₂, i₂⟩ ha₂ heq
      have h1 : j₁.val + 1 < i₁.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₁).2).2
      have h2 : j₂.val + 1 < i₂.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha₂).2).2
      have hi_eq : i₁.val - 1 = i₂.val - 1 := congrArg (fun p => p.1.val) heq
      have hj_eq : j₁.val = j₂.val := congrArg (fun p => p.2.val) heq
      have hj : j₁ = j₂ := Fin.ext hj_eq
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hj; subst hi; rfl
    · rintro ⟨i', j'⟩ hmem
      have hji : j'.val < i'.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      refine ⟨⟨⟨j'.val, by omega⟩, ⟨i'.val + 1, by omega⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]; omega
      · ext <;> simp
    · rintro ⟨j, i⟩ ha
      have hji : j.val + 1 < i.val := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
      dsimp only [term, rterm]
      rw [prismSimpNat_face_gt H s hnat j i hji, ← Finsupp.single_neg]
      congr 1
      have hexp : j.val + i.val = ((i.val - 1) + j.val) + 1 := by omega
      rw [hexp, pow_succ]; ring
  have hR_split : (∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1), rterm i' j') =
      (∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => i'.val ≤ j'.val), rterm i' j') +
      (∑ i' : Fin (q + 2), ∑ j' ∈ Finset.univ.filter (fun j' : Fin (q + 1) => j'.val < i'.val), rterm i' j') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have hdisj : ∀ j' : Fin (q + 1),
        rterm i' j' = (if i'.val ≤ j'.val then rterm i' j' else 0) + (if j'.val < i'.val then rterm i' j' else 0) := by
      intro j'
      by_cases hle : i'.val ≤ j'.val
      · have hgt : ¬ j'.val < i'.val := by omega
        simp [hle, hgt]
      · have hgt : j'.val < i'.val := by omega
        simp [hle, hgt]
    conv_lhs => arg 2; ext j'; rw [hdisj j']
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hL_full : (∑ j : Fin (q + 2), ∑ i : Fin (q + 3), term j i) =
      (Finsupp.single G 1 - Finsupp.single F 1) -
      (∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1), rterm i' j') := by
    simp_rw [hsplit_i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hdiag, hlt_eq, hgt_eq, hR_split]
    abel
  change (∑ j : Fin (q + 2), ∑ i : Fin (q + 3), term j i) +
    (∑ i' : Fin (q + 2), ∑ j' : Fin (q + 1), rterm i' j') = _
  rw [hL_full]; abel

end Route02.Line
end
end

-- LineProductA
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

def push (f : C(E,G)) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j G :=
  Finsupp.lmapDomain ℚ ℚ fun s : Simplex j E => f.comp s

lemma push_single (f : C(E,G)) (s : Simplex j E) (r : ℚ) :
    push f j (Finsupp.single s r) = Finsupp.single (f.comp s) r := by
  exact Finsupp.mapDomain_single

lemma push_comp (f : C(E,G)) (g : C(G,V)) (c : Chain j E) :
    push g j (push f j c) = push (g.comp f) j c := by
  refine Finsupp.induction_linear c (by simp) (fun _ _ h k => by simp only [map_add,h,k]) ?_
  intro s q
  rw [push_single,push_single,push_single]
  rfl

lemma push_boundary (f : C(E,G)) (c : Chain (j+1) E) :
    boundary j (push f _ c) = push f j (boundary j c) := by
  refine Finsupp.induction_linear c (by simp) (fun _ _ h k => by simp only [map_add,h,k]) ?_
  intro s q
  rw [push_single,boundary,boundary,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
    map_smul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push_single]
  rfl

-- Adapted from @William7743, #395528.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c729f8aae49817939ccfd3330250c3732f9093d0/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H2.lean
lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma push_in (f : C(E,G)) {X : Set E} {Y : Set G} (hf : MapsTo f X Y)
    {c : Chain j E} (hc : ChainIn X c) : ChainIn Y (push f j c) := by
  classical
  refine carry _ _ (fun s : Simplex j G => ∀ x, s x ∈ Y) ?_
  intro s hs t ht
  rw [push_single,Finsupp.single_apply] at ht
  split_ifs at ht with h
  · subst t
    exact fun x => hf (hc s hs x)
  · exact (ht rfl).elim

end Route02.Line
end
end

-- LineProductB
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

def level (t : ℝ) : C(E, ℝ × E) := ⟨fun x => (t,x), continuous_const.prodMk continuous_id⟩

def total (s : Simplex j E) : C(ℝ × BarySimplex j, ℝ × E) :=
  ⟨fun p => (p.1, s p.2),continuous_fst.prodMk (s.continuous.comp continuous_snd)⟩

def cyl (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) (ℝ × E) := prismOpNat total j

lemma cyl_one (s : Simplex j E) (q : ℚ) :
    cyl j (Finsupp.single s q) =
      q • ∑ i : Fin (j+1), Finsupp.single (prismSimpNat total s i) ((-1:ℚ)^i.val) :=
  Finsupp.linearCombination_single ℚ q s

lemma cyl_boundary (c : Chain (j+1) E) :
    boundary (j+1) (cyl (j+1) c) + cyl j (boundary j c) =
      push (level 1) _ c - push (level 0) _ c := by
  refine Finsupp.induction_linear c (by simp) (fun a b h k => ?_) ?_
  · simp only [map_add]
    rw [add_add_add_comm,h,k]
    abel
  intro s q
  have h := prismNat_boundary_succ total s ((level 0).comp s) ((level 1).comp s)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  change boundary _ (cyl _ _) + cyl _ _ = _ at h
  rw [push_single,push_single]
  have e : Finsupp.single s q = q • Finsupp.single s (1:ℚ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,map_smul,map_smul,map_smul,map_smul,← smul_add,h,smul_sub,
    Finsupp.smul_single,Finsupp.smul_single,smul_eq_mul,mul_one]

def raised (f : C(E,G)) : C(ℝ × E,ℝ × G) :=
  ⟨fun p => (p.1, f p.2), continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩

lemma cyl_push (f : C(E,G)) (c : Chain j E) :
    cyl j (push f j c) = push (raised f) _ (cyl j c) := by
  refine Finsupp.induction_linear c (by simp) (fun _ _ h k => by simp only [map_add,h,k]) ?_
  intro s q
  rw [push_single,cyl_one,cyl_one,map_smul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push_single]
  rfl

end Route02.Line
end
end

-- LineProductC
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

def squ : C(ℝ × ℝ,HSpace 1) :=
  ⟨fun x => square x.1 x.2, (square_diff 1).continuous⟩

def collapse : C(ℝ × ℝ × E, E × HSpace 1) :=
  ⟨fun p => (p.2.2, squ (p.2.1,p.1)), by fun_prop⟩

def cross (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+2) (E × HSpace 1) :=
  -((push collapse (j+2)).comp ((cyl (j+1)).comp (cyl j)))

lemma cross_eq (c : Chain j E) : cross j c = -push collapse _ (cyl _ (cyl _ c)) := rfl

theorem cross_cycle {c : Chain (j+1) E} (hc : IsCycle c) : IsCycle (cross _ c) := by
  have h₁ : (collapse (E := E)).comp (level 1) = collapse.comp (level 0) := by
    apply ContinuousMap.ext
    intro p
    change (p.2,square p.1 1) = (p.2,square p.1 0)
    rw [border p.1 1 (by simp),border p.1 0 (by simp)]
  have h₂ : (collapse (E := E)).comp (raised (level 1)) =
      collapse.comp (raised (level 0)) := by
    apply ContinuousMap.ext
    intro p
    change (p.2,square 1 p.1) = (p.2,square 0 p.1)
    rw [border 1 p.1 (by simp),border 0 p.1 (by simp)]
  change boundary j c = 0 at hc
  have h := cyl_boundary c
  rw [hc,map_zero,add_zero] at h
  change boundary (j+2) (cross _ c) = 0
  rw [cross_eq,map_neg,push_boundary,eq_sub_of_add_eq (cyl_boundary (cyl _ c)),h]
  simp only [map_sub,cyl_push,push_comp,h₁,h₂,sub_self,neg_zero]

end Route02.Line
end
end

-- LineIndex
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

def front (n : ℕ) (l : Fin 3) : Fin (n+3) := ⟨l.val,by omega⟩
def rear (n : ℕ) (l : Fin (n+1)) : Fin (n+3) := ⟨2+l.val,by omega⟩

lemma time_map {m k : ℕ} (j : Fin (m + 1)) (a : Fin (k+1) → Fin (m+2)) (w : BarySimplex k) :
    tauCoord j (_root_.stdSimplex.map a w) =
      ∑ r : Fin (k + 1), if j.val < (a r).val then w.val r else 0 := by
  simp only [tauCoord]
  have h1 : ∀ l : Fin (m + 2),
      (if j.val < l.val then (_root_.stdSimplex.map a w).val l else 0) =
      ∑ r : Fin (k + 1), if a r = l then (if j.val < l.val then w.val r else 0) else 0 := by
    intro l
    rw [stdSimplex_map_val_apply]
    by_cases hjl : j.val < l.val
    · simp only [hjl, ↓reduceIte]
    · simp only [hjl, ↓reduceIte, ite_self, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (a r)]
  · simp
  · intro l _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma earlier (n : ℕ) (j : Fin (n+2)) (x : BarySimplex 2) :
    tauCoord j (_root_.stdSimplex.map (front n) x) =
    (if j.val < 1 then x.val 1 else 0) + (if j.val < 2 then x.val 2 else 0) := by
  rw [time_map,Fin.sum_univ_three]
  simp [front]

lemma later (n : ℕ) (i : Fin (n+1)) (j : Fin (n+2))
    (x : BarySimplex 2) (hj : j.val < 2) :
    tauCoord i (_root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map (front n) x)) =
    (if i.val < 1 ∧ 1 ≤ j.val then x.val 1 else 0) + (if i.val < 1 then x.val 2 else 0) := by
  rw [_root_.stdSimplex.map_comp_apply,time_map,Fin.sum_univ_three]
  have h (a : Fin 3) : (projIdx j (front n a)).val =
      if a.val ≤ j.val then a.val else a.val - 1 := projIdx_val _ _
  have p : i.val < (projIdx j (front n 1)).val ↔ i.val < 1 ∧ 1 ≤ j.val := by
    rw [h]
    change i.val < (if (1:ℕ) ≤ j.val then 1 else 1-1) ↔ _
    split <;> omega
  have q : (projIdx j (front n 2)).val = 1 := by
    rw [h]
    change (if (2:ℕ) ≤ j.val then 2 else 2-1) = 1
    rw [if_neg (not_le.mpr hj)]
  have z : (projIdx j (front n 0)).val = 0 := by rw [h]; norm_num
  simp only [Function.comp_apply,z,Nat.not_lt_zero,↓reduceIte,zero_add,p,q]

end Route02.Line
end
end

-- LineEval
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

def piece (s : Simplex n E) (i : Fin (n+1)) (j : Fin (n+2)) :
    Simplex (n+2) (E × HSpace 1) :=
  collapse.comp (prismSimpNat total (prismSimpNat total s i) j)

def headS (s : Simplex (n+2) (E × HSpace 1)) : Simplex 2 (HSpace 1) :=
  ⟨fun x => (s (_root_.stdSimplex.map (front n) x)).2,
    continuous_snd.comp (s.continuous.comp (_root_.stdSimplex.continuous_map _))⟩

def tailS (s : Simplex (n+2) (E × HSpace 1)) : Simplex n E :=
  ⟨fun x => (s (_root_.stdSimplex.map (rear n) x)).1,
    continuous_fst.comp (s.continuous.comp (_root_.stdSimplex.continuous_map _))⟩

lemma head_formula (s : Simplex n E) (i : Fin (n+1)) (j : Fin (n+2)) (x : BarySimplex 2) :
    headS (piece s i j) x =
    square (tauCoord i (_root_.stdSimplex.map (projIdx j)
         (_root_.stdSimplex.map (front n) x)))
      (tauCoord j (_root_.stdSimplex.map (front n) x)) := rfl

lemma head_rest (s : Simplex n E) (i : Fin (n+1)) (j : Fin (n+2))
    (h : i ≠ 0 ∨ 2 ≤ j.val) :
    headS (piece s i j) = ContinuousMap.const _ base := by
  apply ContinuousMap.ext
  intro x
  rw [head_formula,earlier,ContinuousMap.const_apply]
  apply border
  by_cases hj : j.val < 2
  · have hi : ¬ i.val < 1 := by
      intro hi
      exact (h.resolve_right (not_le.mpr hj)) (Fin.ext (show i.val = 0 by omega))
    left
    rw [later n i j x hj]
    simp [hi]
  · have hj' : ¬ j.val < 1 := by omega
    exact Or.inr (Or.inr (Or.inl (by simp [hj,hj'])))

lemma head_zero (s : Simplex n E) : headS (piece s 0 0) = triangle false := by
  apply ContinuousMap.ext
  intro x
  rw [head_formula,earlier,later n _ _ _ (by simp)]
  simp only [Fin.val_zero]
  norm_num
  rfl

lemma head_one (s : Simplex n E) : headS (piece s 0 1) = triangle true := by
  apply ContinuousMap.ext
  intro x
  rw [head_formula,earlier,later n _ _ _ (by simp)]
  simp only [Fin.val_zero,Fin.val_one]
  norm_num
  rfl

end Route02.Line
end
end

-- LineCut
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

lemma tail_piece (s : Simplex n E) (j : Fin (n+2)) (h : j.val < 2) :
    tailS (piece s 0 j) = s := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map (projIdx (0 : Fin (n+1)))
    (_root_.stdSimplex.map (projIdx j) (_root_.stdSimplex.map (rear n) x))) = s x
  have e : (projIdx (0 : Fin (n+1)) ∘ projIdx j) ∘ rear n = id := by
    funext i
    apply Fin.ext
    simp only [Function.comp_apply,projIdx_val,Fin.val_zero,id_eq,rear]
    split_ifs <;> omega
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply,e,
    _root_.stdSimplex.map_id_apply]

def recover (n : ℕ) : Chain (n+2) (E × HSpace 1) →ₗ[ℚ] Chain n E :=
  Finsupp.linearCombination ℚ fun s =>
    alpha (Finsupp.single (headS s) 1) • Finsupp.single (tailS s) 1

lemma recover_single (s : Simplex (n+2) (E × HSpace 1)) (q : ℚ) :
    recover n (Finsupp.single s q) =
    q • alpha (Finsupp.single (headS s) 1) • Finsupp.single (tailS s) 1 :=
  Finsupp.linearCombination_single ℚ q s

lemma read_bad (s : Simplex n E) (i : Fin (n+1)) (j : Fin (n+2))
    (h : i ≠ 0 ∨ 2 ≤ j.val) (q : ℚ) :
    recover n (Finsupp.single (piece s i j) q) = 0 := by
  rw [recover_single,head_rest s i j h,alpha_const,zero_smul,smul_zero]

lemma read_good (s : Simplex n E) :
    (∑ j : Fin (n+2), recover n (Finsupp.single (piece s 0 j) ((-1:ℚ)^j.val))) =
      -Finsupp.single s 1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have z : (∑ j : Fin n, recover n (Finsupp.single (piece s 0 j.succ.succ)
      ((-1:ℚ) ^ j.succ.succ.val))) = 0 :=
    Finset.sum_eq_zero fun j _ => read_bad s 0 _ (Or.inr (by simp)) _
  rw [z,add_zero]
  have ae : alpha (Finsupp.single (triangle true) 1) -
       alpha (Finsupp.single (triangle false) 1) = 1 := by
    simpa only [sphereChain,map_sub] using alpha_sphere
  rw [show (0 : Fin (n+1)).succ = 1 from rfl, recover_single,recover_single,
    tail_piece s _ (by simp),tail_piece s _ (by simp),head_zero,head_one]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  rw [← sub_eq_add_neg,← sub_smul,← neg_sub,ae,neg_smul,one_smul]

end Route02.Line
end
end

-- LineCross
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G V : Type} [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace V] {n j : ℕ}

lemma cross_single (s : Simplex n E) (q : ℚ) :
    cross n (Finsupp.single s q) =
    -(q • ∑ i : Fin (n+1), (-1:ℚ)^i.val •
      ∑ j : Fin (n+2), Finsupp.single (piece s i j) ((-1:ℚ)^j.val)) := by
  rw [cross_eq,cyl_one,map_smul,map_sum,map_smul,map_sum]
  simp only [cyl_one,map_smul,map_sum,push_single,piece]

theorem recover_cross (c : Chain n E) : recover n (cross n c) = c := by
  refine Finsupp.induction_linear c (by simp) (fun _ _ h k => by simp only [map_add,h,k]) ?_
  intro s q
  rw [cross_single,map_neg,map_smul,map_sum,Finset.sum_eq_single (0 : Fin (n+1))]
  · rw [map_smul,map_sum,read_good,Fin.val_zero,pow_zero,one_smul,smul_neg,neg_neg,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  · intro i _ hi
    rw [map_smul,map_sum]
    rw [Finset.sum_eq_zero (fun j _ => read_bad s i j (Or.inl hi) _),smul_zero]
  · simp

lemma cross_carry (P : Simplex (n+2) (E × HSpace 1) → Prop) (c : Chain n E)
    (hp : ∀ s, c s ≠ 0 → ∀ i j, P (piece s i j)) :
    ∀ t, cross n c t ≠ 0 → P t := by
  classical
  refine carry (cross n) c P ?_
  intro s hs
  let U := Finsupp.supported ℚ ℚ {v | P v}
  have h : cross n (Finsupp.single s 1) ∈ U := by
    rw [cross_single]
    apply U.neg_mem
    apply U.smul_mem
    refine U.sum_mem (fun i _ => U.smul_mem _ ?_)
    refine U.sum_mem (fun j _ => (Finsupp.mem_supported ℚ _).mpr ?_)
    intro v hv
    have e := Finsupp.mem_support_iff.mp hv
    rw [Finsupp.single_apply] at e
    split_ifs at e with eq
    · subst v
      exact hp s hs i j
    · exact (e rfl).elim
  exact fun t ht => (Finsupp.mem_supported ℚ _).mp h (Finsupp.mem_support_iff.mpr ht)

lemma cross_in {X : Set E} {c : Chain n E} (h : ChainIn X c) :
    ChainIn (X ×ˢ line 1) (cross n c) := by
  refine cross_carry (fun t => ∀ x, t x ∈ X ×ˢ line 1) _ ?_
  intro s hs i j x
  exact ⟨h s hs (_root_.stdSimplex.map (projIdx i)
    (_root_.stdSimplex.map (projIdx j) x)),square_mem _ _⟩

end Route02.Line
end
end

-- LineSmooth
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bary (u : Param n) : Fin (n+1) → ℝ := Fin.cons (1 - ∑ i, u i) u

lemma bary_back (x : BarySimplex n) : bary (fun i => x.val i.succ) = x.val := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := x.property.2
    rw [Fin.sum_univ_succ] at h
    rw [bary,Fin.cons_zero]
    linarith
  · rw [bary,Fin.cons_succ]

lemma bary_smooth (k : ℕ) (i : Fin (n+1)) : ContDiff ℝ k fun u : Param n => bary u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [bary,Fin.cons_zero]
    fun_prop
  · simp only [bary,Fin.cons_succ]
    fun_prop

def affBase (i : Fin (n+1)) (u : Param (n+1)) : Param n := fun k =>
  ∑ l : Fin (n+2), if projIdx i l = k.succ then bary u l else 0

def height (i : Fin (n+1)) (u : Param (n+1)) : ℝ :=
  ∑ l : Fin (n+2), if i.val < l.val then bary u l else 0

lemma over_smooth (i : Fin (n+1)) (k : ℕ) : ContDiff ℝ k (affBase i) := by
  apply contDiff_pi.mpr
  intro a
  unfold affBase
  apply ContDiff.sum
  intro l _
  by_cases h : projIdx i l = a.succ
  · simp only [h,↓reduceIte]; exact bary_smooth k _
  · simp only [h,↓reduceIte]; exact contDiff_const

lemma height_smooth (i : Fin (n+1)) (k : ℕ) : ContDiff ℝ k (height i) := by
  unfold height
  apply ContDiff.sum
  intro l _
  by_cases h : i.val < l.val
  · simp only [h,↓reduceIte]; exact bary_smooth k _
  · simp only [h,↓reduceIte]; exact contDiff_const

lemma prism_smooth {s : Simplex n E} (h : IsSmoothSimplex s) (i : Fin (n+1)) :
    IsSmoothSimplex (prismSimpNat total s i) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun x => (height i x,g (affBase i x)),
    fun k => (height_smooth i k).prodMk ((hg k).comp (over_smooth i k)),?_⟩
  intro x
  change (_,_) = (tauCoord i x, s (_root_.stdSimplex.map (projIdx i) x))
  rw [← he]
  have e : affBase i (fun a => x.val a.succ) =
      fun a => (_root_.stdSimplex.map (projIdx i) x).val a.succ := by
    funext a
    simp only [bary_back,affBase,stdSimplex_map_val_apply]
  rw [e]
  simp only [height,tauCoord,bary_back]

end Route02.Line
end
end

-- LineApplied
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

lemma push_smooth_simplex {s : Simplex n E} (hs : IsSmoothSimplex s) (f : C(E,G))
    (hf : ∀ k : ℕ, ContDiff ℝ k f) : IsSmoothSimplex (f.comp s) := by
  obtain ⟨g,hg,he⟩ := hs
  exact ⟨f ∘ g,fun k => (hf k).comp (hg k),fun x => congrArg f (he x)⟩

lemma push_smooth (f : C(E,G)) (hf : ∀ k : ℕ, ContDiff ℝ k f)
    {c : Chain n E} (hc : IsSmoothChain c) : IsSmoothChain (push f _ c) := by
  classical
  refine carry (push f _) c IsSmoothSimplex ?_
  intro s hs t ht
  rw [push_single,Finsupp.single_apply] at ht
  split_ifs at ht with h
  · subst t
    exact push_smooth_simplex (hc s hs) f hf
  · exact (ht rfl).elim

lemma collapse_smooth (k : ℕ) : ContDiff ℝ k (collapse (E := E)) := by
  have h : ContDiff ℝ k (fun p : ℝ × ℝ × E => (p.2.1,p.1)) := by fun_prop
  have a : ContDiff ℝ k (fun p : ℝ × ℝ × E => p.2.2) := by fun_prop
  exact a.prodMk ((square_diff k).comp h)

theorem cross_smooth {c : Chain n E} (h : IsSmoothChain c) : IsSmoothChain (cross n c) := by
  refine cross_carry IsSmoothSimplex c ?_
  intro s hs i j
  exact push_smooth_simplex (prism_smooth (prism_smooth (h s hs) i) j) collapse collapse_smooth

theorem line_cross {X : Set E} {c : Chain (n+1) E}
    (h : ChainIn X c) (s : IsSmoothChain c) (z : IsCycle c) :
    ChainIn (X ×ˢ line 1) (cross _ c) ∧ IsSmoothChain (cross _ c) ∧
      IsCycle (cross _ c) ∧ recover _ (cross _ c) = c :=
  ⟨cross_in h,cross_smooth s,cross_cycle z,recover_cross _⟩

end Route02.Line
end
end

-- LineStokes
section
-- Adapted from @William7743, #395528. The ambient normed space is arbitrary.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c729f8aae49817939ccfd3330250c3732f9093d0/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76e85e0e2cfe8179e7a271b1e6e649757e341417/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean
-- Credit: @William7743
/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace Route02.VerifiedStokes

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

namespace W863BernsteinNatural


open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
end W863BernsteinNatural

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def simplexPeriodG (η : AmbientForm E n) (s : Simplex n E) : ℂ :=
  let g := simplexExtension s
  ∫ t in OMA.S_wp_hodge_conjecture.stdSimplex n, η (g t)
    (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))

def periodG (η : AmbientForm E n) (c : Chain n E) : ℂ :=
  c.sum fun s q => (q : ℂ) * simplexPeriodG η s

lemma period_formula (η : AmbientForm (E) n) (s : Simplex n (E))
    (g : Param n → E) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriodG η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (E) n) (g : Param (n+1) → E) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (E) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → E} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (E) n) (s : Simplex (n+1) (E))
    (g : Param (n+1) → E) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriodG η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (E) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (E)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriodG η (simplexFace s i)) =
      simplexPeriodG (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriodG (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

def periods (η : AmbientForm (E) n) :
    Chain n (E) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriodG η)

theorem periods_eq (η : AmbientForm (E) n) (c : Chain n (E)) :
    periods η c = periodG η c := by
  simp only [periods,Finsupp.linearCombination_apply,periodG,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (E) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (E)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,periodG]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

end
end SimplexStokes
end Route02.VerifiedStokes
end

-- LineSlope
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}
open MeasureTheory Metric
open scoped Interval
def par (f : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E)

def avg (f : ℝ × E → F) (x : E) := ∫ t : ℝ in 0..1, f (t,x)

lemma par_smooth {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (par f) := by
  exact (hf.fderiv_right (by simp)).clm_comp contDiff_const

lemma partial_slice {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    HasFDerivAt (fun y => f (t,y)) (par f (t,x)) x := by
  have hi : HasFDerivAt (fun y : E => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x)
  exact ((hf.differentiable (by simp) (t,x)).hasFDerivAt).comp x hi

lemma avg_deriv [FiniteDimensional ℝ E] [CompleteSpace F] {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) (x : E) : HasFDerivAt (avg f) (avg (par f) x) x := by
  have cp := (par_smooth hf).continuous
  have compact : IsCompact (uIcc 0 1 ×ˢ closedBall x 1 : Set (ℝ × E)) :=
    isCompact_uIcc.prod (isCompact_closedBall x 1)
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cp.continuousOn
  have c (y : E) : Continuous fun t : ℝ => f (t,y) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have d (y : E) : Continuous fun t : ℝ => par f (t,y) :=
    cp.comp (continuous_id.prodMk continuous_const)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f (t,y)) (F' := fun y t => par f (t,y))
    (μ := volume) (bound := fun _ => M) (ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun y => (c y).aestronglyMeasurable
  · exact (c x).intervalIntegrable _ _
  · exact (d x).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy =>
      hM (t,y) ⟨uIoc_subset_uIcc ht,ball_subset_closedBall hy⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ y _ => partial_slice hf t y

end Route02.Line
end
end

-- LineCalc
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}
abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℂ

lemma smooth_of_left [FiniteDimensional ℝ F] (a : E →L[ℝ] F)
    (ha : Function.Injective a) {f : D → E} {r : WithTop ℕ∞}
    (h : ContDiff ℝ r (fun x => a (f x))) : ContDiff ℝ r f := by
  obtain ⟨b,hb⟩ := a.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have e : f = b.toContinuousLinearMap ∘ fun x => a (f x) := by
    funext x
    exact (LinearMap.congr_fun hb (f x)).symm
  rw [e]
  exact b.toContinuousLinearMap.contDiff.comp h

lemma empty_inj : Function.Injective (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)) := by
  intro a b h
  ext v
  rw [Subsingleton.elim v 0]
  exact h

lemma finite_alt [FiniteDimensional ℝ E] (m : ℕ) : FiniteDimensional ℝ (Alt E m) := by
  induction m with
  | zero =>
    exact FiniteDimensional.of_injective
      (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).toLinearMap empty_inj
  | succ m ih =>
    letI := ih
    let A := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℂ) (n := m)
    exact FiniteDimensional.of_injective A.toLinearMap A.injective

lemma smooth_alt [FiniteDimensional ℝ E] {f : D → Alt E n} {r : WithTop ℕ∞}
    (h : ∀ v, ContDiff ℝ r (fun x => f x v)) : ContDiff ℝ r f := by
  induction n with
  | zero => exact smooth_of_left _ empty_inj (h 0)
  | succ n ih =>
    letI := finite_alt (E := E) n
    let A := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)
    let L : Alt E (n+1) →L[ℝ] (E →L[ℝ] Alt E n) := A.toContinuousLinearMap
    have hi : Function.Injective L := A.injective
    refine smooth_of_left (D := D) (E := Alt E (n+1)) (F := E →L[ℝ] Alt E n)
      (f := f) (r := r) L hi ?_
    apply contDiff_clm_apply_iff.mpr
    intro u
    exact ih (f := fun x => L (f x) u) (fun v => h (Fin.cons u v))

end Route02.Line
end
end

-- LineNorm
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

open MeasureTheory
lemma avg_fderiv [FiniteDimensional ℝ E] [CompleteSpace F] {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) : fderiv ℝ (avg f) = avg (par f) :=
  funext fun x => (avg_deriv hf x).fderiv

lemma avg_smooth [FiniteDimensional ℝ E] [CompleteSpace F] {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (avg f) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing F with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (avg f) from
      fun x => (avg_deriv hf x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨fun x => (avg_deriv hf x).differentiableAt,
      fun he => by simp at he,by rw [avg_fderiv hf]; exact ih (par_smooth hf)⟩

lemma avg_apply [CompleteSpace F] [CompleteSpace G] (L : F →L[ℝ] G) {f : ℝ × E → F}
    (hf : Continuous f) (x : E) :
    L (avg f x) = ∫ t : ℝ in 0..1, L (f (t,x)) := by
  have h : Continuous fun t : ℝ => f (t,x) :=
    hf.comp (continuous_id.prodMk continuous_const)
  exact (L.intervalIntegral_comp_comm (h.intervalIntegrable (μ := volume) (0:ℝ) 1)).symm

lemma avg_fderiv_apply [FiniteDimensional ℝ E] [CompleteSpace F] {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) (x v : E) :
    fderiv ℝ (avg f) x v = ∫ t : ℝ in 0..1, fderiv ℝ f (t,x) (0,v) := by
  rw [avg_fderiv hf]
  exact avg_apply (ContinuousLinearMap.apply ℝ F v) (par_smooth hf).continuous x

end Route02.Line
end
end

-- LineForm
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

open Route02.VerifiedStokes.SimplexStokes

def vt (v : Fin n → E) : Fin (n+1) → ℝ × E := Fin.cons ((1:ℝ),(0:E)) (fun i => ((0:ℝ), v i))
def horiz (v : Fin n → E) : Fin n → ℝ × E := fun i => (0,v i)
def contract (a : Alt (ℝ × E) (n+1)) : Alt E n :=
  ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ℝ × E) (F := ℂ) (n := n) a) (1,0)).compContinuousLinearMap
    (ContinuousLinearMap.inr ℝ ℝ E)

lemma contract_eval (a : Alt (ℝ × E) (n+1)) (v : Fin n → E) :
    contract a v = a (vt v) := rfl

def K (a : AmbientForm (ℝ × E) (n+1)) : AmbientForm E n :=
  avg fun p => contract (a p)

lemma contract_smooth [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (fun p => contract (a p)) := by
  apply smooth_alt
  intro v
  simp only [contract_eval]
  exact (ContinuousAlternatingMap.apply ℝ _ ℂ (vt v)).contDiff.comp ha

lemma K_smooth [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (K a) := by
  letI := finite_alt (E := E) n
  exact avg_smooth (contract_smooth ha)

lemma K_eval [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) (x : E) (v : Fin n → E) :
    K a x v = ∫ t : ℝ in 0..1, a (t,x) (vt v) := by
  letI := finite_alt (E := E) n
  exact avg_apply (ContinuousAlternatingMap.apply ℝ E ℂ v) (contract_smooth ha).continuous x

lemma K_deriv [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) (x : E) (v : Fin n → E) (u : E) :
    fderiv ℝ (fun y => K a y v) x u =
    ∫ t : ℝ in 0..1, fderiv ℝ (fun p => a p (vt v)) (t,x) (0,u) := by
  have h : ContDiff ℝ ∞ (fun p => a p (vt v)) :=
    (ContinuousAlternatingMap.apply ℝ _ ℂ (vt v)).contDiff.comp ha
  have e : (fun y => K a y v) = avg (fun p => a p (vt v)) :=
    funext (fun y => K_eval ha y v)
  rw [e,avg_fderiv_apply h]

end Route02.Line
end
end

-- LineShift
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

lemma dsum {a : AmbientForm E n} (ha : ContDiff ℝ ∞ a) (x : E) (v : Fin (n+1) → E) :
    extDeriv a x v = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => a y (i.removeNth v)) x (v i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using
    extDeriv_apply (ha.differentiable (by simp) x) v

lemma diffeval {a : AmbientForm E n} (ha : ContDiff ℝ ∞ a) (v : Fin n → E) (u : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => a y v) x u) := by
  have he : ContDiff ℝ ∞ (fun y => a y v) :=
    (ContinuousAlternatingMap.apply ℝ E ℂ v).contDiff.comp ha
  exact (he.fderiv_right (by simp)).clm_apply contDiff_const

lemma smooth_d [FiniteDimensional ℝ E] {a : AmbientForm E n} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (extDeriv a) := by
  apply smooth_alt
  intro v
  simp only [dsum ha]
  apply ContDiff.sum
  exact fun i _ => contDiff_const.mul (diffeval ha _ _)

def pb (f : E → F) (a : AmbientForm F n) : AmbientForm E n :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma pb_apply (f : E → F) (a : AmbientForm F n) (x : E) (v : Fin n → E) :
    pb f a x v = a (f x) (fun i => fderiv ℝ f x (v i)) := rfl

lemma pb_smooth [FiniteDimensional ℝ E] {f : E → F} (hf : ContDiff ℝ ∞ f)
    {a : AmbientForm F n} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (pb f a) := by
  apply smooth_alt
  intro v
  exact Route02.VerifiedStokes.SimplexStokes.eval_smooth
    (v := fun x i => fderiv ℝ f x (v i)) (ha.comp hf)
    (fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const)

lemma pb_d {f : E → F} (hf : ContDiff ℝ ∞ f) {a : AmbientForm F n} (ha : ContDiff ℝ ∞ a) :
    extDeriv (pb f a) = pb f (extDeriv a) := by
  funext x
  exact extDeriv_pullback (ha.differentiable (by simp) (f x))
    (hf.contDiffAt (x := x)) (by simp; decide)

lemma pb_comp {f : E → F} (hf : ContDiff ℝ ∞ f) {g : F → G}
    (hg : ContDiff ℝ ∞ g) (a : AmbientForm G n) :
    pb f (pb g a) = pb (g ∘ f) a := by
  funext x
  ext v
  rw [pb_apply,pb_apply,pb_apply,
    fderiv_comp x (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  rfl

end Route02.Line
end
end

-- LineUnit
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

open MeasureTheory
lemma time_FTC {a : AmbientForm (ℝ × E) n} (ha : ContDiff ℝ ∞ a)
    (x : E) (v : Fin n → ℝ × E) :
    (∫ t : ℝ in 0..1, fderiv ℝ (fun p => a p v) (t,x) (1,0)) =
       a (1,x) v - a (0,x) v := by
  have h : ContDiff ℝ ∞ (fun p => a p v) :=
    (ContinuousAlternatingMap.apply ℝ _ ℂ v).contDiff.comp ha
  have d (t : ℝ) : HasDerivAt (fun z => a (z,x) v)
      (fderiv ℝ (fun p => a p v) (t,x) (1,0)) t := by
    have hi : HasDerivAt (fun z : ℝ => (z,x)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t hi
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) ?_
  exact ((diffeval ha v (1,0)).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

lemma vt_remove (v : Fin (n+1) → E) (i : Fin (n+1)) :
    i.succ.removeNth (vt v) = vt (i.removeNth v) :=
  Fin.cons_comp_succ_succAbove (1,0) (horiz v) i

lemma d_vertical {a : AmbientForm (ℝ × E) (n+1)} (ha : ContDiff ℝ ∞ a)
    (p : ℝ × E) (v : Fin (n+1) → E) :
    extDeriv a p (vt v) =
      fderiv ℝ (fun q => a q (horiz v)) p (1,0) -
        ∑ i : Fin (n+1), (-1:ℂ)^i.val *
          fderiv ℝ (fun q => a q (vt (i.removeNth v))) p (0,v i) := by
  rw [dsum ha,Fin.sum_univ_succ]
  have z : (0 : Fin (n+2)).removeNth (vt v) = horiz v := by
    rw [Fin.removeNth_zero]
    funext i
    simp [vt,Fin.tail,horiz]
  rw [z,Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have eq : vt v i.succ = (0,v i) := Fin.cons_succ _ _ _
  rw [vt_remove,eq,Fin.val_succ,pow_succ,mul_neg_one,neg_mul]

end Route02.Line
end
end

-- LineBoundary
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

open MeasureTheory

lemma cartan [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) (x : E) (v : Fin (n+1) → E) :
    K (extDeriv a) x v = a (1,x) (horiz v) - a (0,x) (horiz v) -
      extDeriv (K a) x v := by
  let F (i : Fin (n+1)) (t : ℝ) := (-1:ℂ)^i.val *
    fderiv ℝ (fun q => a q (vt (i.removeNth v))) (t,x) (0,v i)
  have hf (i : Fin (n+1)) : Continuous (F i) :=
    continuous_const.mul ((diffeval ha _ _).continuous.comp (continuous_id.prodMk continuous_const))
  have hF : ∀ i ∈ Finset.univ, IntervalIntegrable (F i) volume 0 1 :=
    fun i _ => (hf i).intervalIntegrable _ _
  have hsum : Continuous (fun t => ∑ i, F i t) :=
    continuous_finsetSum _ (fun i _ => hf i)
  have ht : Continuous (fun t => fderiv ℝ (fun q => a q (horiz v)) (t,x) (1,0)) :=
    (diffeval ha _ _).continuous.comp (continuous_id.prodMk continuous_const)
  rw [K_eval (smooth_d ha),dsum (K_smooth ha)]
  simp_rw [d_vertical ha, K_deriv ha]
  rw [intervalIntegral.integral_sub (ht.intervalIntegrable _ _) (hsum.intervalIntegrable _ _),
    time_FTC ha,intervalIntegral.integral_finsetSum hF]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  exact intervalIntegral.integral_const_mul _ _

end Route02.Line
end
end

-- LineRank
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

lemma alt_flat (a : Alt E (n+1)) (g : Param n →L[ℝ] E) (v : Fin (n+1) → Param n) :
    a (fun i => g (v i)) = 0 := by
  have hd : ¬ LinearIndependent ℝ v := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp [Param] at hle
  exact (a.compContinuousLinearMap g).toAlternatingMap.map_linearDependent v hd

lemma alt_time (a : Alt (ℝ × E) (n+2)) (g : Param n →L[ℝ] E)
    (v : Fin (n+2) → Param n) (t : Fin (n+2) → ℝ) :
    a (fun i => (t i,g (v i))) = 0 := by
  let L : ℝ × Param n →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod (g.comp (ContinuousLinearMap.snd ℝ ℝ _))
  let w := fun i => (t i,v i)
  have hd : ¬ LinearIndependent ℝ w := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp [Param,Module.finrank_prod] at hle
    omega
  exact (a.compContinuousLinearMap L).toAlternatingMap.map_linearDependent w hd

def AxisZero (a : AmbientForm (ℝ × E) (n+1)) : Prop :=
  ∀ (p : ℝ × E) (g : Param n →L[ℝ] E)
    (v : Fin (n+1) → Param n) (t : Fin (n+1) → ℝ), a p (fun i => (t i,g (v i))) = 0

def scaleTime (p : ℝ × ℝ × E) := (p.1*p.2.1,p.2.2)

lemma scale_diff : ContDiff ℝ ∞ (scaleTime (E := E)) := by unfold scaleTime; fun_prop

lemma scale_deriv (p v : ℝ × ℝ × E) :
    fderiv ℝ scaleTime p v = (p.1*v.2.1+v.1*p.2.1,v.2.2) := by
  let A := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  let B := (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
  let C := (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
  have h := ((A.hasFDerivAt (x := p)).mul B.hasFDerivAt).prodMk C.hasFDerivAt
  change fderiv ℝ (fun x => ((⇑A * ⇑B) x,C x)) p v = _
  rw [h.fderiv]
  change (p.1*v.2.1+p.2.1*v.1,v.2.2) = _
  rw [mul_comm p.2.1 v.1]

end Route02.Line
end
end

-- LineKernel
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

open MeasureTheory

def H (a : AmbientForm (ℝ × E) (n+1)) := K (pb scaleTime a)

lemma H_smooth [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (H a) :=
  K_smooth (pb_smooth scale_diff ha)

lemma H_axis [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+2)}
    (ha : ContDiff ℝ ∞ a) : AxisZero (H a) := by
  intro p g v u
  unfold H
  rw [K_eval (pb_smooth scale_diff ha)]
  have z (t : ℝ) : pb scaleTime a (t,p) (vt (fun i => (u i,g (v i)))) = 0 := by
    let z := vt (fun i => (u i,g (v i)))
    let b (i : Fin (n+2)) := fderiv ℝ scaleTime (t,p) (z i)
    let w : Fin (n+2) → Param n := Fin.cons 0 v
    have e : b = fun i => ((b i).1,g (w i)) := by
      funext i
      refine Prod.ext rfl ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [b,z,w,scale_deriv,vt]
    change a (scaleTime (t,p)) b = 0
    rw [e]
    exact alt_time _ _ _ _
  simp only [z, intervalIntegral.integral_zero]

lemma H_d [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)} (ha : ContDiff ℝ ∞ a)
    (p : ℝ × E) (g : Param n →L[ℝ] E) (v : Fin (n+1) → Param n) (u : Fin (n+1) → ℝ) :
    extDeriv (H a) p (fun i => (u i,g (v i))) = a p (fun i => (u i,g (v i))) := by
  let z := fun i => (u i,g (v i))
  have k := cartan (pb_smooth scale_diff ha) p z
  rw [pb_d scale_diff ha] at k
  have e := H_axis (smooth_d ha) p g v u
  change H (extDeriv a) p z = pb scaleTime a (1,p) (horiz z) -
    pb scaleTime a (0,p) (horiz z) - extDeriv (H a) p z at k
  have f : pb scaleTime a (1,p) (horiz z) = a p z := by
    simp [pb_apply,scale_deriv,horiz,scaleTime,z]
  have h : pb scaleTime a (0,p) (horiz z) = 0 := by
    have k' := alt_flat (a (scaleTime (0,p))) ((ContinuousLinearMap.inr ℝ ℝ E).comp g) v
    simpa [pb_apply,scale_deriv,horiz,z] using k'
  rw [f,h,sub_zero] at k
  exact (sub_eq_zero.mp ((k.symm).trans e)).symm

end Route02.Line
end
end

-- LinePull
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}
open Route02.VerifiedStokes.SimplexStokes Route02.VerifiedStokes.W863SimplexInterior
open MeasureTheory

lemma eval_simplex {s : Simplex n E} (hs : IsSmoothSimplex s) (f : C(E,F))
    (hf : ContDiff ℝ ∞ f) (a : AmbientForm F n) :
    simplexPeriodG a (f.comp s) = simplexPeriodG (pb f a) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h := contDiff_infty.mpr hg
  rw [period_formula a (f.comp s) _ (hf.comp h) (fun x => congrArg f (he x)),
    period_formula _ _ _ h he]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [fderiv_comp x (hf.differentiable (by simp) _) (h.differentiable (by simp) _),pb_apply]
  rfl

lemma eval_push {c : Chain n E} (hc : IsSmoothChain c) (f : C(E,F))
    (hf : ContDiff ℝ ∞ f) (a : AmbientForm F n) :
    periods a (push f n c) = periods (pb f a) c := by
  classical
  have e : c = ∑ x ∈ c.support, c x • Finsupp.single x (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  simp only [map_smul,push_single,periods,Finsupp.linearCombination_single,one_smul,
    eval_simplex (hc _ (Finsupp.mem_support_iff.mp hs)) f hf]



lemma same_prism (s : Simplex n E) (hs : IsSmoothSimplex s) (i : Fin (n+1))
    (a b : AmbientForm (ℝ × E) (n+1)) (eq : ∀ (p : ℝ × E) (g : Param n →L[ℝ] E)
    (v : Fin (n+1) → Param n) (t : Fin (n+1) → ℝ),
    a p (fun j => (t j,g (v j))) = b p (fun j => (t j,g (v j)))) :
    simplexPeriodG a (prismSimpNat total s i) = simplexPeriodG b (prismSimpNat total s i) := by
  obtain ⟨g,hg,he⟩ := hs
  let f (x : Param (n+1)) := (height i x, g (affBase i x))
  have h : ContDiff ℝ ∞ f := contDiff_infty.mpr fun k =>
    (height_smooth i k).prodMk ((hg k).comp (over_smooth i k))
  have h₀ (x : BarySimplex (n+1)) : f (affine x) = prismSimpNat total s i x := by
    change (height i (affine x),g (affBase i (affine x))) = (tauCoord i x, s (_root_.stdSimplex.map (projIdx i) x))
    rw [← he]
    have e : affBase i (fun a => x.val a.succ) =
        fun a => (_root_.stdSimplex.map (projIdx i) x).val a.succ := by
      funext a
      simp only [bary_back,affBase,stdSimplex_map_val_apply]
    simp only [affine,e,height,tauCoord,bary_back]
  rw [period_formula a _ f h h₀, period_formula b _ f h h₀]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hf := ((height_smooth i 1).differentiable (by simp) x).hasFDerivAt
  have ha := ((over_smooth i 1).differentiable (by simp) x).hasFDerivAt
  have hd := ((hg 1).differentiable (by simp) (affBase i x)).hasFDerivAt
  have e : fderiv ℝ f x = (fderiv ℝ (height i) x).prod
      ((fderiv ℝ g (affBase i x)).comp (fderiv ℝ (affBase i) x)) :=
    (hf.prodMk (hd.comp x ha)).fderiv
  rw [e]
  exact eq _ (fderiv ℝ g (affBase i x))
    (fun j => fderiv ℝ (affBase i) x (basisVec j))
    (fun j => fderiv ℝ (height i) x (basisVec j))

end Route02.Line
end
end

-- LineLegacy
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

lemma level_smooth (t : ℝ) : ContDiff ℝ ∞ (level (E := E) t) := by
  exact contDiff_const.prodMk contDiff_id

lemma level_deriv (t : ℝ) (x v : E) : fderiv ℝ (level t) x v = (0,v) := by
  have h : HasFDerivAt (level t) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x)
  rw [h.fderiv]
  rfl

lemma up [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) : pb (level 1) (H a) = K a := by
  funext x
  ext v
  rw [pb_apply]
  simp only [level_deriv]
  unfold H
  rw [K_eval (pb_smooth scale_diff ha),K_eval ha]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [pb_apply]
  have e (i : Fin (n+1)) : fderiv ℝ scaleTime (t,level 1 x)
      (vt (fun i => (0,v i)) i) = vt v i := by
    rw [scale_deriv]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [vt,level]
  simp only [e]
  have hx : scaleTime (t,level 1 x) = (t,x) := by simp [scaleTime,level]
  rw [hx]

lemma down [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) : pb (level 0) (H a) = 0 := by
  funext x
  ext v
  rw [pb_apply]
  simp only [level_deriv]
  unfold H
  rw [K_eval (pb_smooth scale_diff ha)]
  have z (t : ℝ) : pb scaleTime a (t,level 0 x) (vt (fun i => (0,v i))) = 0 := by
    rw [pb_apply]
    apply ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (n+1))
    simp [scale_deriv,vt,level]
  simp only [z,intervalIntegral.integral_zero]
  rfl

end Route02.Line
end
end

-- LineBase
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}
open Route02.VerifiedStokes.SimplexStokes Route02.VerifiedStokes.W863SimplexInterior
open MeasureTheory

lemma smooth_face {s : Simplex (n+1) E} (hs : IsSmoothSimplex s) (a : Fin (n+2)) :
    IsSmoothSimplex (simplexFace s a) := by
  obtain ⟨g,hg,he⟩ := hs
  let f (x : Param n) : Param (n+1) := fun i =>
    ∑ l : Fin (n+1), if a.succAbove l = i.succ then bary x l else 0
  have h (k : ℕ) : ContDiff ℝ k f := by
    apply contDiff_pi.mpr
    intro i
    unfold f
    apply ContDiff.sum
    intro l _
    by_cases e : a.succAbove l = i.succ
    · simp only [e,↓reduceIte]
      exact bary_smooth _ _
    · simp only [e,↓reduceIte]
      exact contDiff_const
  refine ⟨g ∘ f,fun k => (hg k).comp (h k),fun x => ?_⟩
  change g _ = s (_root_.stdSimplex.map a.succAbove x)
  rw [← he]
  apply congrArg g
  funext i
  simp only [f,bary_back,stdSimplex_map_val_apply]

lemma smooth_bdy {c : Chain (n+1) E} (h : IsSmoothChain c) :
    IsSmoothChain (boundary n c) := by
  classical
  refine carry (boundary n) c IsSmoothSimplex ?_
  intro s hs t ht
  rw [boundary,Finsupp.linearCombination_single,one_smul,Finsupp.finset_sum_apply] at ht
  by_contra no
  apply ht
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : simplexFace s i ≠ t := fun e => no (e ▸ smooth_face (h s hs) i)
  simp [Finsupp.single_apply,ne]

lemma smooth_cyl {c : Chain n E} (h : IsSmoothChain c) :
    IsSmoothChain (cyl n c) := by
  classical
  refine carry (cyl n) c IsSmoothSimplex ?_
  intro s hs t ht
  rw [cyl_one,one_smul,Finsupp.finset_sum_apply] at ht
  by_contra no
  apply ht
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : prismSimpNat total s i ≠ t := fun e => no (e ▸ prism_smooth (h s hs) i)
  simp [Finsupp.single_apply,ne]

end Route02.Line
end
end

-- LinePeriod
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}
open Route02.VerifiedStokes.SimplexStokes Route02.VerifiedStokes.W863SimplexInterior
open MeasureTheory

lemma agree_cyl {c : Chain n E} (hc : IsSmoothChain c)
    (a b : AmbientForm (ℝ × E) (n+1)) (eq : ∀ (p : ℝ × E) (g : Param n →L[ℝ] E)
    (v : Fin (n+1) → Param n) (t : Fin (n+1) → ℝ),
    a p (fun j => (t j,g (v j))) = b p (fun j => (t j,g (v j)))) :
    periods a (cyl n c) = periods b (cyl n c) := by
  classical
  have e : c = ∑ x ∈ c.support, c x • Finsupp.single x (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  simp only [map_smul,cyl_one,one_smul,map_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [periods,Finsupp.linearCombination_single,same_prism s h i a b eq]

lemma period_zero (c : Chain n E) :
    periods (0 : AmbientForm E n) c = 0 := by
  simp [periods_eq,periodG,simplexPeriodG]

lemma H_cyl [FiniteDimensional ℝ E] {c : Chain n E} (hc : IsSmoothChain c)
    {a : AmbientForm (ℝ × E) (n+2)} (ha : ContDiff ℝ ∞ a) :
    periods (H a) (cyl n c) = 0 := by
  rw [agree_cyl hc (H a) 0 (fun p g v t => H_axis ha p g v t),period_zero]

theorem prism_formula [FiniteDimensional ℝ E] {c : Chain (n+1) E}
    (hc : IsSmoothChain c) {a : AmbientForm (ℝ × E) (n+2)} (ha : ContDiff ℝ ∞ a) :
    periods a (cyl _ c) = periods (K a) c := by
  have hg : ContDiff ℝ 1 (H a) := by
    simpa using contDiff_infty.mp (H_smooth ha) 1
  rw [← agree_cyl hc (extDeriv (H a)) a (H_d ha),
    ← stokes_chain hg (smooth_cyl hc),eq_sub_of_add_eq (cyl_boundary c),
    map_sub,map_sub,H_cyl (smooth_bdy hc) ha,
    eval_push hc _ (level_smooth 1),eval_push hc _ (level_smooth 0),up ha,down ha,
    period_zero,sub_zero,sub_zero]

end Route02.Line
end
end

-- LineProductD
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}
open Route02.VerifiedStokes.SimplexStokes Route02.VerifiedStokes.W863SimplexInterior
open MeasureTheory

def spread (f : C(E × HSpace 1,F)) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+2) F :=
  (push f _).comp (cross j)

def slant (f : C(E × HSpace 1,F)) (a : AmbientForm F (n+2)) : AmbientForm E n :=
  K (K (pb (f.comp collapse) a))

lemma deck_diff {f : C(E × HSpace 1,F)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f.comp collapse) :=
  hf.comp (contDiff_infty.mpr collapse_smooth)

lemma slant_smooth [FiniteDimensional ℝ E] {f : C(E × HSpace 1,F)}
    (hf : ContDiff ℝ ∞ f) {a : AmbientForm F (n+2)} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (slant f a) :=
  K_smooth (K_smooth (pb_smooth (deck_diff hf) ha))

lemma spread_smooth {f : C(E × HSpace 1,F)} (hf : ContDiff ℝ ∞ f)
    {c : Chain n E} (h : IsSmoothChain c) : IsSmoothChain (spread f n c) :=
  push_smooth f (contDiff_infty.mp hf) (cross_smooth h)

theorem spread_period [FiniteDimensional ℝ E] {f : C(E × HSpace 1,F)}
    (hf : ContDiff ℝ ∞ f) {c : Chain (n+1) E} (h : IsSmoothChain c)
    {a : AmbientForm F (n+1+2)} (ha : ContDiff ℝ ∞ a) :
    periods a (spread f _ c) = -periods (slant f a) c := by
  change periods a (push f _ (cross _ c)) = _
  rw [cross_eq,map_neg,map_neg,push_comp,
    eval_push (smooth_cyl (smooth_cyl h)) _ (deck_diff hf),
    prism_formula (smooth_cyl h) (pb_smooth (deck_diff hf) ha),
    prism_formula h (K_smooth (pb_smooth (deck_diff hf) ha))]
  rfl

lemma pb_level (a : AmbientForm (ℝ × E) n) (t : ℝ) (x : E) (v : Fin n → E) :
    pb (level t) a x v = a (t,x) (horiz v) := by
  rw [pb_apply]
  simp only [level_deriv]
  rfl

end Route02.Line
end
end

-- LineCompare
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

lemma wrapped_smooth (t : ℝ) : ContDiff ℝ ∞ (raised (level (E := E) t)) :=
  contDiff_fst.prodMk ((level_smooth t).comp contDiff_snd)

lemma wrapped_deriv (t : ℝ) (p v : ℝ × E) :
    fderiv ℝ (raised (level t)) p v = (v.1,0,v.2) := by
  let A := ContinuousLinearMap.fst ℝ ℝ E
  let B := ContinuousLinearMap.snd ℝ ℝ E
  have h := (A.hasFDerivAt (x := p)).prodMk
    ((hasFDerivAt_const t p (𝕜 := ℝ)).prodMk B.hasFDerivAt)
  change fderiv ℝ (fun y => (A y,t,B y)) p v = _
  rw [h.fderiv]
  rfl

lemma wrap_K [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    pb (level t) (K a) = K (pb (raised (level t)) a) := by
  funext x
  ext v
  rw [pb_level,K_eval ha,K_eval (pb_smooth (wrapped_smooth t) ha)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [pb_apply]
  have eq : (fun i => fderiv ℝ (raised (level t)) (s,x) (vt v i)) =
      vt (horiz v) := by
    funext i
    rw [wrapped_deriv]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [vt,horiz]
  rw [eq]
  rfl

lemma first_ends {f : C(E × HSpace 1,F)} (hf : ContDiff ℝ ∞ f) (a : AmbientForm F n) :
    pb (level 1) (pb (f.comp collapse) a) = pb (level 0) (pb (f.comp collapse) a) := by
  have h : f.comp collapse ∘ (level 1) = f.comp collapse ∘ (level 0) := by
    funext p
    change f (p.2,square p.1 1) = f (p.2,square p.1 0)
    rw [border p.1 1 (by simp),border p.1 0 (by simp)]
  rw [pb_comp (level_smooth 1) (deck_diff hf),pb_comp (level_smooth 0) (deck_diff hf),h]

lemma second_ends {f : C(E × HSpace 1,F)} (hf : ContDiff ℝ ∞ f) (a : AmbientForm F n) :
    pb (raised (level 1)) (pb (f.comp collapse) a) =
      pb (raised (level 0)) (pb (f.comp collapse) a) := by
  have h : f.comp collapse ∘ (raised (level 1)) = f.comp collapse ∘ (raised (level 0)) := by
    funext p
    change f (p.2,square 1 p.1) = f (p.2,square 0 p.1)
    rw [border 1 p.1 (by simp),border 0 p.1 (by simp)]
  rw [pb_comp (wrapped_smooth 1) (deck_diff hf),
    pb_comp (wrapped_smooth 0) (deck_diff hf),h]

end Route02.Line
end
end

-- LineClosed
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open scoped ContDiff
variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n j : ℕ}

lemma ends_cartan [FiniteDimensional ℝ E] {a : AmbientForm (ℝ × E) (n+1)}
    (ha : ContDiff ℝ ∞ a) (e : pb (level 1) a = pb (level 0) a) :
    K (extDeriv a) = - extDeriv (K a) := by
  funext x
  ext v
  rw [cartan ha,← pb_level,← pb_level,e,sub_self,zero_sub]
  rfl

lemma K_neg {a : AmbientForm (ℝ × E) (n+1)} : K (-a) = -K a := by
  have eq : (fun x => contract ((-a) x)) = fun x => -contract (a x) := by
    funext x
    ext v
    rw [contract_eval]
    rfl
  unfold K
  rw [eq]
  funext x
  simp [avg]

theorem slant_d [FiniteDimensional ℝ E] {f : C(E × HSpace 1,F)}
    (hf : ContDiff ℝ ∞ f) {a : AmbientForm F (n+2)} (ha : ContDiff ℝ ∞ a) :
    extDeriv (slant f a) = slant (n := n+1) f (extDeriv a) := by
  have smooth := pb_smooth (deck_diff hf) ha
  have e : pb (level 1) (K (pb (f.comp collapse) a)) =
      pb (level 0) (K (pb (f.comp collapse) a)) := by
    rw [wrap_K smooth,wrap_K smooth,second_ends hf]
  unfold slant
  rw [← pb_d (deck_diff hf) ha, ends_cartan smooth (first_ends hf a), K_neg,
    ends_cartan (K_smooth smooth) e,neg_neg]

lemma slant_eval [FiniteDimensional ℝ E] {f : C(E × HSpace 1,F)}
    (hf : ContDiff ℝ ∞ f) {a : AmbientForm F (n+2)} (ha : ContDiff ℝ ∞ a)
    (x : E) (v : Fin n → E) :
    slant f a x v = ∫ t : ℝ in 0..1, ∫ u : ℝ in 0..1,
      a (f.comp collapse (u,t,x))
        (fun i => fderiv ℝ (f.comp collapse) (u,t,x) (vt (vt v) i)) := by
  have h := pb_smooth (deck_diff hf) ha
  unfold slant
  rw [K_eval (K_smooth h)]
  simp only [K_eval h,pb_apply]

end Route02.Line
end
end

-- LineNumber
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open Complex
variable {d m p : ℕ}
def Eig (σ : ℂ →ₐ[ℝ] ℂ) (p : ℕ) (a : Alt (HChartSpace d) m) :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin m → HChartSpace d, a (σ z • v) = z^p * a v

lemma turn_minus {p : ℕ} (hp : 0 < p) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^p = -1 := by
  refine ⟨exp (↑(Real.pi / p) * I),norm_exp_ofReal_mul_I _,?_⟩
  rw [← exp_nat_mul,ofReal_div,ofReal_natCast]
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← mul_assoc,mul_div_cancel₀ _ h,exp_pi_mul_I]

lemma turn_split (z u v x y : ℂ) (p : ℕ) (hz : ‖z‖ = 1) (hp : 0 < p)
    (a : z.re*u + z.im*v = z^p * x)
    (b : z.re*v - z.im*u = z^p * y) :
    u - I*v = z^(p-1) * (x - I*y) ∧ u + I*v = z^(p+1) * (x + I*y) := by
  have h : z * star z = 1 := by simp [mul_conj,normSq_eq_norm_sq,hz]
  constructor
  · have ne : z ≠ 0 := fun e => by simp [e] at hz
    apply mul_left_cancel₀ ne
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hp]
    calc
      _ = (z.re + z.im * I) * (u - I*v) := by rw [re_add_im]
      _ = _ := by linear_combination a - I * b - (z.im:ℂ) * v * I_sq
  · have e : star z * (u+I*v) = z^p * (x+I*y) := by
      have hz' : star z = (z.re:ℂ) - z.im * I := by
        apply Complex.ext <;> simp
      rw [hz']
      linear_combination a + I * b - (z.im:ℂ) * v * I_sq
    rw [pow_succ',mul_assoc,← e,← mul_assoc,h,one_mul]

end Route02.Line
end
end

-- LineLinearity
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open Complex
variable {d m p : ℕ} {σ : ℂ →ₐ[ℝ] ℂ}
lemma turn_coords (σ : ℂ →ₐ[ℝ] ℂ) (x : HChartSpace d) (z : ℂ) :
    σ z • x = z.re • x + z.im • σ I • x ∧
    σ z • σ I • x = z.re • σ I • x - z.im • x := by
  have h (r : ℝ) : σ (↑r) = (r:ℂ) := σ.commutes r
  have e : σ z = (z.re:ℂ) + z.im * σ I := by
    have H := congrArg σ (re_add_im z)
    rwa [map_add,map_mul,h,h,eq_comm] at H
  have j : σ I * σ I = -1 := by rw [← map_mul,I_mul_I,map_neg,map_one]
  constructor <;> funext i <;>
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul,e]
  · ring
  · linear_combination (z.im:ℂ) * x i * j

lemma turn_cons (z : ℂ) (x : HChartSpace d) (v : Fin m → HChartSpace d) :
    z • Fin.cons x v = (Fin.cons (z • x) (z • v) : Fin (m+1) → HChartSpace d) := by
  funext i
  cases i using Fin.cases <;> simp

lemma turn_pair {a : Alt (HChartSpace d) (m+1)}
    (h : Eig σ p a) (hp : 0 < p) (x : HChartSpace d) :
    let A := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=HChartSpace d) (F:=ℂ) (n:=m) a
    let y := σ I • x
    Eig σ (p-1) (A x - I • A y) ∧ Eig σ (p+1) (A x + I • A y) := by
  intro A y
  have eq (z : ℂ) (hz : ‖z‖ = 1) (v : Fin m → HChartSpace d) :=
    fun w : HChartSpace d => show A (σ z • w) (σ z • v) = z^p * A w v from by
      have l := h z hz (Fin.cons w v)
      rw [turn_cons] at l
      exact l
  have both (z : ℂ) (hz : ‖z‖ = 1) (v : Fin m → HChartSpace d) :=
    turn_split z (A x (σ z • v)) (A y (σ z • v)) (A x v) (A y v) p hz hp
      (by have w := eq z hz v x
          rw [(turn_coords σ x z).1,map_add,map_smul A,map_smul A] at w
          simpa only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
            Complex.real_smul] using w)
      (by have w := eq z hz v y
          rw [show σ z • y = _ from (turn_coords σ x z).2,map_sub,map_smul A,map_smul A] at w
          simpa only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,
            Complex.real_smul] using w)
  exact ⟨fun z hz v => (both z hz v).1,fun z hz v => (both z hz v).2⟩

end Route02.Line
end
end

-- LineVanish
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open Complex
variable {d m p : ℕ} {σ : ℂ →ₐ[ℝ] ℂ}
theorem eig_zero {a : Alt (HChartSpace d) m} (h : Eig σ p a) (hp : m < p) :
    ∀ v, a v = 0 := by
  induction m generalizing p with
  | zero =>
    obtain ⟨z,hz,he⟩ := turn_minus hp
    intro v
    have hd := h z hz v
    rw [he,Subsingleton.elim (σ z • v) v] at hd
    linear_combination hd / 2
  | succ m ih =>
    intro v
    let A := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=HChartSpace d) (F:=ℂ) (n:=m) a
    let x := v 0
    let w := Fin.tail v
    have H := turn_pair h (by omega) x
    have a₁ : A x w - I * A (σ I • x) w = 0 := ih H.1 (by omega) w
    have a₂ : A x w + I * A (σ I • x) w = 0 := ih H.2 (by omega) w
    have b : A x w = 0 := by linear_combination (a₁ + a₂) / 2
    change a (Fin.cons (v 0) (Fin.tail v)) = 0 at b
    rwa [Fin.cons_self_tail] at b

def starAlg : ℂ →ₐ[ℝ] ℂ :=
  AlgHom.mk (starRingEnd ℂ) (fun r => conj_ofReal _)

def Weight (a b : ℕ) (t : Alt (HChartSpace d) m) :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin m → HChartSpace d, t (z • v) = (z^a * (star z)^b) * t v

theorem weight_zero {a b : ℕ} {t : Alt (HChartSpace d) m} (h : Weight a b t)
    (ht : a + b = m + 2) (he : a = 0 ∨ b = 0) : ∀ v, t v = 0 := by
  rcases he with rfl|rfl
  · apply eig_zero (σ := starAlg) (p := b) _ (by omega)
    intro z hz v
    change t (star z • v) = _
    simpa using h (star z) (by simpa only [norm_star] using hz) v
  · apply eig_zero (σ := AlgHom.id ℝ ℂ) (p := a) _ (by omega)
    intro z hz v
    simpa using h z hz v

end Route02.Line
end
end

-- LineType
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open Complex
variable {d m p : ℕ}
theorem lower_weight {a b : ℕ} (h : 0 < m) (ht : a + b = m + 2) (hne : a ≠ b) :
    ∃ r s : ℕ, r + s = m ∧ r ≠ s ∧
      ∀ {e : ℕ} (t : Alt (HChartSpace e) m), Weight a b t → Weight r s t := by
  by_cases he : a = 0 ∨ b = 0
  · refine ⟨m,0,by omega,by omega,?_⟩
    intro e t hw z hz v
    rw [weight_zero hw ht he,weight_zero hw ht he,mul_zero]
  · refine ⟨a-1,b-1,by omega,by omega,?_⟩
    intro e t hw z hz v
    rw [hw z hz]
    have hu : z * star z = 1 := by simp [mul_conj,normSq_eq_norm_sq,hz]
    have sa : z^a = z^(a-1) * z := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have sb : (star z)^b = (star z)^(b-1) * star z := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
    rw [sa,sb,mul_mul_mul_comm _ z _ (star z),hu,mul_one]

end Route02.Line
end
end

-- LineRotation
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

lemma rotate_pair (t : Alt E (m+2)) (L : ℂ →L[ℝ] E) (v : Fin m → E) (a b z : ℂ)
    (hz : ‖z‖ = 1) :
    t (Fin.cons (L (z*a)) (Fin.cons (L (z*b)) v)) =
    t (Fin.cons (L a) (Fin.cons (L b) v)) := by
  let B (x y : ℂ) := t (Fin.cons (L x) (Fin.cons (L y) v))
  have h₀ (x : ℂ) : B x x = 0 := by
    apply t.map_eq_zero_of_eq (i := 0) (j := Fin.succ (0 : Fin (m+1)))
    · simp
    · simp
  have hxy (x y : ℂ) : B x y = (x.re:ℂ) * B 1 y + (x.im:ℂ) * B I y := by
    let A := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=m+1) t
    change A (L x) (Fin.cons (L y) v) = _
    have hx : x = x.re • (1:ℂ) + x.im • I := by simp [Complex.real_smul]
    conv_lhs => rw [hx,map_add L,map_smul L,map_smul L,map_add A,map_smul A,map_smul A]
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,real_smul]
    rfl
  have hyx (x y : ℂ) : B x y = (y.re:ℂ) * B x 1 + (y.im:ℂ) * B x I := by
    let A := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=m+1) t
    let C := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=m) (A (L x))
    change C (L y) v = _
    have hy : y = y.re • (1:ℂ) + y.im • I := by simp [Complex.real_smul]
    conv_lhs => rw [hy,map_add L,map_smul L,map_smul L,map_add C,map_smul C,map_smul C]
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,real_smul]
    rfl
  have anti : B I 1 + B 1 I = 0 := by
    have h := h₀ (1+I)
    rw [hxy,hyx 1,hyx I,h₀ 1,h₀ I] at h
    simpa [add_comm] using h
  have det (x y : ℂ) : B x y = ((star x * y).im : ℂ) * B 1 I := by
    rw [hxy,hyx 1,hyx I,h₀,h₀,eq_neg_of_add_eq_zero_left anti]
    simp only [star_def,mul_im,conj_re,conj_im,ofReal_add,ofReal_mul,ofReal_neg]
    ring
  change B _ _ = B _ _
  rw [det,det a b,star_mul,mul_assoc,← mul_assoc (star z),show star z * z = 1 from
    by rw [mul_comm]; simp [mul_conj,normSq_eq_norm_sq,hz],one_mul]

end Route02.Line
end
end

-- LineFrame
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}

def V (d : ℕ) : ℂ →L[ℂ] HChartSpace (d+1) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.id ℂ ℂ) (fun _ => 0))

def W (d : ℕ) : HChartSpace d →L[ℂ] HChartSpace (d+1) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun i => ContinuousLinearMap.proj (R:=ℂ) i))

def tail₀ (d : ℕ) : HChartSpace (d+1) →L[ℂ] HChartSpace d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R:=ℂ) i.succ

@[simp] lemma V_zero (x : ℂ) : V d x 0 = x := by simp [V]
@[simp] lemma W_zero (x : HChartSpace d) : W d x 0 = 0 := by simp [W]
@[simp] lemma tail_V (x : ℂ) : tail₀ d (V d x) = 0 := by
  funext i
  simp [tail₀,V]
@[simp] lemma tail_W (x : HChartSpace d) : tail₀ d (W d x) = x := by
  funext i
  simp [tail₀,W]

def frame (j : Fin 2) (x : ℂ) : Vec 1 := fun i => if i = j then 1 else x

lemma frame_ne (j : Fin 2) (x : ℂ) : frame j x ≠ 0 := by
  intro h
  simpa [frame] using congrFun h j

def ratio (j : Fin 2) (y : ℝ × ℝ) := point y.2 y.1 j.rev / point y.2 y.1 j

lemma frame_eq (j : Fin 2) (u t : ℝ) (hj : point t u j ≠ 0) :
    projPt (frame j (ratio j (u,t))) = square t u := by
  rw [← scale_proj (frame_ne _ _) hj, square]
  congr 1
  funext i
  by_cases he : i = j
  · subst i
    simp [frame]
  · have h : i = j.rev := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    simp only [Pi.smul_apply,smul_eq_mul,frame,if_neg he,ratio,mul_div_cancel₀ _ hj]
    rw [h]

lemma ratio_diff (j : Fin 2) (u t : ℝ) (hj : point t u j ≠ 0) :
    DifferentiableAt ℝ (ratio j) (u,t) := by
  have h : Differentiable ℝ (fun y : ℝ × ℝ => point y.2 y.1) :=
    ((point_diff 1).differentiable (by simp)).comp (differentiable_snd.prodMk differentiable_fst)
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (differentiableAt_pi.mp (h (u,t)) j.rev).mul
    ((differentiableAt_pi.mp (h (u,t)) j).inv hj)

end Route02.Line
end
end

-- LineCofactor
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}

lemma rotate_two {a b : ℕ} {A : Alt (HChartSpace (d+1)) (m+2)}
    (h : Weight a b A) (x y : ℂ) (v : Fin m → HChartSpace d) (z : ℂ) (hz : ‖z‖ = 1) :
    A (Fin.cons (V d x) (Fin.cons (V d y) (fun i => W d (z • v i)))) =
      (z^a * (star z)^b) *
        A (Fin.cons (V d x) (Fin.cons (V d y) (fun i => W d (v i)))) := by
  have hr := h z hz (Fin.cons (V d x) (Fin.cons (V d y) (fun i => W d (v i))))
  rw [turn_cons,turn_cons,← map_smul (V d),← map_smul (V d)] at hr
  have e : z • (fun i => W d (v i)) = (fun i => W d (z • v i)) := by
    funext i
    simp
  rw [e] at hr
  rw [← hr]
  exact (rotate_pair A ((V d).restrictScalars ℝ) (fun i => W d (z • v i)) x y z hz).symm

end Route02.Line
end
end

-- LineSetup
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

def segMap : C(HSpace n × HSpace 1,HSpace N) where
  toFun y p := y.1 ((e.symm p.1).1,(e.symm p.2).1) * y.2 ((e.symm p.1).2,(e.symm p.2).2)
  continuous_toFun := by fun_prop

lemma seg_smooth : ContDiff ℝ ∞ (segMap e) := by
  apply contDiff_pi.mpr
  intro i
  simp only [segMap, ContinuousMap.coe_mk]
  fun_prop

def tensorVec (z : Vec n) (w : Vec 1) : Vec N := fun p => z (e.symm p).1 * w (e.symm p).2

lemma seg_formula (z : Vec n) (w : Vec 1) :
    segMap e (projPt z,projPt w) = projPt (tensorVec e z w) := by
  funext i
  obtain ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,rfl⟩ := (e.prodCongr e).surjective i
  simp only [segMap,ContinuousMap.coe_mk,Equiv.prodCongr_apply,Prod.map,e.symm_apply_apply]
  exact (segre_entry e z w i j k l).symm

lemma tensor_ne {z : Vec n} {w : Vec 1} (hz : z ≠ 0) (hw : w ≠ 0) :
    tensorVec e z w ≠ 0 := by
  obtain ⟨i,hi⟩ := coord_ne hz
  obtain ⟨j,hj⟩ := coord_ne hw
  intro h
  have eq := congrFun h (e (i,j))
  simp only [tensorVec,e.symm_apply_apply,Pi.zero_apply] at eq
  exact mul_ne_zero hi hj eq

def pairPlot (g : HChartSpace d → Vec n) (j : Fin 2) (q : HChartSpace (d+1)) :=
  tensorVec e (g (tail₀ d q)) (frame j (q 0))

lemma plot_hol (j : Fin 2) (hg : HolLiftInto X U g)
    (hm : MapsTo (segMap e) (X ×ˢ line 1) Y) :
    HolLiftInto Y (tail₀ d ⁻¹' U) (pairPlot e g j) := by
  refine ⟨hg.1.preimage (tail₀ d).continuous,?_,?_⟩
  · have diff : DifferentiableOn ℂ (g ∘ tail₀ d) (tail₀ d ⁻¹' U) :=
      hg.2.1.comp (tail₀ d).differentiable.differentiableOn (fun _ h => h)
    apply differentiableOn_pi.mpr
    intro i
    apply (differentiableOn_pi.mp diff (e.symm i).1).mul
    by_cases he : (e.symm i).2 = j
    · simp [frame,he,differentiableOn_const]
    · simp only [frame,if_neg he]
      fun_prop
  · intro q hq
    obtain ⟨ne,mem⟩ := hg.2.2 _ hq
    refine ⟨tensor_ne e ne (frame_ne _ _),?_⟩
    unfold pairPlot
    rw [← seg_formula]
    exact hm ⟨mem,_,frame_ne _ _,rfl⟩

end Route02.Line
end
end

-- LineGraph
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

def prep (j : Fin 2) (y : ℝ × ℝ × HChartSpace d) : HChartSpace (d+1) :=
  V d (ratio j (y.1,y.2.1)) + W d y.2.2

def chart (g : HChartSpace d → Vec n) (x : HChartSpace d) := projPt (g x)

def stage (g : HChartSpace d → Vec n) (y : ℝ × ℝ × HChartSpace d) :
    ℝ × ℝ × HSpace n := (y.1,y.2.1,chart g y.2.2)

lemma prep_tail (j : Fin 2) (y : ℝ × ℝ × HChartSpace d) : tail₀ d (prep j y) = y.2.2 := by
  simp [prep]

lemma prep_D (j : Fin 2) (u t : ℝ) (x : HChartSpace d) (hj : point t u j ≠ 0) :
    DifferentiableAt ℝ (prep j) (u,t,x) ∧
    ∀ v, fderiv ℝ (prep j) (u,t,x) v =
      V d (fderiv ℝ (ratio j) (u,t) (v.1,v.2.1)) + W d v.2.2 := by
  let A := ContinuousLinearMap.fst ℝ ℝ (ℝ × HChartSpace d)
  let B := ContinuousLinearMap.snd ℝ ℝ (ℝ × HChartSpace d)
  let P := ContinuousLinearMap.fst ℝ ℝ (HChartSpace d)
  let Q := ContinuousLinearMap.snd ℝ ℝ (HChartSpace d)
  let R := A.prod (P.comp B)
  let S := Q.comp B
  let X := (V d).restrictScalars ℝ
  let Y := (W d).restrictScalars ℝ
  have qr : HasFDerivAt (ratio j) (fderiv ℝ (ratio j) (u,t)) (R (u,t,x)) :=
    (ratio_diff j u t hj).hasFDerivAt
  have qr' := qr.comp (u,t,x) R.hasFDerivAt
  have h : HasFDerivAt (prep j)
      ((X.comp ((fderiv ℝ (ratio j) (u,t)).comp R)) + Y.comp S) (u,t,x) :=
    (X.hasFDerivAt.comp (u,t,x) qr').add
      (Y.comp S).hasFDerivAt
  exact ⟨h.differentiableAt,fun v => by rw [h.fderiv]; rfl⟩

lemma stage_D (u t : ℝ) {x : HChartSpace d} (hg : HolLiftInto X U g) (hx : x ∈ U) :
    DifferentiableAt ℝ (stage g) (u,t,x) ∧
    ∀ v, fderiv ℝ (stage g) (u,t,x) v = (v.1,v.2.1,fderiv ℝ (chart g) x v.2.2) := by
  let A := ContinuousLinearMap.fst ℝ ℝ (ℝ × HChartSpace d)
  let B := ContinuousLinearMap.snd ℝ ℝ (ℝ × HChartSpace d)
  let P := ContinuousLinearMap.fst ℝ ℝ (HChartSpace d)
  let Q := ContinuousLinearMap.snd ℝ ℝ (HChartSpace d)
  have d₁ : DifferentiableAt ℝ (chart g) x := lift_differentiable hg hx
  have qr : HasFDerivAt (chart g) (fderiv ℝ (chart g) x) ((Q.comp B) (u,t,x)) :=
    d₁.hasFDerivAt
  have qr' := qr.comp (u,t,x) (Q.comp B).hasFDerivAt
  have h : HasFDerivAt (stage g)
      (A.prod ((P.comp B).prod ((fderiv ℝ (chart g) x).comp (Q.comp B)))) (u,t,x) :=
    A.hasFDerivAt.prodMk ((P.comp B).hasFDerivAt.prodMk
      qr')
  exact ⟨h.differentiableAt,fun v => by rw [h.fderiv]; rfl⟩

end Route02.Line
end
end

-- LineField
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

lemma seg_event (j : Fin 2) (g : HChartSpace d → Vec n)
    (u t : ℝ) (x : HChartSpace d) (hj : point t u j ≠ 0) :
    ((segMap e).comp collapse) ∘ stage g =ᶠ[𝓝 (u,t,x)]
      (chart (pairPlot e g j)) ∘ prep j := by
  have h : Continuous (fun y : ℝ × ℝ × HChartSpace d => point y.2.1 y.1 j) :=
    (continuous_pi_iff.mp (point_diff 1).continuous j).comp
      (continuous_snd.fst.prodMk continuous_fst)
  filter_upwards [h.continuousAt.eventually_ne hj] with y hy
  change segMap e (projPt (g y.2.2),square y.2.1 y.1) =
    projPt (tensorVec e (g (tail₀ d (prep j y))) (frame j (prep j y 0)))
  rw [← seg_formula,prep_tail]
  simp only [prep,Pi.add_apply,V_zero,W_zero,add_zero,frame_eq _ _ _ hy]

lemma seg_diff (j : Fin 2) (u t : ℝ) {x : HChartSpace d} (hj : point t u j ≠ 0)
    (hg : HolLiftInto X U g) (hx : x ∈ U) (hm : MapsTo (segMap e) (X ×ˢ line 1) Y) :
    let D := fderiv ℝ ((segMap e).comp collapse) (u,t,chart g x)
    let E := fderiv ℝ (chart (pairPlot e g j)) (prep j (u,t,x))
    let P := fderiv ℝ (ratio j) (u,t)
    ∀ (a b : ℝ) (v : HChartSpace d),
      D (a,b,fderiv ℝ (chart g) x v) = E (V d (P (a,b)) + W d v) := by
  intro D E P a b v
  have diff : DifferentiableAt ℝ (chart (pairPlot e g j)) (prep j (u,t,x)) :=
    lift_differentiable (plot_hol e j hg hm) (by simpa [mem_preimage,prep_tail] using hx)
  obtain ⟨da,ha⟩ := stage_D u t hg hx
  obtain ⟨db,hb⟩ := prep_D j u t x hj
  have eq := (seg_event e j g u t x hj).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((deck_diff (seg_smooth e)).differentiable (by simp) _) da,
    fderiv_comp _ diff db] at eq
  have eq' := DFunLike.congr_fun eq (a,b,v)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ha,hb] at eq'
  exact eq'

end Route02.Line
end
end

-- LineExtend
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

def arrange (P : ℝ × ℝ →L[ℝ] ℂ) (v : Fin m → HChartSpace d) :=
  (Fin.cons (V d (P (1,0))) (Fin.cons (V d (P (0,1)))
    (fun i => W d (v i))) : Fin (m+2) → HChartSpace (d+1))

lemma seg_rows (j : Fin 2) (u t : ℝ) {x : HChartSpace d} (hj : point t u j ≠ 0)
    (hg : HolLiftInto X U g) (hx : x ∈ U) (hm : MapsTo (segMap e) (X ×ˢ line 1) Y)
    (v : Fin m → HChartSpace d) :
    let D := fderiv ℝ ((segMap e).comp collapse) (u,t,chart g x)
    let E := fderiv ℝ (chart (pairPlot e g j)) (prep j (u,t,x))
    let P := fderiv ℝ (ratio j) (u,t)
    (fun i => D (vt (vt (fun l => fderiv ℝ (chart g) x (v l))) i)) =
      fun i => E (arrange P v i) := by
  intro D E P
  have h := seg_diff e j u t hj hg hx hm
  funext i
  cases i using Fin.cases with
  | zero =>
    simpa [vt,arrange,D,E,P] using! h 1 0 0
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa [vt,arrange,D,E,P] using h 0 1 0
    | succ i =>
      have eq : (0,0) = (0 : ℝ × ℝ) := rfl
      simpa [vt,arrange,D,E,P,eq] using h 0 0 (v i)

def along (g : HChartSpace d → Vec n) (x : HChartSpace d) (a : AmbientForm (HSpace n) m) :
    Alt (HChartSpace d) m :=
  (a (chart g x)).compContinuousLinearMap (fderiv ℝ (chart g) x)

def pivot (u t : ℝ) : Fin 2 := Classical.choose (coord_ne (point_ne t u))

lemma pivot_ne (u t : ℝ) : point t u (pivot u t) ≠ 0 := Classical.choose_spec (coord_ne (point_ne t u))

lemma along_slant {x : HChartSpace d} (hg : HolLiftInto X U g) (hx : x ∈ U)
    (hm : MapsTo (segMap e) (X ×ˢ line 1) Y)
    {a : AmbientForm (HSpace N) (m+2)} (ha : ContDiff ℝ ∞ a)
    (v : Fin m → HChartSpace d) :
    along g x (slant (segMap e) a) v =
      ∫ t : ℝ in 0..1, ∫ u : ℝ in 0..1,
        along (pairPlot e g (pivot u t)) (prep (pivot u t) (u,t,x)) a
          (arrange (fderiv ℝ (ratio (pivot u t)) (u,t)) v) := by
  change slant (segMap e) a (chart g x) (fun i => fderiv ℝ (chart g) x (v i)) = _
  rw [slant_eval (seg_smooth e) ha]
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  have eq := (seg_event e (pivot u t) g u t x (pivot_ne u t)).eq_of_nhds
  change (segMap e).comp collapse (u,t,chart g x) =
    chart (pairPlot e g (pivot u t)) (prep (pivot u t) (u,t,x)) at eq
  rw [seg_rows e _ u t (pivot_ne u t) hg hx hm,eq]
  rfl

end Route02.Line
end
end

-- LineProject
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

def Tested (X : Set (HSpace n)) (d a b : ℕ) (α : AmbientForm (HSpace n) m) :=
  ∀ {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n},
    HolLiftInto X U g → ∀ {x}, x ∈ U →
      (∀ v, along g x (extDeriv α) v = 0) ∧ Weight a b (along g x α)

lemma off_eq {k : ℕ} {α : AmbientForm (HSpace n) (2*k)} :
    OffDiagonalTest X d k α ↔
    ContDiff ℝ ∞ α ∧ ∃ a b, a+b = 2*k ∧ a ≠ b ∧ Tested X d a b α := by
  constructor
  · rintro ⟨h,a,b,e₁,e₂,hα⟩
    exact ⟨contDiff_infty.mpr h,a,b,e₁,e₂,fun {U} {g} hg {x} hx => hα U g hg x hx⟩
  · rintro ⟨h,a,b,e₁,e₂,hα⟩
    exact ⟨contDiff_infty.mp h,a,b,e₁,e₂,fun _ _ hg _ hx => hα hg hx⟩

theorem slant_tested (hm : MapsTo (segMap e) (X ×ˢ line 1) Y)
    {a b : ℕ} {α : AmbientForm (HSpace N) (m+2)}
    (ha : ContDiff ℝ ∞ α) (ht : Tested Y (d+1) a b α) :
    Tested X d a b (slant (segMap e) α) := by
  intro U g hg x hx
  have good (t u : ℝ) := ht (plot_hol e (pivot u t) hg hm)
    (x := prep (pivot u t) (u,t,x)) (by simpa [mem_preimage,prep_tail] using hx)
  constructor
  · intro v
    have hd : ContDiff ℝ ∞ (extDeriv α) := smooth_d ha
    rw [slant_d (seg_smooth e) ha,along_slant e hg hx hm hd]
    have h (t u : ℝ) := (good t u).1 (arrange (fderiv ℝ (ratio (pivot u t)) (u,t)) v)
    simp only [h,intervalIntegral.integral_zero]
  · intro z hz v
    rw [along_slant e hg hx hm ha,along_slant e hg hx hm ha,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    exact rotate_two (good t u).2 _ _ v z hz

end Route02.Line
end
end

-- LineProjectA
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

open Route02.VerifiedStokes.SimplexStokes

variable {k : ℕ}

theorem slant_off (hm : MapsTo (segMap e) (X ×ˢ line 1) Y)
    (hk : 0 < k) {α : AmbientForm (HSpace N) (2*(k+1))}
    (h : OffDiagonalTest Y (d+1) (k+1) α) :
    OffDiagonalTest X d k (slant (segMap e) (n:=2*k) α) := by
  obtain ⟨ha,a,b,ht,hn,hw⟩ := off_eq.mp h
  obtain ⟨r,s,hs,hr,H⟩ := lower_weight (m:=2*k) (by omega) ht hn
  refine off_eq.mpr ⟨slant_smooth (seg_smooth e) ha,r,s,hs,hr,?_⟩
  intro U g hg x hx
  obtain ⟨closed,rot⟩ := slant_tested (m:=2*k) e hm ha hw hg hx
  exact ⟨closed,H _ rot⟩

lemma seg_period (hp : 0 < m) {c : Chain m (HSpace n)} (hc : IsSmoothChain c)
    {α : AmbientForm (HSpace N) (m+2)} (ha : ContDiff ℝ ∞ α) :
    period α (spread (segMap e) m c) = -period (slant (segMap e) α) c := by
  cases m with
  | zero => omega
  | succ l =>
    have h := spread_period (seg_smooth e) hc ha
    rw [periods_eq,periods_eq] at h
    exact h

lemma cross_pos (hp : 0 < m) {c : Chain m (HSpace n)} (hz : IsCycle c) :
    IsCycle (cross _ c) := by
  cases m with
  | zero => omega
  | succ l => exact cross_cycle hz

theorem spread_hodge (hm : MapsTo (segMap e) (X ×ˢ line 1) Y)
    (hk : 0 < k) {c : Chain (2*k) (HSpace n)} (hc : ChainIn X c)
    (hs : IsSmoothChain c) (hz : IsCycle c)
    (h : ∀ β, OffDiagonalTest X d k β → period β c = 0) :
    let w := spread (segMap e) (2*k) c
    ChainIn Y w ∧ IsSmoothChain w ∧ IsCycle w ∧
      ∀ β, OffDiagonalTest Y (d+1) (k+1) β → period β w = 0 := by
  intro w
  refine ⟨Route02.Line.push_in _ hm (cross_in hc),spread_smooth (seg_smooth e) hs,?_,?_⟩
  · have hy := cross_pos (m:=2*k) (by omega) hz
    change boundary (2*k+1) (cross _ c) = 0 at hy
    change boundary (2*k+1) (push (segMap e) _ (cross _ c)) = 0
    rw [Route02.Line.push_boundary,hy,map_zero]
  · intro α hα
    change period α (spread (segMap e) (2*k) c) = 0
    rw [seg_period e (by omega) hs (contDiff_infty.mpr hα.1),h _ (slant_off e hm hk hα),neg_zero]

end Route02.Line
end
end

-- LineProjectB
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
open scoped ContDiff
variable {n N d m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

def sourceProj : C(HSpace N,HSpace n) where
  toFun y p := ∑ i, y (e (p.1,i), e (p.2,i))
  continuous_toFun := by fun_prop

def lineProj : C(HSpace N,HSpace 1) where
  toFun y p := ∑ i, y (e (i,p.1), e (i,p.2))
  continuous_toFun := by fun_prop

def pairProj : C(HSpace N,HSpace n × HSpace 1) :=
  (sourceProj e).prodMk (lineProj e)

lemma seg_coord (x : HSpace n) (v : HSpace 1) (i j k l) :
    segMap e (x,v) (e (i,j),e (k,l)) = x (i,k) * v (j,l) := by
  simp [segMap]

lemma source_left (x : HSpace n) {v : HSpace 1} (h : v ∈ line 1) :
    sourceProj e (segMap e (x,v)) = x := by
  obtain ⟨v,hv,rfl⟩ := h
  funext p
  change ∑ i, segMap e _ (e (p.1,i),e (p.2,i)) = _
  simp only [seg_coord,← Finset.mul_sum,proj_tr hv,mul_one]

lemma line_left {x : HSpace n} (h : x ∈ line n) (v : HSpace 1) :
    lineProj e (segMap e (x,v)) = v := by
  obtain ⟨u,hu,rfl⟩ := h
  funext p
  change ∑ i, segMap e _ (e (i,p.1),e (i,p.2)) = _
  simp only [seg_coord,← Finset.sum_mul,proj_tr hu,one_mul]

def readLine (m : ℕ) : Chain (m+2) (HSpace N) →ₗ[ℚ] Chain m (HSpace n) :=
  (recover m).comp (push (pairProj e) _)

lemma push_fix {E : Type} [TopologicalSpace E] {f : C(E,E)} {A : Set E}
    (h : ∀ y ∈ A, f y = y) {c : Chain m E} (hc : ChainIn A c) :
    push f _ c = c := by
  classical
  have eq : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [eq,map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have q : f.comp s = s := ContinuousMap.ext fun x => h _ (hc _ (Finsupp.mem_support_iff.mp hs) x)
  rw [push_single,q]

theorem read_spread {c : Chain m (HSpace n)} (hc : ChainIn (line n) c) :
    readLine e m (spread (segMap e) m c) = c := by
  have h (p) (hp : p ∈ (line n ×ˢ line 1)) : (pairProj e).comp (segMap e) p = p :=
    Prod.ext (source_left e _ hp.2) (line_left e hp.1 _)
  unfold readLine spread
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_comp,push_fix h (cross_in hc),recover_cross]

end Route02.Line
end
end

-- LineProjectC
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {E : Type} [TopologicalSpace E] {n N j : ℕ}

lemma cyl_endpoints {c : Chain j E} (hc : IsCycle c) :
    boundary j (cyl j c) = push (level 1) _ c - push (level 0) _ c := by
  cases j with
  | succ k =>
    change boundary k c = 0 at hc
    have h := cyl_boundary c
    rwa [hc,map_zero,add_zero] at h
  | zero =>
    clear hc
    refine Finsupp.induction_linear c (by simp) (fun a b h k => ?_) ?_
    · rw [map_add,map_add,h,k,map_add,map_add]
      abel
    intro s q
    have h := prismNat_boundary_zero total s ((level 0).comp s) ((level 1).comp s)
      (fun _ => rfl) (fun _ => rfl)
    change boundary _ (cyl _ _) = _ at h
    rw [push_single,push_single]
    have e : Finsupp.single s q = q • Finsupp.single s (1:ℚ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,h,smul_sub,Finsupp.smul_single,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem cross_all {c : Chain j E} (hc : IsCycle c) : IsCycle (cross j c) := by
  have h₁ : (collapse (E := E)).comp (level 1) = collapse.comp (level 0) := by
    apply ContinuousMap.ext
    intro p
    change (p.2,square p.1 1) = (p.2,square p.1 0)
    rw [border p.1 1 (by simp),border p.1 0 (by simp)]
  have h₂ : (collapse (E := E)).comp (raised (level 1)) =
      collapse.comp (raised (level 0)) := by
    apply ContinuousMap.ext
    intro p
    change (p.2,square 1 p.1) = (p.2,square 0 p.1)
    rw [border 1 p.1 (by simp),border 0 p.1 (by simp)]
  have h := cyl_endpoints hc
  change boundary (j+1) (cross _ c) = 0
  rw [cross_eq,map_neg,push_boundary,eq_sub_of_add_eq (cyl_boundary (cyl _ c)),h]
  simp only [map_sub,cyl_push,push_comp,h₁,h₂,sub_self,neg_zero]



theorem spread_all (f : C(HSpace n × HSpace 1,HSpace N)) {c : Chain j (HSpace n)} (hc : IsCycle c) :
    IsCycle (spread f j c) := by
  have h := cross_all hc
  change boundary (j+1) (cross j c) = 0 at h
  change boundary (j+1) (push f _ (cross j c)) = 0
  rw [push_boundary,h,map_zero]

end Route02.Line
end
end

-- LineProjectD
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N j : ℕ}
variable (e : Fin (n+1) × Fin (1+1) ≃ Fin (N+1))

lemma read_single (s : Simplex (j+2) (HSpace N)) (q : ℚ) :
    readLine e j (Finsupp.single s q) =
      q • alpha (Finsupp.single (headS ((pairProj e).comp s)) 1) •
        Finsupp.single (tailS ((pairProj e).comp s)) 1 := by
  rw [readLine,LinearMap.comp_apply,push_single,recover_single]

lemma read_in {A : Set (HSpace n)} {c : Chain (j+2) (HSpace N)}
    (h : ChainIn (sourceProj e ⁻¹' A) c) : ChainIn A (readLine e j c) := by
  classical
  refine carry (readLine e j) c (fun s : Simplex j (HSpace n) => ∀ t, s t ∈ A) ?_
  intro s hs v hv
  rw [read_single,Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_apply] at hv
  split_ifs at hv with eq
  · subst v
    intro t
    exact h _ hs (_root_.stdSimplex.map (rear j) t)
  · simp at hv

lemma read_fixed {c : Chain (j+2) (HSpace N)}
    (h : ChainIn (lineProj e ⁻¹' {base}) c) : readLine e j c = 0 := by
  classical
  have eq : c = ∑ s ∈ c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hh : headS ((pairProj e).comp s) = ContinuousMap.const _ base :=
    ContinuousMap.ext fun t => h _ (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.map (front j) t)
  rw [read_single,hh,alpha_const,zero_smul,smul_zero]

end Route02.Line
end
end

-- GeomSeg
section
-- Adapted from @drdedge, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee8873138d3129fdfacd600c20a84fe8de539ba0/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R3.H2.lean

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8c4dff906ceb70100c85f4515864b419ceca88/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/68116499be04dd5569910ca5bdd781d0716784a8/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean
-- Credit: @William7743 for the parent, projective product, dimension and trace arguments.
/-!
# Taking a product with the projective line
Use the line as the first factor so the support estimate applies to
the second projection. Interchange the index factors in the conclusion.
The library below specializes the Segre argument from #400606.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/reductions/wp-hodge-conjecture.R2.lean
-- Credit: @matthewalbert-tech. Only the chain, projective and dimension lemmas are used.
-- Credit: the k = d lemmas (patch_domain_null, patch_image_null, row_in_patch, smoothProj_smallSupport)
-- are a port of @Baseball6438's lefttosolve desk notes 458328-458391, auxiliary defs inlined.
namespace SegreTools.Projective

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators

theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono' {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

end Projective
end SegreTools.Projective

noncomputable section
-- AdaptedCoordinates
namespace SupportDimension
open Module LinearMap
variable {𝕜 E F W : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

def splitProjection (V : Submodule 𝕜 E) : E →L[𝕜] V :=
  V.subtype.leftInverse.toContinuousLinearMap

theorem splitProjection_fix (V : Submodule 𝕜 E) (x : V) : splitProjection V x.val = x :=
  LinearMap.leftInverse_apply_of_inj V.ker_subtype x

theorem splitProjection_zero (V : Submodule 𝕜 E) (x : E) (hx : x ∈ V)
    (hz : splitProjection V x = 0) : x = 0 := by
  let y : V := ⟨x,hx⟩
  have h : y = 0 := (splitProjection_fix V y).symm.trans hz
  exact congrArg Subtype.val h

theorem adapted_equiv (A : E →L[𝕜] F) :
    ∃ e : E ≃L[𝕜] (ker A.toLinearMap × LinearMap.range A.toLinearMap),
      (e : E →L[𝕜] _) = (splitProjection (ker A.toLinearMap)).prod
        ((splitProjection (LinearMap.range A.toLinearMap)).comp A) := by
  let K := ker A.toLinearMap
  let R := LinearMap.range A.toLinearMap
  let T := (splitProjection K).prod ((splitProjection R).comp A)
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (splitProjection K x,splitProjection R (A x)) = (0,0) at hx
    apply splitProjection_zero K x _ (congrArg Prod.fst hx)
    exact splitProjection_zero R (A x) ⟨x,rfl⟩ (congrArg Prod.snd hx)
  have eq : finrank 𝕜 E = finrank 𝕜 (K × R) := by
    rw [finrank_prod,add_comm]
    exact A.toLinearMap.finrank_range_add_finrank_ker.symm
  exact ⟨(LinearMap.linearEquivOfInjective T.toLinearMap inj eq).toContinuousLinearEquiv,rfl⟩
omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem kernel_of_maximal_rank (A : E →L[𝕜] F) (Q : F →L[𝕜] W)
    (rank : finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ finrank 𝕜 W)
    (onto : ∀ w : W, ∃ v, Q (A v) = w) (v : E) (hv : Q (A v) = 0) : A v = 0 := by
  let R := LinearMap.range A.toLinearMap
  let T := Q.toLinearMap.comp R.subtype
  have sur : Function.Surjective T := by
    intro w
    obtain ⟨x,hx⟩ := onto w
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  have eq : finrank 𝕜 R = finrank 𝕜 W :=
    le_antisymm rank (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur
  have hz : (⟨A v,v,rfl⟩ : R) = 0 := inj (hv.trans (map_zero T).symm)
  exact congrArg Subtype.val hz
end SupportDimension

-- InversePatch
namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

-- ImmersionInverse
namespace SupportDimension
open Set Filter
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem immersion_inverse {f : E → F} {u : E} (smooth : ContDiffAt ℂ 1 f u)
    (inj : Function.Injective (fderiv ℂ f u)) :
    ∃ g : F → E, DifferentiableAt ℂ g (f u) ∧ (∀ᶠ v in 𝓝 u, g (f v) = v) := by
  let A := fderiv ℂ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℂ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,_,reg,_,ret⟩ := inverse_patch (P.contDiff.contDiffAt.comp u smooth) der
  exact ⟨g ∘ P,(reg.differentiableAt one_ne_zero).comp (f u) P.differentiableAt,ret⟩
end SupportDimension

-- SmoothInverse
namespace SupportDimension
open Set Filter
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem smooth_local_inverse {f : E → E} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (der : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u) :
    ∃ g : E → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have atU := smooth.self_of_nhds
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have st := atU.hasStrictFDerivAt' der nz
  let h := st.toOpenPartialHomeomorph f
  have hit : f u ∈ h.target := st.image_mem_toOpenPartialHomeomorph_target
  have pt : h.symm (f u) = u := st.localInverse_apply_image
  have lim : Tendsto h.symm (𝓝 (f u)) (𝓝 u) := by
    simpa only [ContinuousAt,pt] using h.continuousAt_symm hit
  let G := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have op : IsOpen G := ContinuousLinearEquiv.isOpen
  have inv : ∀ᶠ x in 𝓝 u, fderiv ℝ f x ∈ G :=
    (atU.continuousAt_fderiv nz).eventually (op.eventually_mem
      (show fderiv ℝ f u ∈ G from ⟨_,der.fderiv.symm⟩))
  refine ⟨h.symm,?_,st.eventually_left_inverse⟩
  filter_upwards [h.open_target.mem_nhds hit,lim.eventually smooth,lim.eventually inv]
    with y hy reg equiv
  obtain ⟨e,he⟩ := equiv
  apply h.contDiffAt_symm (f₀' := e) hy _ reg
  change HasFDerivAt f (e : E →L[ℝ] E) _
  rw [he]
  exact (reg.differentiableAt nz).hasFDerivAt

theorem smooth_left_inverse {f : E → F} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ g : F → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let A := fderiv ℝ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,reg,ret⟩ := smooth_local_inverse
    (smooth.mono (fun x hx => P.contDiff.contDiffAt.comp x hx)) der
  refine ⟨g ∘ P,?_,ret⟩
  exact (P.continuous.continuousAt.eventually reg).mono
    (fun y hy => hy.comp y P.contDiff.contDiffAt)
end SupportDimension

-- HolomorphicC1
namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

-- MaximumSlice
namespace SupportDimension
open Set Filter Module Metric
open scoped Topology
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def derivativeRank (f : E → F) (x : E) : ℕ :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)

theorem maximum_rank {U : Set E} (ne : U.Nonempty) (f : E → F) :
    ∃ x ∈ U, ∀ y ∈ U, derivativeRank f y ≤ derivativeRank f x := by
  have fin : (derivativeRank f '' U).Finite := by
    apply (finite_le_nat (finrank ℝ E)).subset
    rintro _ ⟨x,_,rfl⟩
    exact (fderiv ℝ f x).toLinearMap.finrank_range_le
  obtain ⟨_,⟨x,hx,rfl⟩,max⟩ := Set.exists_max_image _ id fin (ne.image _)
  exact ⟨x,hx,fun y hy => max _ (mem_image_of_mem _ hy)⟩

theorem derivative_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (df : DifferentiableAt ℝ f (g z)) (dg : DifferentiableAt ℝ g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (rank : derivativeRank f (g z) ≤ finrank ℝ W) :
    HasFDerivAt (fun u => f (g (u,z.2))) (0 : K →L[ℝ] F) z.1 := by
  let A := fderiv ℝ f (g z)
  let B := fderiv ℝ g z
  have chain : HasFDerivAt (fun v => f (g v)) (A.comp B) z :=
    df.hasFDerivAt.comp z dg.hasFDerivAt
  have snd : HasFDerivAt (fun t => Q (f (g t))) (ContinuousLinearMap.snd ℝ K W) z :=
    hasFDerivAt_snd.congr_of_eventuallyEq proj
  have eq := (Q.hasFDerivAt.comp z chain).unique snd
  have eval (v : K × W) : Q (A (B v)) = v.2 := DFunLike.congr_fun eq v
  have onto (w : W) : ∃ x, Q (A x) = w := ⟨B (0,w),eval (0,w)⟩
  have zero : (A.comp B).comp (ContinuousLinearMap.inl ℝ K W) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact kernel_of_maximal_rank A Q rank onto (B (v,0)) (eval (v,0))
  rw [← zero]
  exact chain.comp (f := fun u : K => (u,z.2)) z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)

theorem maximum_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (good : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    ∀ᶠ u in 𝓝 z.1, f (g (u,z.2)) = f (g z) := by
  let G (u : K) := f (g (u,z.2))
  have tend : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuousAt_id.prodMk_nhds continuousAt_const)
  have zero : ∀ᶠ u in 𝓝 z.1, HasFDerivAt G (0 : K →L[ℝ] F) u := by
    filter_upwards [tend.eventually (dg.eventually (by simp)),tend.eventually good,
      tend.eventually proj.eventually_nhds] with u d h p
    exact derivative_slice Q h.1 (d.differentiableAt one_ne_zero) p h.2
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp zero
  filter_upwards [ball_mem_nhds z.1 hr] with u hu
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z.1 r).isPreconnected
    (show DifferentiableOn ℝ G (ball z.1 r) from fun x hx =>
      (b hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (b hx).fderiv) hu (mem_ball_self hr)
end SupportDimension

-- SlicingDimension
namespace SupportDimension
open Set Filter Module
open scoped Topology ENNReal
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma dim_projection_lower {S : Set E} {x : K} (p : E →L[ℝ] K)
    (near : ∀ᶠ y in 𝓝 x, y ∈ p '' S) :
    (finrank ℝ K : ℝ≥0∞) ≤ dimH S := by
  have eq := Real.dimH_of_mem_nhds (show p '' S ∈ 𝓝 x from near)
  exact eq.symm.le.trans (p.lipschitz.dimH_image_le S)

theorem local_slicing {U : Set E} {f : E → F} {g : K × W → E} {z : K × W}
    (P : E →L[ℝ] K) (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (ret : ∀ᶠ t in 𝓝 z, (P (g t),Q (f (g t))) = t)
    (good : ∀ᶠ t in 𝓝 z, g t ∈ U ∧ DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    (finrank ℝ W : ℝ≥0∞) ≤ dimH (f '' U) ∧
    (finrank ℝ K : ℝ≥0∞) ≤ dimH {x ∈ U | f x = f (g z)} := by
  have h₂ : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2 :=
    ret.mono (fun _ ht => congrArg Prod.snd ht)
  have slice := maximum_slice Q dg h₂ (good.mono (fun _ ht => ht.2))
  have left : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have right : Tendsto (fun w => (z.1,w)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  constructor
  · apply dim_projection_lower (x := z.2) Q
    filter_upwards [right.eventually good,right.eventually h₂] with w hw eq
    exact ⟨f (g (z.1,w)),⟨g (z.1,w),hw.1,rfl⟩,eq⟩
  · apply dim_projection_lower (x := z.1) P
    filter_upwards [left.eventually good,left.eventually ret,slice] with u hu eq same
    exact ⟨g (u,z.2),⟨hu.1,same⟩,congrArg Prod.fst eq⟩

theorem slicing_dimension {U : Set E} {f : E → F} (op : IsOpen U) (ne : U.Nonempty)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ x ∈ U, (finrank ℝ E : ℝ≥0∞) ≤ dimH (f '' U) + dimH {u ∈ U | f u = f x} := by
  obtain ⟨x,hx,max⟩ := maximum_rank ne f
  let A := fderiv ℝ f x
  let K := LinearMap.ker A.toLinearMap
  let W := LinearMap.range A.toLinearMap
  let P := splitProjection K
  let Q := splitProjection W
  let T (u : E) := (P u,Q (f u))
  have sm := smooth x hx
  have st : ContDiffAt ℝ 1 T x :=
    P.contDiff.contDiffAt.prodMk (Q.contDiff.contDiffAt.comp x sm)
  obtain ⟨e,eq⟩ := adapted_equiv A
  have der : HasFDerivAt T (e : E →L[ℝ] _) x := by
    rw [eq]
    exact P.hasFDerivAt.prodMk (Q.hasFDerivAt.comp x
      (sm.differentiableAt one_ne_zero).hasFDerivAt)
  obtain ⟨g,pt,dg,ret,_⟩ := inverse_patch st der
  have near : ∀ᶠ t in 𝓝 (T x), g t ∈ U :=
    dg.continuousAt.preimage_mem_nhds (op.mem_nhds (by rw [pt]; exact hx))
  have bounds := local_slicing (f := f) (U := U) P Q dg ret
    (near.mono fun _ hu => ⟨hu,(smooth _ hu).differentiableAt one_ne_zero,max _ hu⟩)
  rw [pt] at bounds
  refine ⟨x,hx,?_⟩
  have rank : finrank ℝ W + finrank ℝ K = finrank ℝ E :=
    A.toLinearMap.finrank_range_add_finrank_ker
  rw [← rank,Nat.cast_add]
  exact add_le_add bounds.1 bounds.2

theorem fibre_bound {U : Set E} {S : Set F} {f : E → F} (op : IsOpen U)
    (ne : U.Nonempty) (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (into : MapsTo f U S) {b : ℝ≥0∞}
    (fibres : ∀ y ∈ S, dimH {x ∈ U | f x = y} ≤ b) :
    (finrank ℝ E : ℝ≥0∞) ≤ dimH S + b := by
  obtain ⟨x,hx,le⟩ := slicing_dimension op ne smooth
  exact le.trans (add_le_add (dimH_mono into.image_subset) (fibres _ (into hx)))
end SupportDimension

-- MetricLower
namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension

-- NoAlgInputs
namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

-- RowCertificate
namespace SupportDimension
open OMA.S_wp_hodge_conjecture SegreTools.Projective
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

-- ColumnCertificate
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

-- ProjectiveCoordinates
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

-- PolynomialDerivative
namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

-- ReplaceDerivative
namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

-- RegularRelation
section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

-- LocalChart
section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

-- AffineEstimate
section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

-- ProjectiveEstimate
section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture SegreTools.Projective

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

-- AnalyticPatch
namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma line_identity {U : Set E} {f : E → ℂ} {x : E}
    (op : IsOpen U) (cv : Convex ℝ U) (hd : DifferentiableOn ℂ f U)
    (hx : x ∈ U) (hz : f =ᶠ[𝓝 x] 0) :
    EqOn f 0 U := by
  intro y hy
  let path (t : ℂ) := (1-t) • x + t • y
  have der : Differentiable ℂ path :=
    ((differentiable_const _).sub differentiable_id).smul_const x |>.add
      (differentiable_id.smul_const y)
  have op' : IsOpen (path ⁻¹' U) := op.preimage der.continuous
  have ds : DifferentiableOn ℂ (f ∘ path) (path ⁻¹' U) :=
    hd.comp der.differentiableOn (fun _ h => h)
  have sub : segment ℝ (0 : ℂ) 1 ⊆ path ⁻¹' U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have e : (1 : ℂ) - b • (1 : ℂ) = a • (1 : ℂ) := by
      rw [sub_eq_iff_eq_add,← add_smul,hab,one_smul]
    simp only [Set.mem_preimage,path,smul_zero,zero_add,e,smul_assoc,one_smul]
    exact cv hx hy ha hb hab
  have ha := (ds.analyticOnNhd op').mono sub
  have start : Tendsto path (𝓝 0) (𝓝 x) := by
    simpa [path] using (der.continuous.tendsto (0 : ℂ))
  have hz' : (f ∘ path) =ᶠ[𝓝 (0 : ℂ)] 0 := hz.comp_tendsto start
  have eq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hz'
  simpa [path] using eq (right_mem_segment ℝ (0 : ℂ) 1)

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

-- LocalPropagation
namespace SupportDimension
open Set
variable {E : Type} [TopologicalSpace E]

theorem propagate (S : Set E) (conn : IsPreconnected S) (P : E → Prop)
    (seed : ∃ U, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∀ x ∈ S ∩ U, P x)
    (step : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ U, IsOpen U → (S ∩ (V ∩ U)).Nonempty →
        (∀ z ∈ S ∩ U, P z) → ∀ z ∈ S ∩ V, P z) :
    ∀ x ∈ S, P x := by
  let A := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, P z}
  let B := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, z ∉ A}
  have oa : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have ob : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have cover : S ⊆ A ∪ B := by
    intro x hx
    by_cases a : x ∈ A
    · exact .inl a
    obtain ⟨V,ov,vx,reach⟩ := step x hx
    refine .inr ⟨V,ov,vx,?_⟩
    rintro z ⟨sz,vz⟩ ⟨U,ou,uz,p⟩
    exact a ⟨V,ov,vx,reach U ou ⟨z,sz,vz,uz⟩ p⟩
  obtain ⟨U,ou,⟨y,sy,uy⟩,hy⟩ := seed
  have sa : (S ∩ A).Nonempty := ⟨y,sy,U,ou,uy,hy⟩
  intro x hx
  rcases cover hx with ⟨V,_,vx,p⟩|b
  · exact p x ⟨hx,vx⟩
  obtain ⟨z,sz,az,V,_,vz,p⟩ := conn A B oa ob cover sa ⟨x,hx,b⟩
  exact (p z ⟨sz,vz⟩ az).elim
end SupportDimension

-- RelativeImage
namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

-- ReciprocalColumn
namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

-- RegularFunctional
namespace SupportDimension
variable {R K U : Type} [CommRing R] [CommRing K]

def RegularOn (e : U → R →+* K) (A : Set U) (p : R) : Prop :=
  ∀ q, (∀ z ∈ A, e z p ≠ 0 → e z q = 0) → ∀ z ∈ A, e z q = 0
end SupportDimension

-- EliminateDivisor
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

lemma eval_row_poly (g : J → MvPolynomial I K) (x : I → K)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) :
    eval x (Polynomial.eval₂ (bind₁ g).toRingHom p q) =
      Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q := by
  rw [Polynomial.hom_eval₂]
  have eq : (eval x).comp (bind₁ g).toRingHom = eval (rowValues g x) := by
    apply RingHom.ext
    intro u
    exact eval₂Hom_bind₁ (RingHom.id K) x g u
  rw [eq]

theorem eliminate_divisor (S : Set (I → K)) (g : J → MvPolynomial I K)
    (p : MvPolynomial I K) (reg : RegularOn eval S p)
    (q : Polynomial (MvPolynomial J K)) (hq : q ≠ 0)
    (ann : ∀ x ∈ S, Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q = 0) :
    ∃ b : MvPolynomial J K, b ≠ 0 ∧ ∀ x ∈ S, eval x p = 0 → eval (rowValues g x) b = 0 := by
  obtain ⟨r,hr,nd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  simp only [map_zero,sub_zero] at hr nd
  have hnz : r.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr nd
  let a := Polynomial.eval₂ (bind₁ g).toRingHom p r
  have h : ∀ x ∈ S, eval x a = 0 := by
    apply reg
    intro x hx hp
    have hh := ann x hx
    rw [hr,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow] at hh
    unfold a
    rw [eval_row_poly]
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hp)
  refine ⟨r.coeff 0,hnz,?_⟩
  intro x hx hp
  have hh := h x hx
  unfold a at hh
  rwa [eval_row_poly,hp,Polynomial.eval₂_at_zero] at hh
end SupportDimension

-- TupleIntegral
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

theorem integral_coordinates (S : Set (I → K)) (g : J → MvPolynomial I K)
    (coord : ∀ i, ∃ f : Polynomial (MvPolynomial J K), f.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (z i) f = 0)
    (p : MvPolynomial I K) :
    ∃ q : Polynomial (MvPolynomial J K), q.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0 := by
  let φ : MvPolynomial J K →+* (S → K) :=
    RingHom.pi (fun z : S => eval (rowValues g z.val))
  let : Algebra (MvPolynomial J K) (S → K) := φ.toAlgebra
  let asFun : MvPolynomial I K →+* (S → K) := RingHom.pi (fun z : S => eval z.val)
  have ev (r : S → K) (f : Polynomial (MvPolynomial J K)) (z : S) :
      Polynomial.eval₂ φ r f z = Polynomial.eval₂ (eval (rowValues g z.val)) (r z) f := by
    let π := Pi.evalRingHom (fun _ : S => K) z
    change π (Polynomial.eval₂ φ r f) = _
    rw [Polynomial.hom_eval₂]
    have eq : π.comp φ = eval (rowValues g z.val) := RingHom.ext fun _ => rfl
    rw [eq]
    rfl
  have hi : ∀ a : MvPolynomial I K, IsIntegral (MvPolynomial J K) (asFun a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have eq : asFun (C c) = algebraMap (MvPolynomial J K) (S → K) (C c) := by
        funext z
        change eval z.val (C c) = eval (rowValues g z.val) (C c)
        rw [eval_C,eval_C]
      rw [eq]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      apply hp.mul
      obtain ⟨f,hf,root⟩ := coord i
      refine ⟨f,hf,?_⟩
      change Polynomial.eval₂ φ (asFun (X i)) f = 0
      funext z
      rw [ev]
      change Polynomial.eval₂ _ (eval z.val (X i)) _ = 0
      rw [eval_X]
      exact root z.val z.property
  obtain ⟨f,hf,root⟩ := hi p
  refine ⟨f,hf,?_⟩
  intro z hz
  have h : Polynomial.eval₂ φ (asFun p) f ⟨z,hz⟩ = 0 := congrFun root ⟨z,hz⟩
  rw [ev] at h
  exact h
end SupportDimension

-- ProjectiveFacts
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      SegreTools.Projective.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
variable {I J F : Type} [Field F] [Algebra F ℂ]

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp
end SupportDimension.Facts

-- BilinearFibre
namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def fibreMatrix [DecidableEq M] {R : Type} [CommRing R] (e : L → I → M) (y : I → R)
    (a : (L × I × I) × M) : R :=
  (if a.2 = e a.1.1 a.1.2.1 then y a.1.2.2 else 0) -
  (if a.2 = e a.1.1 a.1.2.2 then y a.1.2.1 else 0)

def fibre (G : Set (M → K)) (e : L → I → M) (y : I → K) : Prop :=
  ∃ z ∈ G, ∀ l i j, y j * z (e l i) - y i * z (e l j) = 0

lemma fibre_smul {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (h : fibre G e y) (c : K) : fibre G e (c • y) := by
  obtain ⟨z,hz,eq⟩ := h
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,← mul_sub,eq,mul_zero]

lemma fibre_of_product {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (z : M → K) (hz : z ∈ G) (x : L → K) (eq : ∀ l i, z (e l i) = x l * y i) :
    fibre G e y := by
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [eq,eq]
  ring

lemma factor_fibre {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (cover : ∀ z ∈ G, ∃ l i, z (e l i) ≠ 0)
    (hy : y ≠ 0) (h : fibre G e y) :
    ∃ z ∈ G, ∃ x : L → K, x ≠ 0 ∧ ∀ l i, z (e l i) = x l * y i := by
  obtain ⟨z,hz,eq⟩ := h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  let x := fun l => z (e l b) / y b
  have rep (l i) : z (e l i) = x l * y i := by
    unfold x
    rw [div_mul_eq_mul_div,eq_div_iff nz, mul_comm _ (y b),mul_comm _ (y i)]
    exact sub_eq_zero.mp (eq l i b)
  refine ⟨z,hz,x,?_,rep⟩
  intro hx
  obtain ⟨l,i,hi⟩ := cover z hz
  exact hi (by rw [rep,hx,Pi.zero_apply,zero_mul])

lemma fibre_dot [Fintype M] [DecidableEq M] (e : L → I → M) (y : I → K) (z : M → K) (l : L) (i j : I) :
    (∑ a : M, fibreMatrix e y ((l,i,j),a) * z a) =
      y j * z (e l i) - y i * z (e l j) := by
  simp only [fibreMatrix,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma fibre_pull_eval [DecidableEq M] (e : L → I → M) (p : MvPolynomial ((L × I × I) × M) K)
    (y : I → K) :
    eval y (aeval (fibreMatrix e (X : I → MvPolynomial I K)) p) =
      eval (fibreMatrix e y) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have eq : (fun a => aeval y (fibreMatrix e (X : I → MvPolynomial I K) a)) =
      fibreMatrix e y := by
    funext a
    simp only [fibreMatrix,map_sub]
    split_ifs <;> simp
  rw [eq,aeval_eq_eval]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

theorem separate_fibre [Fintype M] [DecidableEq M] (G : Set (M → K)) (e : L → I → M)
    (cert : RowOpens (L × I × I) G) (y : I → K) (hy : ¬ fibre G e y) :
    ∃ p : MvPolynomial I K, eval y p = 1 ∧ ∀ w, fibre G e w → eval w p = 0 := by
  have good : ∀ z ∈ G, ∃ j, (∑ i, fibreMatrix e y (j,i) * z i) ≠ 0 := by
    intro z hz
    by_contra h
    apply hy
    refine ⟨z,hz,?_⟩
    intro l i j
    rw [← fibre_dot e y z]
    exact not_ne_iff.mp (fun h' => h ⟨(l,i,j),h'⟩)
  obtain ⟨p,hp,ok⟩ := cert _ good
  refine ⟨aeval (fibreMatrix e (X : I → MvPolynomial I K)) p,?_,?_⟩
  · rw [fibre_pull_eval,hp]
  rintro w ⟨z,hz,h⟩
  rw [fibre_pull_eval]
  by_contra ne
  obtain ⟨⟨l,i,j⟩,hn⟩ := ok _ ne z hz
  exact hn ((fibre_dot e w z l i j).trans (h l i j))
end SupportDimension

-- ProjectiveCuts
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

def projectRows (G : Set (HSpace m)) (e : L → Fin (n+1) → Fin (m+1)) :
    Set (HSpace n) :=
  {x | ∃ y, y ≠ 0 ∧ projPt y = x ∧ fibre (coneOf G) e y}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma homogeneous_fibre_cut {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) (y : Fin (n+1) → ℂ)
    (hy : y ≠ 0) (miss : ¬ fibre (coneOf G) e y) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, (∃ d, p.IsHomogeneous d) ∧
      eval y p ≠ 0 ∧ ∀ w, fibre (coneOf G) e w → eval w p = 0 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  have hn : ¬ fibre (coneOf G) e ((y b)⁻¹ • y) := by
    intro h
    exact miss (by simpa only [smul_inv_smul₀ nz] using fibre_smul h (y b))
  obtain ⟨p,one,van⟩ := separate_fibre (coneOf G) e (cone_row_opens alg _) _ hn
  obtain ⟨d,q,hq,eq⟩ := homogeneous_chart p b id
  have formula (w : Fin (n+1) → ℂ) (h : w b ≠ 0) :
      eval w q = w b ^ d * eval ((w b)⁻¹ • w) p := by
    have ee : ((fun i => w i / w b) ∘ id) = (w b)⁻¹ • w := by
      funext i
      simp [div_eq_mul_inv,mul_comm]
    simpa only [aeval_eq_eval,ee] using eq w h
  refine ⟨X b * q, ⟨1+d,(isHomogeneous_X ℂ b).mul hq⟩,?_,?_⟩
  · rw [map_mul,eval_X,formula y nz,one,mul_one]
    exact mul_ne_zero nz (pow_ne_zero _ nz)
  intro w hw
  rw [map_mul,eval_X]
  by_cases h : w b = 0
  · rw [h,zero_mul]
  rw [formula w h,van _ (fibre_smul hw _),mul_zero,mul_zero]

theorem algebraic_projectRows {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) : ProjAlg n (projectRows G e) := by
  let A := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ d, p.IsHomogeneous d) ∧
    ∀ w, fibre (coneOf G) e w → eval w p = 0}
  refine ⟨A,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,ept,hi⟩
    exact ⟨y,hy,ept,fun p hp => hp.2 y hi⟩
  rintro ⟨y,hy,ept,van⟩
  refine ⟨y,hy,ept,?_⟩
  by_contra miss
  obtain ⟨p,hp,ne,eq⟩ := homogeneous_fibre_cut alg e y hy miss
  exact ne (van p ⟨hp,eq⟩)

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

-- AvoidDirection
namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

-- CutSupport
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

lemma direction_ne (R : MvPolynomial (Fin (r+1)) ℂ) (h : R ≠ 0) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ eval a R ≠ 0 := by
  by_contra bad
  have ne : X 0 * R ≠ 0 := mul_ne_zero (X_ne_zero _) h
  apply ne
  apply MvPolynomial.funext
  intro a
  rw [map_mul,eval_X,map_zero]
  by_cases az : a 0 = 0
  · rw [az,zero_mul]
  have v : eval a R = 0 := not_ne_iff.mp (fun hv => bad ⟨a,az,hv⟩)
  rw [v,mul_zero]

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

def cutSet (S : Set (HSpace m)) (p : MvPolynomial (Fin (m+1)) ℂ) : Set (HSpace m) :=
  {x ∈ S | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma cutSet_alg (alg : ProjAlg m S) {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : ProjAlg m (cutSet S p) := by
  apply intersection_alg alg
  refine ⟨{p},?_,?_⟩
  · intro q hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact ⟨_,hp⟩
  intro x
  simp
  exact Iff.rfl

lemma cutSet_zero {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∀ z ∈ coneOf (cutSet S p), eval z p = 0 := by
  rintro z ⟨hz,_,w,hw,hpt,zero⟩
  obtain ⟨c,_,rep⟩ := exists_smul_of_projPt_eq hz hw hpt.symm
  rw [rep,eval_smul hp,zero,mul_zero]
end SupportDimension

-- SmoothDrop
namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

def everyLift (q : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z q = 0

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

lemma lift_propagate (sm : SmoothProj m d S) (q : MvPolynomial (Fin (m+1)) ℂ)
    (seed : ∃ W, IsOpen W ∧ (S ∩ W).Nonempty ∧ ∀ x ∈ S ∩ W, everyLift q x) :
    ∀ z ∈ coneOf S, eval z q = 0 := by
  have step (x) (sx : x ∈ S) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ W, IsOpen W → (S ∩ (V ∩ W)).Nonempty →
        (∀ z ∈ S ∩ W, everyLift q z) → ∀ z ∈ S ∩ V, everyLift q z := by
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 x sx
    obtain ⟨u,hu,eu⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [ran]; exact ⟨sx,vx⟩)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 u hu
    let B := Metric.ball u r
    have op : IsOpen B := Metric.isOpen_ball
    obtain ⟨V',op',img⟩ := relative_open_image ov ran hc ret op sub
    have hx : x ∈ S ∩ V' := by rw [← img]; exact ⟨u,Metric.mem_ball_self hr,eu⟩
    refine ⟨V',op',hx.2,?_⟩
    rintro W ow ⟨y,sy,vy,wy⟩ van t ht z hz ez
    obtain ⟨v,hv,ev⟩ := (show y ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ⟨sy,vy⟩)
    obtain ⟨w,hw,ew⟩ := (show t ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ht)
    obtain ⟨a,ha,rep⟩ := exists_smul_of_projPt_eq hz (hg.2.2 w (sub hw)).1 (ez.trans ew.symm)
    let f (t : HChartSpace d) := eval (a • g t) q
    have df : DifferentiableOn ℂ f B :=
      differentiable_eval ((differentiableOn_const a).smul (hg.2.1.mono sub)) q
    have nh : B ∩ (fun t => projPt (g t)) ⁻¹' W ∈ 𝓝 v :=
      ((lift_continuous hg |>.mono sub).isOpen_inter_preimage op ow).mem_nhds
        ⟨hv,(congrArg (fun t => t ∈ W) ev).mpr wy⟩
    have locally : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [nh] with t ht
      obtain ⟨nt,st⟩ := hg.2.2 t (sub ht.1)
      exact van _ ⟨st,ht.2⟩ (a • g t) (smul_ne_zero ha nt) (projPt_smul _ ha)
    rw [rep]
    exact line_identity op (convex_ball _ _) df hv locally hw
  intro z hz
  exact propagate S sm.2.1.isPreconnected (everyLift q) seed step _ hz.2 z hz.1 rfl
end SupportDimension

-- DivisorPieces
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {m d k : ℕ} {S D C : Set (HSpace m)}

lemma small_mono_index (h : SmallSupport m d C) (le : d ≤ k) : SmallSupport m k C := by
  obtain ⟨alg,A,avoid⟩ := h
  have pos (j : Fin (k+1)) : j.val % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
  let B (j : Fin (k+1)) := A ⟨j.val % (d+1),pos j⟩
  refine ⟨alg,B,?_⟩
  intro z hz mem
  obtain ⟨i,hi⟩ := avoid z hz mem
  let j := Fin.castLE (Nat.succ_le_succ le) i
  have eq : B j = A i := by
    apply congrArg A
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨j,by rw [eq]; exact hi⟩

lemma small_union (hc : SmallSupport m k C) (hd : SmallSupport m k D) :
    SmallSupport m k (C ∪ D) := by
  obtain ⟨p,L,hL,cp⟩ := row_certificate hc
  obtain ⟨q,M,hM,dq⟩ := row_certificate hd
  have hp : p ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hL; exact hL)
  have hq : q ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hM; exact hM)
  have ex : ∃ R, eval R (p*q) ≠ 0 := by
    by_contra hn
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro R
    rw [map_zero]
    exact not_ne_iff.mp (fun h => hn ⟨R,h⟩)
  obtain ⟨R,hr⟩ := ex
  rw [map_mul] at hr
  refine ⟨projAlg_union hc.1 hd.1,fun j i => R (j,i),?_⟩
  rintro z hz (c | d)
  · exact cp R (left_ne_zero_of_mul hr) z hz c
  · exact dq R (right_ne_zero_of_mul hr) z hz d
end SupportDimension

-- MetricDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

theorem smooth_dim_lower (sm : SmoothProj m d C) : ((2*d : ℕ) : ℝ≥0∞) ≤ dimH C := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hg,_,vx,img,hc,ret,inj⟩ := sm.2.2 _ hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [img]; exact ⟨hx,vx⟩)
  have diff (v) (hv : v ∈ U) : DifferentiableAt ℝ (fun t => projPt (g t)) v :=
    ((proj_smooth (hg.2.2 v hv).1).differentiableAt one_ne_zero).comp v
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hv)).restrictScalars ℝ)
  have lower := (chart_dim_le _ h img hc ret diff inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (hg.1.mem_nhds hu),finrank_real_of_complex,
    Module.finrank_pi,Fintype.card_fin] at lower
  exact lower

theorem smooth_small_iff (sm : SmoothProj m d C) : SmallSupport m k C ↔ d ≤ k := by
  refine ⟨?_,fun h => small_mono_index (smoothProj_smallSupport sm) h⟩
  intro small
  have le : 2*d ≤ 2*k := Nat.cast_le.mp ((smooth_dim_lower sm).trans (dim_of_small small))
  omega
end SupportDimension

-- RootAdjoin
namespace SupportDimension
open MvPolynomial
variable {I J K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem specialize_monic (S : Set (I → K)) (g : J → MvPolynomial I K)
    (π : MvPolynomial I K →ₐ[K] A)
    (van : ∀ p, (∀ z ∈ S, eval z p = 0) → π p = 0)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) (hq : q.Monic)
    (root : ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0) :
    let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
    ∃ b : Polynomial B, b.Monic ∧ Polynomial.eval₂ (algebraMap B A) (π p) b = 0 := by
  let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
  let t : J → B := fun j => ⟨π (g j),Algebra.subset_adjoin ⟨j,rfl⟩⟩
  let ρ := aeval (R := K) t
  have eq : B.val.comp ρ = π.comp (bind₁ g) := by
    ext j
    simp [ρ,t]
  have e : (algebraMap B A).comp ρ.toRingHom = π.toRingHom.comp (bind₁ g).toRingHom :=
    congrArg AlgHom.toRingHom eq
  refine ⟨q.map ρ.toRingHom, hq.map _, ?_⟩
  change Polynomial.eval₂ (algebraMap B A) (π p) (q.map ρ.toRingHom) = 0
  rw [Polynomial.eval₂_map,e]
  have h := van (Polynomial.eval₂ (bind₁ g).toRingHom p q)
    (fun z hz => (eval_row_poly g z p q).trans (root z hz))
  change π.toRingHom (Polynomial.eval₂ (bind₁ g).toRingHom p q) = 0 at h
  rw [Polynomial.hom_eval₂] at h
  exact h
end SupportDimension

-- MetricAvoidance
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

-- LiftAtlas
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

end SupportDimension
-- FibrePatch
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

end SupportDimension
-- LiftAtlas
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}
theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

end SupportDimension
-- AffinePart
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped Topology
variable {n d : ℕ} {C : Set (HSpace n)} {u : HChartSpace d}
    {z w : Fin (n+1) → ℂ} {i : Fin (n+1)}

def affinePart (i : Fin (n+1)) (z : Fin (n+1) → ℂ) := (z i)⁻¹ • z

end SupportDimension
-- ProjectorAction
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {n : ℕ}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ
end SmallHodge
namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
abbrev ConePoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

abbrev SegreIndex (r n m : ℕ) := Fin (r+1) × Fin (n+1) ≃ Fin (m+1)
variable (e : SegreIndex r n m)

def pairIndex : SegreIndex n r m := (Equiv.prodComm _ _).trans e

def tensor (x : HomVec r) (y : HomVec n) : HomVec m :=
  fun i => x (e.symm i).1 * y (e.symm i).2

lemma tensor_apply (x : HomVec r) (y : HomVec n) (l i) :
    tensor e x y (e (l,i)) = x l * y i := by simp [tensor]

lemma tensor_ne {x : HomVec r} {y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor e x y ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  intro h
  apply mul_ne_zero (show x l ≠ 0 from hl) (show y i ≠ 0 from hi)
  rw [← tensor_apply e,h,Pi.zero_apply]

def traceFn (P : HSpace m) : HSpace n :=
  fun ij => ∑ k, P (e (k,ij.1),e (k,ij.2))

lemma traceFn_smooth : ContDiff ℝ ∞ (traceFn e) := by
  apply contDiff_pi.mpr
  intro ij
  exact ContDiff.sum fun k _ =>
    (ContinuousLinearMap.proj (e (k,ij.1),e (k,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff

def traceMatrix : C(HSpace m,HSpace n) := ⟨traceFn e,(traceFn_smooth e).continuous⟩

lemma trace_regular : ContDiff ℝ ∞ (traceMatrix e) := traceFn_smooth e

lemma tensor_norm_sum (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (h : ∀ i j, a (e (i,j)) = x i * y j) :
    (∑ k, a k * star (a k)) = (∑ i, x i * star (x i)) * (∑ j, y j * star (y j)) := by
  rw [← Equiv.sum_comp e (fun k => a k * star (a k)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,star_mul']
  ring
lemma trace_inj (A : LiftChart X a) (f : HSpace m → HSpace r)
    (reg : ContDiff ℝ ∞ f) (T : HChartSpace q →L[ℂ] HChartSpace a)
    {g : HChartSpace q → HSpace m} {w} (hw : T w ∈ A.U) (dg : DifferentiableAt ℝ g w)
    (hg : (f ∘ g) =ᶠ[𝓝 w] ((fun t => projPt (A.g t)) ∘ T))
    {v u} (h : fderiv ℝ g w v = fderiv ℝ g w u) : T v = T u := by
  have dT := (T.hasFDerivAt (x := w)).restrictScalars ℝ
  have eq := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w (reg.differentiable (by simp) _) dg,
      fderiv_comp w ((lift_c1 A.lift hw).differentiableAt (by simp)) dT.differentiableAt,
      dT.fderiv] at eq
  apply A.inj _ hw
  exact (DFunLike.congr_fun eq v).symm.trans
    ((congrArg (fderiv ℝ f (g w)) h).trans (DFunLike.congr_fun eq u))
end SmallHodge.Padding
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def kron : C(HSpace r × HSpace n,HSpace m) where
  toFun t ij := t.1 ((e.symm ij.1).1,(e.symm ij.2).1) * t.2 ((e.symm ij.1).2,(e.symm ij.2).2)
  continuous_toFun := by
    apply continuous_pi
    intro ij
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)

lemma tensor_proj (x : HomVec r) (y : HomVec n) :
    projPt (tensor e x y) = kron e (projPt x,projPt y) := by
  funext ij
  change tensor e x y ij.1 * star (tensor e x y ij.2) /
    (∑ i, tensor e x y i * star (tensor e x y i)) = _
  rw [tensor_norm_sum e x y _ (tensor_apply e x y)]
  simp only [kron,ContinuousMap.coe_mk,projPt,tensor,star_mul',div_mul_div_comm]
  ring
end SmallHodge.Padding
-- ProjectionDimension
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped ENNReal
variable {n m : ℕ} {L : Type} {G : Set (HSpace m)}

abbrev SelectPair (n m : ℕ) := (Fin (n+1) → Fin (m+1)) × Fin (m+1)

def selectVector (p : SelectPair n m) (x : HSpace m) (i : Fin (n+1)) := x (p.1 i,p.2)

def selectSet (p : SelectPair n m) (G : Set (HSpace m)) :=
  {x ∈ G | selectVector p x ≠ 0}

theorem select_bound (p : SelectPair n m) (G : Set (HSpace m)) :
    dimH ((projPt ∘ selectVector p) '' selectSet p G) ≤ dimH G := by
  refine le_trans (diff_dim_le ?_) (dimH_mono (show selectSet p G ⊆ G from fun _ h => h.1))
  intro x hx
  have d : DifferentiableAt ℝ (selectVector p) x := by
    apply differentiableAt_pi.mpr
    intro i
    exact (ContinuousLinearMap.proj (p.1 i,p.2) : HSpace m →L[ℝ] ℂ).differentiableAt
  exact (((proj_smooth hx.2).differentiableAt one_ne_zero).comp x d).differentiableWithinAt

theorem rows_in_select (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    projectRows G e ⊆ ⋃ p : SelectPair n m, (projPt ∘ selectVector p) '' selectSet p G := by
  rintro _ ⟨y,hy,rfl,hf⟩
  obtain ⟨z,hz,x,hx,he⟩ := factor_fibre cover hy hf
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz.1
  let p : SelectPair n m := (e l,b)
  let c := x l * star (z b) / (∑ j,z j * star (z j))
  have nz : c ≠ 0 := div_ne_zero (mul_ne_zero hl (star_ne_zero.mpr hb)) (normSum_ne_zero' hz.1)
  have eq : selectVector p (projPt z) = c • y := by
    funext i
    change z (e l i) * star (z b) / (∑ j,z j * star (z j)) = c * y i
    rw [he]
    unfold c
    ring
  have sel : projPt z ∈ selectSet p G := ⟨hz.2,eq.symm ▸ smul_ne_zero nz hy⟩
  refine mem_iUnion.mpr ⟨p,projPt z,sel,?_⟩
  rw [Function.comp_apply,eq,projPt_smul _ nz]

theorem rows_dim_le (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    dimH (projectRows G e) ≤ dimH G := by
  refine (dimH_mono (rows_in_select e cover)).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun p => select_bound p G
end SupportDimension

-- ProjectiveImage
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {L : Type} {m n k : ℕ}

theorem small_projectRows {G : Set (HSpace m)} (small : SmallSupport m k G)
    (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    SmallSupport n k (projectRows G e) := by
  exact (small_iff_dim (algebraic_projectRows small.1 e)).mpr
    ((rows_dim_le e cover).trans (dim_of_small small))
end SupportDimension

-- PartialTrace
namespace SupportDimension
variable {K I L M : Type} [Field K] [StarRing K] [Fintype L] [Fintype I] [Fintype M]

theorem tensor_norm_sum (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i) :
    (∑ j : M, z j * star (z j)) = (∑ l, x l * star (x l)) * (∑ i, y i * star (y i)) := by
  rw [← Equiv.sum_comp e (fun j => z j * star (z j)), Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,star_mul']
  ring

theorem partial_trace (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i)
    (hx : (∑ l, x l * star (x l)) ≠ 0) (i j : I) :
    (∑ l, z (e (l,i)) * star (z (e (l,j))) / (∑ t, z t * star (z t))) =
      y i * star (y j) / (∑ t, y t * star (y t)) := by
  have numerator : (∑ l, z (e (l,i)) * star (z (e (l,j)))) =
      (∑ l, x l * star (x l)) * (y i * star (y j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h,h,star_mul']
    ring
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [numerator, tensor_norm_sum e x y z h, ← div_eq_mul_inv, mul_div_mul_left _ _ hx,
    div_eq_mul_inv]
end SupportDimension

namespace SmallHodge
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension SmallHodge.Padding
variable {r n m k : ℕ} {S D : Set (HSpace m)}
lemma trace_point (e : SegreIndex r n m) (x : Fin (r+1) → ℂ)
    (y : Fin (n+1) → ℂ) (z : Fin (m+1) → ℂ) (hx : x ≠ 0)
    (rep : ∀ l i, z (e (l,i)) = x l * y i) :
    traceMatrix e (projPt z) = projPt y := by
  funext ij
  exact partial_trace e x y z rep (normSum_ne_zero' hx) ij.1 ij.2

def SegreRows (e : SegreIndex r n m) (S : Set (HSpace m)) : Prop :=
  ∀ z ∈ coneOf S, ∃ (x : Fin (r+1) → ℂ) (y : Fin (n+1) → ℂ),
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i

lemma covers_all_slots (e : SegreIndex r n m) (D : Set (HSpace m)) :
    ∀ z ∈ coneOf D, ∃ l i, z (e (l,i)) ≠ 0 := by
  intro z hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz.1
  obtain ⟨⟨l,i⟩,he⟩ := e.surjective a
  exact ⟨l,i,by rw [he]; exact ha⟩

lemma trace_image (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (alg : ProjAlg m D) :
    traceMatrix e '' D = projectRows D (fun l i => e (l,i)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨_,_,eq⟩ := alg
    obtain ⟨z,hz,hpt,_⟩ := (eq _).mp hP
    have mem : z ∈ coneOf D := ⟨hz,hpt.symm ▸ hP⟩
    obtain ⟨x,y,hx,hy,rep⟩ := seg z ⟨hz,ds mem.2⟩
    refine ⟨y,hy,?_,fibre_of_product z mem x rep⟩
    rw [← hpt, trace_point e x y z hx rep]
  · rintro P ⟨y,hy,pt,hf⟩
    obtain ⟨z,hz,x,hx,rep⟩ := factor_fibre (covers_all_slots e D) hy hf
    exact ⟨projPt z,hz.2,(trace_point e x y z hx rep).trans pt⟩

theorem trace_support (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (small : SmallSupport m k D) :
    SmallSupport n k (traceMatrix e '' D) := by
  rw [trace_image e seg ds small.1]
  exact small_projectRows small _ (covers_all_slots e D)
end SmallHodge

-- SegrePoint
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def product (X : Set (HSpace r)) (Y : Set (HSpace n)) := kron e '' (X ×ˢ Y)

lemma pair_traces (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P Q} (p : P ∈ X) (q : Q ∈ Y) :
    traceMatrix (pairIndex e) (kron e (P,Q)) = P ∧ traceMatrix e (kron e (P,Q)) = Q := by
  obtain ⟨x,hx,rfl⟩ := rep_of_mem xalg p
  obtain ⟨y,hy,rfl⟩ := rep_of_mem yalg q
  rw [← tensor_proj]
  refine ⟨trace_point (pairIndex e) y x _ hy ?_,trace_point e x y _ hx (tensor_apply e x y)⟩
  intro i j
  exact (tensor_apply e x y j i).trans (mul_comm _ _)

lemma product_mem (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P} (h : P ∈ product e X Y) :
    traceMatrix (pairIndex e) P ∈ X ∧ traceMatrix e P ∈ Y ∧
    kron e (traceMatrix (pairIndex e) P,traceMatrix e P) = P := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := h
  obtain ⟨a,b⟩ := pair_traces e xalg yalg hu hv
  rw [a,b]
  exact ⟨hu,hv,rfl⟩

lemma product_connected (x : IsConnected X) (y : IsConnected Y) : IsConnected (product e X Y) :=
  (x.prod y).image (kron e) (kron e).continuous.continuousOn
end SmallHodge.Padding

-- SegreEquations
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

abbrev Eqns (m : ℕ) := Set (MvPolynomial (Fin (m+1)) ℂ)

def minorEq (l t : Fin (r+1)) (i j : Fin (n+1)) : MvPolynomial (Fin (m+1)) ℂ :=
  MvPolynomial.X (e (l,i)) * MvPolynomial.X (e (t,j)) -
    MvPolynomial.X (e (l,j)) * MvPolynomial.X (e (t,i))

def conditions (A : Eqns r) (B : Eqns n) : Eqns m :=
  {p | (∃ l t i j, p = minorEq e l t i j) ∨
    (∃ i, ∃ f ∈ A, p = rename (fun l => e (l,i)) f) ∨
    (∃ l, ∃ f ∈ B, p = rename (fun i => e (l,i)) f)}

def pureEqns (A : Eqns m) : Prop := ∀ f ∈ A, ∃ t, f.IsHomogeneous t
variable {A : Eqns r} {B : Eqns n} (ha : pureEqns A) (hb : pureEqns B)
include ha hb in
lemma homogeneous : pureEqns (conditions e A B) := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · exact ⟨1+1,((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
  · obtain ⟨d,h⟩ := ha f hf
    exact ⟨d,h.rename_isHomogeneous⟩
  · obtain ⟨d,h⟩ := hb f hf
    exact ⟨d,h.rename_isHomogeneous⟩
include ha hb in
lemma vanish_tensor {x : HomVec r} {y : HomVec n}
    (p : ∀ f ∈ A, eval x f = 0) (q : ∀ f ∈ B, eval y f = 0) :
    ∀ f ∈ conditions e A B, eval (tensor e x y) f = 0 := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · simp only [minorEq,map_sub,map_mul,eval_X,tensor_apply]
    ring
  · have eq : tensor e x y ∘ (fun l => e (l,i)) = y i • x :=
      funext fun l => (tensor_apply e x y l i).trans (mul_comm _ _)
    obtain ⟨d,h⟩ := ha f hf
    rw [eval_rename,eq,Facts.eval_smul h,p f hf,mul_zero]
  · have eq : tensor e x y ∘ (fun i => e (l,i)) = x l • y := funext (tensor_apply e x y l)
    obtain ⟨d,h⟩ := hb f hf
    rw [eval_rename,eq,Facts.eval_smul h,q f hf,mul_zero]
end SmallHodge.Padding

-- SegreProduct
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

lemma recover_tensor {A : Eqns r} {B : Eqns n}
    {z : HomVec m} (hz : z ≠ 0) (h : ∀ f ∈ conditions e A B, eval z f = 0) :
    ∃ (x : HomVec r) (y : HomVec n), x ≠ 0 ∧ y ≠ 0 ∧
      (∀ f ∈ A, eval x f = 0) ∧ (∀ g ∈ B, eval y g = 0) ∧ projPt (tensor e x y) = projPt z := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective a
  have nz : z (e (l,i)) ≠ 0 := ha
  let x := z ∘ (fun t => e (t,i))
  let y := z ∘ (fun j => e (l,j))
  refine ⟨x,y,fun eq => nz (congrFun eq l),fun eq => nz (congrFun eq i),?_,?_,?_⟩
  · intro f hf
    exact (eval_rename (fun t => e (t,i)) z f).symm.trans (h _ (.inr (.inl ⟨i,f,hf,rfl⟩)))
  · intro g hg
    exact (eval_rename (fun j => e (l,j)) z g).symm.trans (h _ (.inr (.inr ⟨l,g,hg,rfl⟩)))
  · have eq : tensor e x y = z (e (l,i)) • z := by
      funext a
      obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective a
      have p := h _ (.inl ⟨l,t,i,j,rfl⟩)
      simp only [minorEq,map_sub,map_mul,eval_X] at p
      rw [tensor_apply,mul_comm]
      exact (sub_eq_zero.mp p).symm
    rw [eq,projPt_smul z nz]

theorem product_alg (ax : ProjAlg r X) (ay : ProjAlg n Y) : ProjAlg m (product e X Y) := by
  obtain ⟨A,hA,vA⟩ := ax
  obtain ⟨B,hB,vB⟩ := ay
  refine ⟨conditions e A B,homogeneous e hA hB,?_⟩
  intro P
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨x,nx,rfl,ex⟩ := (vA _).mp hu
    obtain ⟨y,ny,rfl,ey⟩ := (vB _).mp hv
    exact ⟨tensor e x y,tensor_ne e nx ny,tensor_proj e x y,vanish_tensor e hA hB ex ey⟩
  · rintro ⟨z,hz,rfl,eq⟩
    obtain ⟨x,y,nx,ny,ex,ey,he⟩ := recover_tensor e hz eq
    exact ⟨(projPt x,projPt y),⟨(vA _).mpr ⟨x,nx,rfl,ex⟩,(vB _).mpr ⟨y,ny,rfl,ey⟩⟩,
      (tensor_proj e x y).symm.trans he⟩

theorem rows (ax : ProjAlg r X) (ay : ProjAlg n Y) : SegreRows e (product e X Y) := by
  rintro z ⟨hz,⟨u,v⟩,⟨hu,hv⟩,eq⟩
  obtain ⟨x,nx,rfl⟩ := rep_of_mem ax hu
  obtain ⟨y,ny,rfl⟩ := rep_of_mem ay hv
  obtain ⟨c,nc,he⟩ := Facts.exists_smul_of_projPt_eq hz (tensor_ne e nx ny)
    (eq.symm.trans (tensor_proj e x y).symm)
  refine ⟨c • x,y,smul_ne_zero nc nx,ny,?_⟩
  intro l i
  rw [he,Pi.smul_apply,tensor_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
end SmallHodge.Padding

-- SegreLift
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m) (A : LiftChart X a) (B : LiftChart Y b)
    (L : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b)

def chartSpace (a b : ℕ) : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [HChartSpace,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin])

def source := L ⁻¹' (A.U ×ˢ B.U)

def target := (traceMatrix (pairIndex e)) ⁻¹' A.V ∩ (traceMatrix e) ⁻¹' B.V

def lift (w : HChartSpace (a+b)) := tensor e (A.g (L w).1) (B.g (L w).2)

def coord (P : HSpace m) :=
  L.symm (A.h (traceMatrix (pairIndex e) P),B.h (traceMatrix e P))

lemma lift_hol : HolLiftInto (product e X Y) (source A B L) (lift e A B L) := by
  refine ⟨(A.lift.1.prod B.lift.1).preimage L.continuous,?_,?_⟩
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have ha : (L w).1 ∈ A.U := hw.1
    have hb : (L w).2 ∈ B.U := hw.2
    have da := (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds ha)).comp w
      (L.differentiableAt.fst)
    have db := (B.lift.2.1.differentiableAt (B.lift.1.mem_nhds hb)).comp w
      (L.differentiableAt.snd)
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_pi.mp da (e.symm i).1).mul
      (differentiableAt_pi.mp db (e.symm i).2)
  · intro w hw
    obtain ⟨hx,hX⟩ := A.lift.2.2 (L w).1 hw.1
    obtain ⟨hy,hY⟩ := B.lift.2.2 (L w).2 hw.2
    exact ⟨tensor_ne e hx hy,⟨_,⟨hX,hY⟩,(tensor_proj e _ _).symm⟩⟩

lemma lift_trace (ax : ProjAlg r X) (ay : ProjAlg n Y)
    {w} (hw : w ∈ source A B L) :
    traceMatrix (pairIndex e) (projPt (lift e A B L w)) = projPt (A.g (L w).1) ∧
    traceMatrix e (projPt (lift e A B L w)) = projPt (B.g (L w).2) := by
  rw [lift,tensor_proj]
  exact pair_traces e ax ay (A.lift.2.2 _ hw.1).2 (B.lift.2.2 _ hw.2).2

lemma in_target {w} (hw : w ∈ A.U) : projPt (A.g w) ∈ A.V := by
  have p : projPt (A.g w) ∈ X ∩ A.V := by
    rw [← A.image]
    exact ⟨w,hw,rfl⟩
  exact p.2

lemma lift_image (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    (fun w => projPt (lift e A B L w)) '' source A B L =
      product e X Y ∩ target e A B := by
  ext P
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨px,py⟩ := lift_trace e A B L ax ay hw
    refine ⟨((lift_hol e A B L).2.2 w hw).2,?_,?_⟩
    · exact (show traceMatrix (pairIndex e) (projPt (lift e A B L w)) ∈ A.V by
        rw [px]
        exact in_target A hw.1)
    · exact (show traceMatrix e (projPt (lift e A B L w)) ∈ B.V by
        rw [py]
        exact in_target B hw.2)
  · rintro ⟨hp,hx,hy⟩
    obtain ⟨p,q,eq⟩ := product_mem e ax ay hp
    obtain ⟨ha,ea⟩ := A.coordinate ⟨p,hx⟩
    obtain ⟨hb,eb⟩ := B.coordinate ⟨q,hy⟩
    refine ⟨coord e A B L P,?_,?_⟩
    · simp only [coord,source,Set.mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨ha,hb⟩
    · simp only [lift,coord,ContinuousLinearEquiv.apply_symm_apply,tensor_proj,ea,eb,eq]

lemma coord_cont (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    ContinuousOn (coord e A B L) (product e X Y ∩ target e A B) := by
  have ma : MapsTo (traceMatrix (pairIndex e)) (product e X Y ∩ target e A B) (X ∩ A.V) :=
    fun _ h => ⟨(product_mem e ax ay h.1).1,h.2.1⟩
  have mb : MapsTo (traceMatrix e) (product e X Y ∩ target e A B) (Y ∩ B.V) :=
    fun _ h => ⟨(product_mem e ax ay h.1).2.1,h.2.2⟩
  exact L.symm.continuous.comp_continuousOn
    ((A.cont.comp (traceMatrix _).continuous.continuousOn ma).prodMk
      (B.cont.comp (traceMatrix _).continuous.continuousOn mb))

lemma coord_ret (ax : ProjAlg r X) (ay : ProjAlg n Y)
    (w) (hw : w ∈ source A B L) : coord e A B L (projPt (lift e A B L w)) = w := by
  obtain ⟨px,py⟩ := lift_trace e A B L ax ay hw
  rw [coord,px,py,A.ret _ hw.1,B.ret _ hw.2,Prod.mk.eta,L.symm_apply_apply]
end SmallHodge.Padding

-- SegreSmooth
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m) (A : LiftChart X a) (B : LiftChart Y b)
    (L : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b)

lemma lift_inj (ax : ProjAlg r X) (ay : ProjAlg n Y)
    (w) (hw : w ∈ source A B L) :
    Function.Injective (fderiv ℝ (fun t => projPt (lift e A B L t)) w) := by
  intro v u h
  have dg := (lift_c1 (lift_hol e A B L) hw).differentiableAt one_ne_zero
  have ev := (lift_hol e A B L).1.eventually_mem hw
  apply L.injective
  apply Prod.ext
  · exact trace_inj A _ (trace_regular (pairIndex e))
      ((ContinuousLinearMap.fst ℂ _ _).comp L.toContinuousLinearMap) hw.1 dg
      (ev.mono fun _ ht => (lift_trace e A B L ax ay ht).1) h
  · exact trace_inj B _ (trace_regular e)
      ((ContinuousLinearMap.snd ℂ _ _).comp L.toContinuousLinearMap) hw.2 dg
      (ev.mono fun _ ht => (lift_trace e A B L ax ay ht).2) h

def productChart (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    LiftChart (product e X Y) (a+b) where
  U := source A B L
  V := target e A B
  g := lift e A B L
  h := coord e A B L
  lift := lift_hol e A B L
  op := (A.op.preimage (traceMatrix _).continuous).inter (B.op.preimage (traceMatrix _).continuous)
  image := lift_image e A B L ax ay
  cont := coord_cont e A B L ax ay
  ret := coord_ret e A B L ax ay
  inj := lift_inj e A B L ax ay

lemma ofCharts (ax : ProjAlg r X) (cx : IsConnected X) (hx : HasCharts X a) :
    SmoothProj r a X := by
  refine ⟨ax,cx,?_⟩
  intro p hp
  obtain ⟨A,h⟩ := hx p hp
  exact ⟨A.U,A.V,A.g,A.h,A.lift,A.op,h,A.image,A.cont,A.ret,A.inj⟩

theorem product_smooth (sx : SmoothProj r a X) (sy : SmoothProj n b Y) :
    SmoothProj m (a+b) (product e X Y) := by
  apply ofCharts (product_alg e sx.1 sy.1) (product_connected e sx.2.1 sy.2.1)
  intro p hp
  obtain ⟨hx,hy,_⟩ := product_mem e sx.1 sy.1 hp
  obtain ⟨A,hA⟩ := smooth_charts sx _ hx
  obtain ⟨B,hB⟩ := smooth_charts sy _ hy
  exact ⟨productChart e A B (chartSpace a b) sx.1 sy.1,hA,hB⟩
end SmallHodge.Padding

-- StandardPoint
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective SmallHodge
open scoped Topology
variable {n d : ℕ} {C : Set (HSpace n)} {z : Fin (n+1) → ℂ}
    {i j k : Fin (n+1)} {x : HSpace n}

def standardPoint (i : Fin (n+1)) (x : HSpace n) := fun j => x (j,i) / x (i,i)

theorem standard_diag (nz : z ≠ 0) : projPt z (i,i) ≠ 0 ↔ z i ≠ 0 := by
  constructor
  · exact fun h b => h (by simp [projPt,b])
  intro ne
  exact div_ne_zero (mul_ne_zero ne (star_ne_zero.mpr ne)) (normSum_ne_zero' nz)

theorem standard_formula (nz : z ≠ 0) (ne : z i ≠ 0) :
    standardPoint i (projPt z) = affinePart i z := by
  have ns := star_ne_zero.mpr ne
  have B := normSum_ne_zero' nz
  funext j
  simp only [standardPoint,projPt,affinePart,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem standard_own (hi : x (i,i) ≠ 0) : standardPoint i x i = 1 := div_self hi

theorem standard_rep (alg : ProjAlg n C) (hx : x ∈ C) (hi : x (i,i) ≠ 0) :
    standardPoint i x ≠ 0 ∧ projPt (standardPoint i x) = x := by
  obtain ⟨_,_,e⟩ := alg
  obtain ⟨z,nz,rfl,_⟩ := (e x).mp hx
  have ne := (standard_diag nz).mp hi
  rw [standard_formula nz ne]
  exact ⟨smul_ne_zero (inv_ne_zero ne) nz,projPt_smul _ (inv_ne_zero ne)⟩
end SupportDimension

-- PaddingLine
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

def line := {P : HSpace 1 | ∃ z : HomVec 1, z ≠ 0 ∧ projPt z = P}

lemma line_alg : ProjAlg 1 line := by
  refine ⟨∅,fun f hf => by simp at hf,?_⟩
  intro P
  simp [line]

abbrev Idx := Fin (1+1)

def affine (i : Idx) (u : HChartSpace 1) : HomVec 1 := fun l => if l=i then 1 else u 0

lemma affine_ne (i : Idx) (u) : affine i u ≠ 0 := by
  intro h
  simpa [affine] using congrFun h i

lemma affine_hol (i : Idx) : HolLiftInto line univ (affine i) := by
  refine ⟨isOpen_univ,?_,fun u _ => ⟨affine_ne i u,_,affine_ne i u,rfl⟩⟩
  apply differentiableOn_pi.mpr
  intro l
  by_cases h : l = i
  · simp only [affine,if_pos h]
    exact differentiableOn_const _
  · simp only [affine,if_neg h]
    exact (ContinuousLinearMap.proj 0 : HChartSpace 1 →L[ℂ] ℂ).differentiable.differentiableOn

def patch (i : Idx) := {P : HSpace 1 | P (i,i) ≠ 0}

def inverse (i j : Idx) (P : HSpace 1) : HChartSpace 1 :=
  fun _ => standardPoint i P j

lemma affine_patch (i : Idx) (u) : projPt (affine i u) ∈ patch i :=
  (standard_diag (affine_ne i u)).mpr (by simp [affine])
variable {i j : Idx}

lemma inverse_ret (hij : i ≠ j) (u) : inverse i j (projPt (affine i u)) = u := by
  funext l
  have hl : l = 0 := Subsingleton.elim _ _
  rw [hl,inverse,standard_formula (affine_ne i u) (show affine i u i ≠ 0 by simp [affine])]
  simp [affinePart,affine,hij.symm]

lemma affine_image (hij : i ≠ j) :
    (fun u => projPt (affine i u)) '' univ = line ∩ patch i := by
  ext P
  constructor
  · rintro ⟨u,_,rfl⟩
    exact ⟨((affine_hol i).2.2 u trivial).2,affine_patch i u⟩
  rintro ⟨hp,hv⟩
  have hi : P (i,i) ≠ 0 := hv
  have eq : affine i (inverse i j P) = standardPoint i P := by
    funext l
    rcases (show l=i ∨ l=j from by unfold Idx at *; omega) with h|h
    · rw [h,affine,if_pos rfl,standard_own hi]
    · rw [h,affine,if_neg hij.symm]
      rfl
  exact ⟨inverse i j P,trivial,(congrArg projPt eq).trans (standard_rep line_alg hp hi).2⟩

lemma inverse_deriv {P : HSpace 1} (hP : P ∈ patch i) :
    DifferentiableAt ℝ (inverse i j) P := by
  apply differentiableAt_pi.mpr
  intro l
  change DifferentiableAt ℝ (fun x : HSpace 1 => x (j,i) / x (i,i)) P
  simp only [div_eq_mul_inv]
  exact (ContinuousLinearMap.proj (j,i) : HSpace 1 →L[ℝ] ℂ).differentiableAt.mul
    ((ContinuousLinearMap.proj (i,i) : HSpace 1 →L[ℝ] ℂ).differentiableAt.inv hP)

lemma affine_inj (hij : i ≠ j) (u) :
    Function.Injective (fderiv ℝ (fun t => projPt (affine i t)) u) := by
  have eq : inverse i j ∘ (fun t => projPt (affine i t)) = id := funext (inverse_ret hij)
  have dg := (lift_c1 (affine_hol i) (mem_univ u)).differentiableAt one_ne_zero
  have e := fderiv_comp u (inverse_deriv (j := j) (affine_patch i u)) dg
  rw [eq,fderiv_id] at e
  intro v w h
  exact (DFunLike.congr_fun e v).trans
    ((congrArg (fderiv ℝ (inverse i j) (projPt (affine i u))) h).trans
      (DFunLike.congr_fun e w).symm)

def affineChart (hij : i ≠ j) : LiftChart line 1 where
  U := univ
  V := patch i
  g := affine i
  h := inverse i j
  lift := affine_hol i
  op := isOpen_ne_fun (continuous_apply (i,i)) continuous_const
  image := affine_image hij
  cont := fun _ h => (inverse_deriv h.2).continuousAt.continuousWithinAt
  ret := fun _ _ => inverse_ret hij _
  inj := fun _ _ => affine_inj hij _
end SmallHodge.Padding

-- PaddingFactor
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

lemma line_cover (P) (hP : P ∈ line) : P ∈ patch 0 ∨ P ∈ patch 1 := by
  obtain ⟨z,hz,rfl⟩ := hP
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have mem : projPt z ∈ patch i := (standard_diag hz).mpr hi
  fin_cases i
  · exact .inl mem
  · exact .inr mem

lemma patch_connected {i j : Idx} (hij : i ≠ j) : IsConnected (line ∩ patch i) := by
  rw [← affine_image hij]
  apply isConnected_univ.image
  intro u hu
  exact (lift_c1 (affine_hol i) hu).continuousAt.continuousWithinAt

lemma line_connected : IsConnected line := by
  have eq : line ∩ patch 0 ∪ line ∩ patch 1 = line := by
    rw [← inter_union_distrib_left]
    exact inter_eq_self_of_subset_left fun _ hp => line_cover _ hp
  have both : ((line ∩ patch 0) ∩ (line ∩ patch 1)).Nonempty := by
    let z : HomVec 1 := fun _ => 1
    have nz : z ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have h : projPt z ∈ line := ⟨z,nz,rfl⟩
    exact ⟨_,⟨h,(standard_diag nz).mpr one_ne_zero⟩,h,(standard_diag nz).mpr one_ne_zero⟩
  exact eq ▸ (patch_connected (show (0 : Idx) ≠ 1 by decide)).union both
    (patch_connected (show (1 : Idx) ≠ 0 by decide))

theorem line_smooth : SmoothProj 1 1 line := by
  apply ofCharts line_alg line_connected
  intro P hP
  rcases line_cover _ hP with h|h
  · exact ⟨affineChart (show (0 : Idx) ≠ 1 by decide),h⟩
  · exact ⟨affineChart (show (1 : Idx) ≠ 0 by decide),h⟩

end SmallHodge.Padding
end

open OMA.S_wp_hodge_conjecture SmallHodge SmallHodge.Padding

private lemma kron_read {r n m : ℕ} (e : SegreIndex r n m) (P : HSpace r) (x : HSpace n) (i j a b) :
    kron e (P,x) (e (j,i),e (b,a)) = x (i,a)*P (j,b) := by
  simp only [kron, ContinuousMap.coe_mk, Equiv.symm_apply_apply]
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem Route02.padding : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3.H2 := by
  intro n d X sx
  let m := n+n+1
  obtain ⟨e⟩ : Nonempty (SegreIndex 1 n m) := ⟨Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]; dsimp [m]; omega)⟩
  refine ⟨m,pairIndex e,product e line X,?_,?_,?_⟩
  · rw [Nat.add_comm d]
    exact product_smooth e line_smooth sx
  · intro y
    constructor
    · rintro ⟨⟨P,x⟩,⟨⟨v,hv,eq⟩,hx⟩,rfl⟩
      change projPt v = P at eq
      subst P
      refine ⟨x,hx,v,hv,?_⟩
      intro i j a b
      change (kron e (projPt v,x)) (e (j,i),e (b,a)) = _
      exact kron_read e (projPt v) x i j a b
    · rintro ⟨x,hx,v,hv,h⟩
      refine ⟨(projPt v,x),⟨⟨v,hv,rfl⟩,hx⟩,?_⟩
      funext ij
      rcases ij with ⟨u,w⟩
      obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective u
      obtain ⟨⟨b,a⟩,rfl⟩ := e.surjective w
      exact (kron_read e (projPt v) x i j a b).trans (h i j a b).symm
  · intro k Z sub small
    exact trace_support e (rows e line_alg sx.1) sub small
end

-- GeomCut
section
-- Adapted from @William7743, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee8873138d3129fdfacd600c20a84fe8de539ba0/reductions/wp-hodge-conjecture.R2.H3.R3.lean

/-!
# Slicing a nonzero product pairing over the projective line

Credit: @William7743. Statement by @Hennyrick. Parent by @matthewalbert-tech.
This gives a conditional reduction of the support-lowering step. H1 only
asks for a nonzero product evaluation on a family of dimension at most
j+1, the same dimension bound as the given support. Neither a class in a
specified fibre nor a support of dimension at most j is supplied. The
source can be singular, reducible and have vertical components.

The determinant trick, rational separation and push lemmas adapt my
#325942. The cap, prism and affine contraction lemmas adapt my #326411.
This file proves its own geometric slicing and cap localization. No
pending result is imported. The new argument first finds an exceptional
finite set using a zero-dimensional linear slice. A fibre outside its
projection is cut out in the original projective space by homogeneous
substitution. The pullback of the degree two cocycle has a primitive away
from that fibre. The chain is localized before projection, and the
neighborhood argument is applied only after projection to the smooth X.

H1 contains the unresolved Hodge input. H2 is ordinary two-set subdivision
(Hatcher, Algebraic Topology, Proposition 2.21). H3 is a neighborhood
property for projective pairs, as in #326411.
-/

open OMA.S_wp_hodge_conjecture SegreTools.Projective
open Set
open scoped BigOperators
noncomputable section
namespace Route02.Sliced

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m N : ℕ}

/-- Ordinary small chains. The filling never leaves the given set. -/
def H2 : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (Y U V : Set E), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (j : ℕ) (a : Chain j E), ChainIn Y a → IsCycle a →
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = a-u

/-- Ordinary topology of compact projective pairs. The cochain is zero
on every chain in T. In a neighborhood we only ask about cycles. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    ∀ (j : ℕ) (L : Chain j (HSpace n) →ₗ[ℚ] ℚ),
      (∀ b, ChainIn X b → L (boundary j b) = 0) →
      (∀ a, ChainIn T a → L a = 0) →
      ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ u, ChainIn (X ∩ V) u → IsCycle u → L u = 0


section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh


/-- An open set of detecting tuples containing the given good tuple. -/
theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem open_rows {n j : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n j Y) :
    ∃ p : MvPolynomial (Fin (j+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (j+1) × Fin (n+1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, L (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (j+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,?_,?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dcaf7b8ad8a30b948d9be5816fad227a16bd8f6/reductions/wp-hodge-conjecture.R3.lean (via LTS Wiki)
-- The common_projection argument of @zxcipo753, now with the certificate above.
lemma union_support {n j : ℕ} {Y Z : Set (HSpace n)}
    (hY : SmallSupport n j Y) (hZ : SmallSupport n j Z) : SmallSupport n j (Y ∪ Z) := by
  obtain ⟨p,hp,yp⟩ := open_rows hY
  obtain ⟨q,hq,zq⟩ := open_rows hZ
  have existsL : ∃ L, eval L (p*q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L,hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨projAlg_union hY.1 hZ.1,fun r i => L (r,i),?_⟩
  rintro z hn (hy | hz)
  · exact yp L (left_ne_zero_of_mul hL) z hn hy
  · exact zq L (right_ne_zero_of_mul hL) z hn hz

end Avoidance

lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]

theorem obstruction_iff {n t j : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n)) :
    (¬ ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
      ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
        ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a) ↔
    ∃ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 ∧
      (∀ b : Chain (t+1) (HSpace n), ChainIn X b → L (boundary t b) = 0) ∧
      ∀ A : Set (HSpace n), A ⊆ X → SmallSupport n j A →
        ∀ a : Chain t (HSpace n), ChainIn A a → IsCycle a → L a = 0 := by
  have emp : SmallSupport n j ∅ := ⟨projAlg_empty' n,0,fun _ _ h => h.elim⟩
  constructor
  · intro hn
    let W : Submodule ℚ (Chain t (HSpace n)) :=
      { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
            ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
              ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
        zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
          0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
        add_mem' := by
          rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
          refine ⟨A ∪ B,Set.union_subset hA hB,union_support sA sB,a+u,?_,
            add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
          · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
              (chainIn_mono Set.subset_union_right hu)
          · rw [map_add, eb, ef]
            abel
        smul_mem' := by
          rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
          refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
          rw [map_smul, eb, smul_sub] }
    have nc : c ∉ W := hn
    obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem nc
    refine ⟨L,ne,?_,?_⟩
    · intro b hb
      exact hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        b,hb,(sub_zero _).symm⟩
    · intro A hA sA a ha za
      exact hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
  · rintro ⟨L,ne,hb,ha⟩ ⟨A,hA,sA,a,h,za,b,hb',e⟩
    have hzero := hb b hb'
    rw [e,map_sub,ha A hA sA a h za,sub_zero] at hzero
    exact ne hzero


section Geometry
open MvPolynomial

/-- Finiteness in an affine chart, by testing one perturbation per
coordinate in a determinant certificate. -/
lemma finite_chart {Y : Set (HSpace n)} (hy : SmallSupport n 0 Y) : Y.Finite := by
  classical
  obtain ⟨⟨A,hA,hY⟩,L₀,hL⟩ := hy
  let l := L₀ 0
  let Z := {z : Fin (n+1) → ℂ | z ≠ 0 ∧ ∀ f ∈ A, eval z f = 0}
  let dot := fun (a z : Fin (n+1) → ℂ) => ∑ i, a i * z i
  let normalize := fun (a z : Fin (n+1) → ℂ) => fun i : Fin (n+1) => z i / dot a z
  have hl (z) (hz : z ∈ Z) : dot l z ≠ 0 := by
    obtain ⟨i,hi⟩ := hL z hz.1 ((hY _).mpr ⟨z,hz.1,rfl,hz.2⟩)
    rw [show i = 0 by omega] at hi
    exact hi
  have coord (i : Fin (n+1)) : ∃ t : Set ℂ, t.Finite ∧ ∀ z ∈ Z, normalize l z i ∈ t := by
    classical
    let L : Unit × Fin (n+1) → ℂ := fun s ↦ l s.2
    obtain ⟨p,hp,hc⟩ := cone_certificate A hA L (fun z hz he ↦ ⟨(),hl z ⟨hz,he⟩⟩)
    let M : Unit × Fin (n+1) → Polynomial ℂ := fun a ↦
        Polynomial.C (l a.2) + if a.2 = i then Polynomial.X else 0
    let P := eval₂Hom Polynomial.C M p
    let K := fun t : ℂ ↦ fun a : Unit × Fin (n+1) ↦ l a.2 + if a.2 = i then t else 0
    have ev (t : ℂ) : Polynomial.eval t P = eval (K t) p := by
      have e : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C M) = eval (K t) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [Polynomial.evalRingHom]
        · intro a
          rw [RingHom.comp_apply,eval₂Hom_X',eval_X]
          by_cases h : a.2 = i <;> simp [K,M,h]
      exact DFunLike.congr_fun e p
    have hn : P ≠ 0 := by
      have ht : K 0 = L := by ext a; simp [L,K]
      have h := ev 0
      rw [ht,hp] at h
      intro he
      rw [he,Polynomial.eval_zero] at h
      exact zero_ne_one h
    refine ⟨insert 0 ((fun t : ℂ ↦ -(t⁻¹)) '' {x | P.IsRoot x}),
      ((Polynomial.finite_setOfPred_isRoot hn).image _).insert 0,?_⟩
    intro z hz
    by_cases hi : z i = 0
    · left
      simp [normalize,hi]
    right
    let t := -(dot l z / z i)
    refine ⟨t,?_,?_⟩
    · change Polynomial.eval t P = 0
      rw [ev]
      by_contra he
      obtain ⟨j,hj⟩ := hc (K t) he z hz.1 hz.2
      apply hj
      simp only [K,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ, if_true]
      change dot l z + t * z i = 0
      rw [show t = -(dot l z / z i) from rfl, neg_mul, div_mul_cancel₀ _ hi, add_neg_cancel]
    · simp [t,normalize]
  have finite : (normalize l '' Z).Finite := by
    choose t ht hc using coord
    refine (Set.Finite.pi' ht).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact fun i ↦ hc i z hz
  refine (finite.image projPt).subset ?_
  intro x hx
  obtain ⟨z,hn,rfl,he⟩ := (hY x).mp hx
  refine ⟨normalize l z,⟨z,⟨hn,he⟩,rfl⟩,?_⟩
  have eq : normalize l z = (dot l z)⁻¹ • z := by
    funext i
    simp only [normalize,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [eq,projPt_smul z (inv_ne_zero (hl z ⟨hn,he⟩))]

-- A linear section, adapted from @jimmyvosika.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/187266 (via LTS Wiki)
lemma eval_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j) =
      ∑ j, l j * z j := by
  simp [map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma isHomogeneous_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (l j)).mul
    (MvPolynomial.isHomogeneous_X ℂ j)

/-- A linear section of a projective algebraic set is a projective algebraic set. -/
lemma projAlg_linSection {n r : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (ℓ : Fin r → Fin (n + 1) → ℂ) :
    ProjAlg n {x : HSpace n | x ∈ Y ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
      ∀ i, ∑ j, ℓ i j * z j = 0} := by
  obtain ⟨E, hEh, hE⟩ := hY
  refine ⟨E ∪ Set.range (fun i : Fin r =>
      ∑ j : Fin (n + 1), MvPolynomial.C (ℓ i j) * MvPolynomial.X j), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hEh f hf
    · exact ⟨1, isHomogeneous_linForm (ℓ i)⟩
  · intro x
    constructor
    · rintro ⟨hxY, hall⟩
      obtain ⟨z, hz, hzx, hEz⟩ := (hE x).1 hxY
      refine ⟨z, hz, hzx, ?_⟩
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz f hf
      · rw [eval_linForm]; exact hall z hz hzx i
    · rintro ⟨z, hz, hzx, hall⟩
      refine ⟨(hE x).2 ⟨z, hz, hzx, fun f hf => hall f (Or.inl hf)⟩, ?_⟩
      intro w hw hwx i
      apply dot_eq_zero_of_projPt_eq hw (hzx.trans hwx.symm) (ℓ i)
      have h := hall _ (Or.inr ⟨i,rfl⟩)
      rwa [eval_linForm] at h

/-- The common zero locus of the initial j+1 linear forms is finite.
After excluding its parameter values, the same forms work on every
remaining fibre. -/
lemma initial_slice {Y : Set (HSpace N)} (hY : SmallSupport N (j+1) Y)
    (P : C(HSpace N,HSpace 1)) :
    ∃ (L : Fin (j+1) → Fin (N+1) → ℂ) (E : Set (HSpace 1)), E.Finite ∧
    ∀ z : Fin (N+1) → ℂ, z ≠ 0 → projPt z ∈ Y → P (projPt z) ∉ E →
      ∃ i, (∑ a, L i a * z a) ≠ 0 := by
  obtain ⟨alg,M,miss⟩ := hY
  let L := fun i : Fin (j+1) => M i.castSucc
  let T := {x ∈ Y | ∀ z : Fin (N+1) → ℂ, z ≠ 0 → projPt z = x →
    ∀ i, ∑ a, L i a * z a = 0}
  have small : SmallSupport N 0 T := by
    refine ⟨projAlg_linSection alg L,fun _ => M (Fin.last _),?_⟩
    intro z hn ht
    obtain ⟨i,hi⟩ := miss z hn ht.1
    induction i using Fin.lastCases with
    | last => exact ⟨0,hi⟩
    | cast i => exact (hi (ht.2 z hn rfl i)).elim
  refine ⟨L,P '' T,(finite_chart small).image _,?_⟩
  intro z hn hy outside
  by_contra! zero
  exact outside ⟨_,⟨hy,fun w hw e i =>
    dot_eq_zero_of_projPt_eq hw e.symm (L i) (zero i)⟩,rfl⟩

lemma avoid_parameter (E : Set (HSpace 1)) (h : E.Finite) :
    ∃ a : ℂ, projPt ![(1 : ℂ),a] ∉ E := by
  let f : ℂ → HSpace 1 := fun a => projPt ![(1 : ℂ),a]
  have inj : Function.Injective f := by
    intro a b he
    have hb : ![(1 : ℂ),b] ≠ 0 := fun hz => one_ne_zero (congrFun hz 0)
    have ha : ∑ i : Fin 2, ![-a,(1 : ℂ)] i * ![(1 : ℂ),a] i = 0 := by
      simp [Fin.sum_univ_two]
    have hw := dot_eq_zero_of_projPt_eq hb he ![-a,(1 : ℂ)] ha
    simp [Fin.sum_univ_two] at hw
    linear_combination -hw
  exact (h.preimage inj.injOn).exists_notMem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R1.lean#L80-L113 (via LTS Wiki)
-- @AnilAlapati, with the norm lemma from the imported R2.
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
-- @tharunekam.
/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring


lemma equations_at {Y : Set (HSpace n)} {A : Set (MvPolynomial (Fin (n+1)) ℂ)}
    (hom : ∀ f ∈ A, ∃ d, f.IsHomogeneous d)
    (cut : ∀ x, x ∈ Y ↔ ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∀ p ∈ A, eval w p = 0)
    (z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    projPt z ∈ Y ↔ ∀ p ∈ A, eval z p = 0 := by
  constructor
  · intro h p hp
    obtain ⟨w,hw,he,zero⟩ := (cut _).mp h
    obtain ⟨a,_,e⟩ := (projPt_eq_iff hz hw).mp he.symm
    obtain ⟨d,hd⟩ := hom p hp
    have ee : z = a • w := funext e
    rw [ee,eval_smul hd,zero p hp,mul_zero]
  · exact fun h => (cut _).mpr ⟨z,hz,rfl,h⟩

lemma linear_fibre {X₀ : Set (HSpace n)} {Y : Set (HSpace N)}
    (hX : ProjAlg n X₀) (hY : ProjAlg N Y)
    (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ T : Set (HSpace n), T ⊆ X₀ ∧ ProjAlg n T ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (projPt z ∈ T ↔ projPt z ∈ X₀ ∧
        projPt (fun h => z (e.symm h).1 * v (e.symm h).2) ∈ Y) := by
  classical
  obtain ⟨A,ha,xa⟩ := hX
  obtain ⟨B,hb,yb⟩ := hY
  let R : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ := fun i =>
    C (v (e.symm i).2) * X (e.symm i).1
  let recode := eval₂Hom (C : ℂ →+* MvPolynomial (Fin (n+1)) ℂ) R
  let D := A ∪ recode '' B
  have hom : ∀ f ∈ D, ∃ d, f.IsHomogeneous d := by
    rintro f (hf | ⟨b,hb',rfl⟩)
    · exact ha _ hf
    obtain ⟨d,hd⟩ := hb _ hb'
    exact ⟨1*d, hd.eval₂ C R (fun r => isHomogeneous_C _ r)
      (fun i => isHomogeneous_C_mul_X _ _)⟩
  let T := {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ D, eval z f = 0}
  refine ⟨T,?_,⟨D,hom,fun _ => Iff.rfl⟩,?_⟩
  · rintro x ⟨z,hz,rfl,zero⟩
    exact (xa _).mpr ⟨z,hz,rfl,fun p hp => zero p (.inl hp)⟩
  intro z hz
  let w := fun h => z (e.symm h).1 * v (e.symm h).2
  have hw : w ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
    intro he
    apply mul_ne_zero hi hr
    simpa only [w,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun he (e (i,r))
  have mat : (eval z).comp recode = eval w := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [recode,RingHom.comp_apply,eval₂Hom_C,eval_C]
    · intro i
      simp only [recode,RingHom.comp_apply,eval₂Hom_X',R,map_mul,eval_C,eval_X,w,mul_comm]
  rw [equations_at (Y := T) hom (fun _ => Iff.rfl) z hz,equations_at ha xa z hz,
    equations_at hb yb w hw]
  constructor
  · intro h
    exact ⟨fun f hf => h _ (.inl hf),fun f hf => by
      rw [← mat,RingHom.comp_apply]
      exact h _ (.inr ⟨f,hf,rfl⟩)⟩
  · rintro ⟨h₁,h₂⟩ f (hf | ⟨g,hg,rfl⟩)
    · exact h₁ f hf
    · exact (DFunLike.congr_fun mat g).trans (h₂ g hg)


/-- A small fibre over every parameter outside one finite set. -/
lemma generic_fibre {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (hX : ProjAlg n X) (hY : SmallSupport N (j+1) Y)
    (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) (P : C(HSpace N,HSpace 1))
    (hp : ∀ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
      P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) :
    ∃ D : Set (HSpace 1), D.Finite ∧ ∀ v : Fin 2 → ℂ, v ≠ 0 → projPt v ∉ D →
    ∃ T : Set (HSpace n), T ⊆ X ∧ SmallSupport n j T ∧
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (projPt z ∈ T ↔ projPt z ∈ X ∧
        projPt (fun h => z (e.symm h).1 * v (e.symm h).2) ∈ Y) := by
  obtain ⟨L,D,hd,good⟩ := initial_slice hY P
  refine ⟨D,hd,?_⟩
  intro v hv avoid
  obtain ⟨T,sub,alg,cut⟩ := linear_fibre hX hY.1 e v hv
  let M := fun i b => ∑ a : Fin 2, L i (e (b,a)) * v a
  refine ⟨T,sub,⟨alg,M,?_⟩,cut⟩
  intro z hz mem
  let w := fun h => z (e.symm h).1 * v (e.symm h).2
  have hw : w ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
    intro he
    apply mul_ne_zero hi hr
    simpa only [w,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun he (e (i,r))
  have outside : P (projPt w) ∉ D := by rwa [hp z v hz hv]
  obtain ⟨i,hi⟩ := good w hw (((cut z hz).mp mem).2) outside
  refine ⟨i,?_⟩
  rw [← e.sum_comp (fun a => L i a * w a),Fintype.sum_prod_type] at hi
  refine mt (fun h => ?_) hi
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [M]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [w,Equiv.symm_apply_apply]
  ring


lemma fibre_choice {X : Set (HSpace n)} {Y : Set (HSpace N)}
    (hX : ProjAlg n X) (hY : SmallSupport N (j+1) Y)
    (e : Fin (n+1) × Fin 2 ≃ Fin (N+1))
    (F : C(HSpace N,HSpace n)) (P : C(HSpace N,HSpace 1))
    (points : ∀ y ∈ Y, ∃ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y ∧
      projPt z ∈ X ∧ F y = projPt z ∧ P y = projPt w)
    (hp : ∀ (z : Fin (n+1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
      P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) :
    ∃ (T : Set (HSpace n)) (l : Fin 2 → ℂ), T ⊆ X ∧ SmallSupport n j T ∧
      ∀ y ∈ Y, F y ∈ X ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y ∧
        ((∑ i, l i * w i) = 0 → F y ∈ T) := by
  obtain ⟨D,hD,fib⟩ := generic_fibre hX hY e P hp
  obtain ⟨a,ha⟩ := avoid_parameter D hD
  let v := ![(1 : ℂ),a]
  have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨T,sub,sm,cut⟩ := fib v hv ha
  refine ⟨T,![-a,1],sub,sm,?_⟩
  intro y hy
  obtain ⟨z,w,hz,hw,prod,zx,fy,py⟩ := points y hy
  refine ⟨fy.symm ▸ zx,w,hw,py.symm,?_⟩
  intro eq
  have h₁ : w 1 = a * w 0 := by
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_mul] at eq
    linear_combination eq
  have scale : w = w 0 • v := by
    funext i
    fin_cases i
    · simp [v]
    · simpa [v,mul_comm] using h₁
  have nz : w 0 ≠ 0 := fun h => hw (scale.trans (by rw [h,zero_smul]))
  rw [fy,cut z hz]
  refine ⟨zx,?_⟩
  let q := fun h => z (e.symm h).1 * v (e.symm h).2
  have back : projPt (w 0 • q) = y := by
    refine Eq.trans (congrArg projPt ?_) prod
    funext h
    change w 0 * (z (e.symm h).1 * v (e.symm h).2) = _
    rw [mul_left_comm]
    exact congrArg (fun b => z (e.symm h).1 * b) (congrFun scale.symm (e.symm h).2)
  rw [projPt_smul q nz] at back
  exact back.symm ▸ hy

end Geometry

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem face_pair (σ : Simplex (j+2) E) (i : Fin (j+3)) (k : Fin (j+2)) :
    simplexFace (simplexFace σ (i.succAbove k)) (k.predAbove i) =
    simplexFace (simplexFace σ i) k := by
  apply ContinuousMap.ext
  intro x
  change σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x)) =
    σ (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succAbove_succAbove_succAbove_predAbove i k)

theorem sign_pair (i : Fin (j+3)) (k : Fin (j+2)) :
    (-1:ℚ) ^ (i.succAbove k).val * (-1:ℚ) ^ (k.predAbove i).val =
      - ((-1:ℚ) ^ i.val * (-1:ℚ) ^ k.val) := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have he : k.castSucc.val + (i.pred (by intro e; rw [e] at h; exact (Fin.not_lt_zero _) h)).val + 1 = i.val + k.val := by
      simp only [Fin.val_castSucc,Fin.val_pred]; omega
    rw [← he,pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have he : k.succ.val + (i.castPred (by intro e; rw [e] at h; exact (not_lt.mpr h) (Fin.castSucc_lt_last k))).val = i.val + k.val + 1 := by
      simp only [Fin.val_succ,Fin.coe_castPred]; omega
    rw [he,pow_succ]; ring

theorem boundary_boundary (c : Chain (j+2) E) :
    boundary j (boundary (j+1) c) = 0 := by
  suffices h : (boundary (E:=E) j).comp (boundary (j+1)) = 0 from
    DFunLike.congr_fun h c
  apply map_ext
  intro σ
  simp only [LinearMap.comp_apply, boundary_atom, map_sum, map_smul, Finset.smul_sum,
    smul_smul, LinearMap.zero_apply]
  let f := fun p : Fin (j+3) × Fin (j+2) =>
    ((-1:ℚ)^p.1.val * (-1:ℚ)^p.2.val) • (Finsupp.single (simplexFace (simplexFace σ p.1) p.2) (1 : ℚ))
  suffices h : ∑ p, f p = 0 by rw [Fintype.sum_prod_type] at h; exact h
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,k⟩ _
    simp only [f,face_pair,sign_pair,neg_smul, add_neg_cancel]
  · rintro ⟨i,k⟩ _ _ he
    exact Fin.succAbove_ne i k (congrArg Prod.fst he)
  · rintro ⟨i,k⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  · intro p _; exact Finset.mem_univ _


lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _


lemma cap_zero
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c)
    (hα : ∀ b, ChainIn A b → α b = 0) :
    C₀ p t d α c = 0 := by
  rw [← atom_decomp c,map_sum]
  apply Finset.sum_eq_zero
  intro s h
  rw [map_smul,hc,hα _ (single_in _ ?_),zero_smul,smul_zero]
  rw [hf]
  exact fun x => hs s (Finsupp.mem_support_iff.mp h) _

lemma cap_cycle
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (α : Chain 2 E →ₗ[ℚ] ℚ) {A : Set E}
    (hα : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {c : Chain (t+2) E} (hs : ChainIn A c) (z : IsCycle c) :
    IsCycle (C₀ 2 t rfl α c) := by
  cases t with
  | zero => trivial
  | succ t =>
    change boundary t _ = 0
    have e := cap_boundary hf hb hc (show t+2=t+2 from rfl) α c
    change boundary (t+2) c = 0 at z
    rw [z,map_zero,cap_zero hf hc _ _ hs hα, zero_add] at e
    simpa using e.symm

lemma cap_coboundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (β : Chain 1 E →ₗ[ℚ] ℚ) {c : Chain (t+2) E} (z : IsCycle c) :
    boundary t (C₀ 1 (t+1) rfl β c) =
      C₀ 2 t rfl (β.comp (boundary 1)) c := by
  have e := cap_boundary hf hb hc (show t+1=t+1 from rfl) β c
  change boundary (t+1) c = 0 at z
  rw [z,map_zero,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

/-- Cancellation of the twelve oriented facets in the triangular prism. -/
lemma prism_facets (v : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℚ)
    (h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0) :
    v id (fun _ => 1) - v id (fun _ => 0) =
      ∑ i : Fin 3, (-1:ℚ)^i.val *
        (v (i.succAbove ∘ ![0,0,1]) ![0,1,1] - v (i.succAbove ∘ ![0,1,1]) ![0,0,1]) := by
  have h0 := h ![0,0,1,2] ![0,1,1,1]
  have h1 := h ![0,1,1,2] ![0,0,1,1]
  have h2 := h ![0,1,2,2] ![0,0,0,1]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_four] at h0 h1 h2
  let w (a b c : Fin 3) (x y z : Fin 2) := v ![a,b,c] ![x,y,z]
  have expand (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) :
      v f u = w (f 0) (f 1) (f 2) (u 0) (u 1) (u 2) := by
    unfold w
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  simp only [expand] at h0 h1 h2 ⊢
  norm_num at h0 h1 h2 ⊢
  linarith!

/-- Pullbacks of a 2-cocycle by maps homotopic just on D differ there by a
coboundary. No continuity of the homotopy over the exceptional set is assumed. -/
lemma local_prism {D : Set E} {P : Set G} (F J : C(E,G))
    (K : C((↥D) × ℝ, G)) (hk : ∀ x t, K (x,t) ∈ P)
    (h0 : ∀ x, K (x,0) = F x.val) (h1 : ∀ x, K (x,1) = J x.val)
    (α : Chain 2 G →ₗ[ℚ] ℚ) (hα : ∀ b, ChainIn P b → α (boundary 2 b) = 0) :
    ∃ β : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E, (∀ x, s x ∈ D) →
      α (Finsupp.single (J.comp s) 1) - α (Finsupp.single (F.comp s) 1) =
        β (boundary 1 (Finsupp.single s 1)) := by
  classical
  let T : ∀ {r k : ℕ} (s : Simplex r E), (∀ x, s x ∈ D) →
      (Fin (k+1) → Fin (r+1)) → (Fin (k+1) → Fin 2) → Simplex k G :=
    fun {r k} s hs f u =>
      ⟨fun y => K (⟨s (_root_.stdSimplex.map f y), hs _⟩, (_root_.stdSimplex.map u y).val 1),
        K.continuous.comp (((s.continuous.comp (_root_.stdSimplex.continuous_map f)).subtype_mk _).prodMk
          ((continuous_apply 1).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map u))))⟩
  let val := fun (s : Simplex 1 E) => if hs : ∀ x, s x ∈ D then
      α (Finsupp.single (T s hs ![0,0,1] ![0,1,1]) 1) -
        α (Finsupp.single (T s hs ![0,1,1] ![0,0,1]) 1)
    else 0
  refine ⟨Finsupp.linearCombination ℚ val, ?_⟩
  intro s hs
  let v := fun (f : Fin 3 → Fin 3) (u : Fin 3 → Fin 2) =>
    α (Finsupp.single (T s hs f u) 1)
  have h : ∀ (f : Fin 4 → Fin 3) (u : Fin 4 → Fin 2),
      ∑ i : Fin 4, (-1:ℚ)^i.val * v (f ∘ i.succAbove) (u ∘ i.succAbove) = 0 := by
    intro f u
    have e := hα _ (single_in (T s hs f u) (fun x => hk _ _))
    rw [boundary_atom,map_sum] at e
    rw [← e]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    have hface : simplexFace (T s hs f u) i =
        T s hs (f ∘ i.succAbove) (u ∘ i.succAbove) := by
      apply ContinuousMap.ext
      intro x
      simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
    rw [hface]
  have top : T s hs id (fun _ => 1) = J.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (1 : Fin 2)) x).val 1 = 1 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,_root_.stdSimplex.sum_eq_one]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h1]
  have bot : T s hs id (fun _ => 0) = F.comp s := by
    apply ContinuousMap.ext
    intro x
    have e : (_root_.stdSimplex.map (fun _ : Fin 3 => (0 : Fin 2)) x).val 1 = 0 := by
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply]
    simp only [T,ContinuousMap.coe_mk,ContinuousMap.comp_apply,_root_.stdSimplex.map_id_apply,e,h0]
  rw [← top,← bot,boundary_atom,map_sum]
  refine (prism_facets v h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hi : ∀ x, simplexFace s i x ∈ D := fun x => hs _
  have ef (f : Fin 3 → Fin 2) (u : Fin 3 → Fin 2) :
      T (simplexFace s i) hi f u = T s hs (i.succAbove ∘ f) u := by
    apply ContinuousMap.ext
    intro x
    simp only [T,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  rw [map_smul,Finsupp.linearCombination_single,one_smul,smul_eq_mul]
  simp only [val,dif_pos hi,ef,v]


theorem project_scale (z : Fin (n+1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    projPt (fun i ↦ c * z i) = projPt z :=
  SegreTools.Projective.projPt_smul z hc

lemma projector_continuous {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul (continuous_apply i).star)).continuousAt
    (normSum_ne_zero' hz)

/-- A linear projection is homotopic to inclusion off its center. Work in
the projector model. A nonzero column provides a local continuous lift. -/
lemma projection_path {D : Set E} (F J : C(E,HSpace n))
    (R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ)) (hR : ∀ z, R (R z) = R z)
    (h : ∀ x ∈ D, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = F x ∧
      R z ≠ 0 ∧ projPt (R z) = J x) :
    ∃ K : C((↥D) × ℝ, HSpace n), (∀ x a, K (x,a) ∈
      {x : HSpace n | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}) ∧
      (∀ x, K (x,0) = F x.val) ∧ ∀ x, K (x,1) = J x.val := by
  classical
  choose z hz hf hn hj using fun x : D => h x.val x.property
  let L := fun (t : ℝ) (w : Fin (n+1) → ℂ) => (1-(t:ℂ)) • w + (t:ℂ) • R w
  have Lne (x : D) (t : ℝ) : L t (z x) ≠ 0 := by
    intro he
    have he' := congrArg R he
    simp only [L,map_add,map_smul,hR,map_zero,← add_smul,sub_add_cancel,one_smul] at he'
    exact hn x he'
  let H := fun y : (↥D) × ℝ => projPt (L y.2 (z y.1))
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨i,hi⟩ : ∃ i, z y.1 i ≠ 0 := by
      by_contra! he
      exact hz y.1 (funext he)
    let col := fun w : (↥D) × ℝ => fun j => F w.1.val (j,i)
    have hc : Continuous col := continuous_pi fun j =>
      (continuous_apply (j,i)).comp (F.continuous.comp (continuous_subtype_val.comp continuous_fst))
    let a := fun x : D => star (z x i) / (∑ j, z x j * star (z x j))
    have eq (w : (↥D) × ℝ) : col w = a w.1 • z w.1 := by
      funext j
      simp only [col,← hf,projPt,a,Pi.smul_apply,smul_eq_mul]
      ring
    have nc : col y ≠ 0 := by
      rw [eq]
      exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' (hz _))) (hz _)
    have fit (w : (↥D) × ℝ) (hw : col w ≠ 0) :
        L w.2 (col w) = a w.1 • L w.2 (z w.1) ∧ a w.1 ≠ 0 := by
      rw [eq] at hw ⊢
      refine ⟨?_,left_ne_zero_of_smul hw⟩
      simp only [L,map_smul,smul_add]
      rw [smul_comm (1-(w.2:ℂ)) (a w.1),smul_comm (w.2:ℂ) (a w.1)]
    have nl : L y.2 (col y) ≠ 0 := by
      rw [(fit y nc).1]
      exact smul_ne_zero (fit y nc).2 (Lne _ _)
    have cl : Continuous (fun w : (↥D) × ℝ => L w.2 (col w)) := by
      have ct : Continuous (fun w : (↥D) × ℝ => (w.2:ℂ)) :=
        Complex.continuous_ofReal.comp continuous_snd
      exact ((continuous_const.sub ct).smul hc).add (ct.smul (R.continuous_of_finiteDimensional.comp hc))
    apply ((projector_continuous nl).comp (f := fun w : (↥D) × ℝ => L w.2 (col w)) cl.continuousAt).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne nc] with w hw
    exact (congrArg projPt (fit w hw).1 |>.trans (project_scale _ (fit w hw).2)).symm
  refine ⟨⟨H,hH⟩,fun x t => ⟨_,Lne x t,rfl⟩,?_,?_⟩
  · intro x
    simpa [H,L] using hf x
  · intro x
    simpa [H,L] using hj x


/-- The pullback to a point may be nonzero as a cochain on unnormalized
singular chains. The constant 1-cochain corrects that term. -/
lemma constant_primitive (x : E) (α : Chain 2 E →ₗ[ℚ] ℚ) :
    ∃ K : Chain 1 E →ₗ[ℚ] ℚ, ∀ s : Simplex 2 E,
      K (boundary 1 (Finsupp.single s 1)) =
        α (Finsupp.single ((ContinuousMap.const E x).comp s) 1) := by
  let a := α (Finsupp.single (ContinuousMap.const (BarySimplex 2) x) 1)
  let K := Finsupp.linearCombination ℚ (fun _ : Simplex 1 E => a)
  refine ⟨K,fun s => ?_⟩
  change K (boundary 1 (Finsupp.single s 1)) = a
  rw [boundary_atom,map_sum]
  simp [K,Fin.sum_univ_succ,Finsupp.linearCombination_single]

lemma open_affine (l : Fin (n+1) → ℂ) :
    IsOpen {x : HSpace n | ∃ i, ∑ j, l j * x (j,i) ≠ 0} := by
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_ne_fun
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply (j,i)))
    continuous_const

lemma affine_coord (l z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (∑ j, l j * projPt z (j,i)) =
      ((∑ j, l j * z j) * star (z i)) / (∑ j, z j * star (z j)) := by
  simp only [projPt,Finset.sum_mul,Finset.sum_div,mul_div_assoc',mul_assoc]

lemma affine_iff (l z : Fin (n+1) → ℂ) (hz : z ≠ 0) :
    (∃ i, ∑ j, l j * projPt z (j,i) ≠ 0) ↔ (∑ j, l j * z j) ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact hi (by rw [affine_coord,h,zero_mul,zero_div])
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    refine ⟨i,?_⟩
    rw [affine_coord]
    exact div_ne_zero (mul_ne_zero h (star_ne_zero.mpr hi)) (normSum_ne_zero' hz)

/-- Contract the affine complement in projective space itself. A linear
form identically zero is permitted and gives an empty complement. -/
lemma chart_primitive (l : Fin (n+1) → ℂ) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b →
      α (boundary 2 b) = 0) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ x, ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s x ∧ (∑ j, l j * z j) ≠ 0) →
      α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) := by
  let D := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ (∑ j, l j * z j) ≠ 0}
  rcases D.eq_empty_or_nonempty with he | ⟨_,u,_,_,hu⟩
  · refine ⟨0,fun s hs => ?_⟩
    have ht : s (_root_.stdSimplex.vertex 0) ∈ D := hs _
    rw [he] at ht
    exact ht.elim
  let A : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ := ∑ j, l j • LinearMap.proj j
  have eA (z) : A z = ∑ j, l j * z j := by
    simp [A,LinearMap.sum_apply]
  have au : A u ≠ 0 := by rwa [eA]
  have un : u ≠ 0 := fun h => au (by rw [h,map_zero])
  let R : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) := ((A u)⁻¹ • A).smulRight u
  have eR (z) : R z = ((A u)⁻¹ * A z) • u := rfl
  have rr (z) : R (R z) = R z := by
    rw [eR (R z),eR z,map_smul,smul_eq_mul]
    congr 1
    field_simp
  let F := ContinuousMap.id (HSpace n)
  let J := ContinuousMap.const (HSpace n) (projPt u)
  obtain ⟨H,hH,h0,h1⟩ := projection_path (D := D) F J R rr (by
    rintro _ ⟨z,hz,rfl,hl⟩
    have hn : (A u)⁻¹ * A z ≠ 0 := mul_ne_zero (inv_ne_zero au) (by rwa [eA])
    refine ⟨z,hz,rfl,?_,?_⟩
    · rw [eR]
      exact smul_ne_zero hn un
    · rw [eR]
      exact project_scale _ hn)
  obtain ⟨β,hβ⟩ := local_prism F J H hH h0 h1 α hα
  obtain ⟨K,hK⟩ := constant_primitive (projPt u) α
  refine ⟨K-β,fun s hs => ?_⟩
  rw [LinearMap.sub_apply,hK,hβ s hs |>.symm]
  exact (sub_sub_cancel _ _).symm
lemma sub_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at ha
    change boundary j b = 0 at hb
    change boundary j _ = 0
    rw [map_sub,ha,hb,sub_zero]

lemma boundary_cycle (c : Chain (j+1) E) : IsCycle (boundary j c) := by
  cases j with
  | zero => trivial
  | succ j => exact boundary_boundary c


/-- Any class carried arbitrarily close to T is carried on T. We separate
using the sum of all chains in T and the boundaries in X. The representative
thus obtained is automatically a cycle. -/
lemma from_neighborhoods (tame : H3) {X T : Set (HSpace n)}
    (hX : SmoothProj n d X) (sub : T ⊆ X) (alg : ProjAlg n T)
    {c : Chain j (HSpace n)} (zc : IsCycle c)
    (near : ∀ V, IsOpen V → T ⊆ V →
      ∃ a : Chain j (HSpace n), ChainIn (X ∩ V) a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a) :
    ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  let W : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ a : Chain j (HSpace n), ChainIn T a ∧
        ∃ b, ChainIn X b ∧ boundary j b = v-a}
      zero_mem' := ⟨0,chainIn_zero' _,0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
      add_mem' := by
        rintro v w ⟨a,ha,b,hb,eb⟩ ⟨u,hu,f,hf,ef⟩
        refine ⟨a+u,chainIn_add ha hu,b+f,chainIn_add hb hf,?_⟩
        rw [map_add,eb,ef]
        abel
      smul_mem' := by
        rintro q v ⟨a,ha,b,hb,eb⟩
        exact ⟨q • a,scale_in q ha,q • b,scale_in q hb,by rw [map_smul,eb,smul_sub]⟩ }
  have hc : c ∈ W := by
    by_contra hn
    obtain ⟨L,nz,hL⟩ := Submodule.exists_le_ker_of_notMem hn
    have closed (b) (hb : ChainIn X b) : L (boundary j b) = 0 :=
      hL ⟨0,chainIn_zero' _,b,hb,(sub_zero _).symm⟩
    have trivial (a) (ha : ChainIn T a) : L a = 0 :=
      hL ⟨a,ha,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
    obtain ⟨V,vo,hV,h⟩ := tame n d X hX T sub alg j L closed trivial
    obtain ⟨a,ha,za,b,hb,eb⟩ := near V vo hV
    have eq := closed b hb
    rw [eb,map_sub,h a ha za,sub_zero] at eq
    exact nz eq
  obtain ⟨a,ha,b,hb,eb⟩ := hc
  refine ⟨a,ha,?_,b,hb,eb⟩
  have eq : c-boundary j b = a := by rw [eb,sub_sub_cancel]
  exact eq ▸ sub_cycles zc (boundary_cycle b)

/-- Cutting commutes with taking homologous representatives. -/
lemma cap_filling
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb' : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {A : Set E} (α : Chain 2 E →ₗ[ℚ] ℚ)
    (closed : ∀ b, ChainIn A b → α (boundary 2 b) = 0)
    {u v : Chain (t+2) E} {b : Chain (t+2+1) E} (hb : ChainIn A b)
    (eb : boundary (t+2) b = u-v) :
    ChainIn A (C₀ 2 (t+1) rfl α b) ∧
      boundary t (C₀ 2 (t+1) rfl α b) = C₀ 2 t rfl α u - C₀ 2 t rfl α v := by
  refine ⟨cap_in hb' hc _ α hb,?_⟩
  have eq := cap_boundary hf hb' hc (show t+2=t+2 from rfl) α b
  rw [eb,map_sub,cap_zero hf hc _ _ hb closed,zero_add] at eq
  simpa using eq.symm



/-- Natural cochain pullback along the second projection. The primitive
is only needed over the affine complement in the parameter line. -/
lemma parameter_primitive {Y : Set (HSpace N)} (P : C(HSpace N,HSpace 1))
    (points : ∀ y ∈ Y, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y)
    (l : Fin 2 → ℂ) (α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ)
    (hα : ∀ c, ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} c → α (boundary 2 c) = 0) :
    let f := (fun s : Simplex 2 (HSpace N) => P.comp s)
    let β := α.comp (Finsupp.lmapDomain ℚ ℚ f)
    (∀ b, ChainIn Y b → β (boundary 2 b) = 0) ∧
    ∃ K : Chain 1 (HSpace N) →ₗ[ℚ] ℚ,
      ∀ s : Simplex 2 (HSpace N), (∀ t, s t ∈ Y) →
      (∀ t, ∃ i, ∑ j, l j * P (s t) (j,i) ≠ 0) →
      β (Finsupp.single s 1) = K (boundary 1 (Finsupp.single s 1)) := by
  intro f β
  constructor
  · intro b ib
    change α (Finsupp.mapDomain (fun s : Simplex 2 (HSpace N) => P.comp s) (boundary 2 b)) = 0
    rw [← push_boundary]
    apply hα
    apply chainIn_mono _ (push_in P ib)
    rintro _ ⟨y,hy,rfl⟩
    exact points y hy
  obtain ⟨K,hK⟩ := chart_primitive l α hα
  refine ⟨K.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex 1 (HSpace N) => P.comp s)),?_⟩
  intro s inside good
  simp only [β,f,LinearMap.comp_apply,Finsupp.lmapDomain_apply,← push_boundary,
    Finsupp.mapDomain_single]
  apply hK
  intro x
  obtain ⟨w,hw,ew⟩ := points _ (inside x)
  have val := good x
  rw [← ew] at val
  exact ⟨w,hw,ew,(affine_iff l w hw).mp val⟩

/-- Cap a cycle on the total space and project the localized cycle.
The homology filling after localization lives in X. -/
lemma slice_cap (small : H2) (tame : H3)
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    {X T : Set (HSpace n)} (hX : SmoothProj n d X) (sub : T ⊆ X)
    (alg : ProjAlg n T)
    {Y : Set (HSpace N)} (F : C(HSpace N,HSpace n)) (P : C(HSpace N,HSpace 1))
    (l : Fin 2 → ℂ)
    (points : ∀ y ∈ Y, F y ∈ X ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y ∧
        ((∑ i, l i * w i) = 0 → F y ∈ T))
    (α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ)
    (hα : ∀ c, ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} c → α (boundary 2 c) = 0)
    {a : Chain (t+2) (HSpace N)} (ha : ChainIn Y a) (za : IsCycle a) :
    let β := α.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex 2 (HSpace N) => P.comp s))
    let c := Finsupp.mapDomain (fun s : Simplex t (HSpace N) => F.comp s) (C₀ 2 t rfl β a)
    ∃ v : Chain t (HSpace n), ChainIn T v ∧ IsCycle v ∧
      ∃ b, ChainIn X b ∧ boundary t b = c-v := by
  intro β c
  have covers : ∀ y ∈ Y, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = P y := by
    intro y hy
    obtain ⟨w,hw,ew,_⟩ := (points y hy).2
    exact ⟨w,hw,ew⟩
  obtain ⟨closed,K,hK⟩ := parameter_primitive P covers l α hα
  have cl : ∀ b, ChainIn Y b → β (boundary 2 b) = 0 := closed
  have zc : IsCycle c := push_cycle F (cap_cycle hf hb hc β cl ha za)
  apply from_neighborhoods tame hX sub alg zc
  intro V vo hv
  let U := P ⁻¹' {x | ∃ i, ∑ j, l j * x (j,i) ≠ 0}
  let W := F ⁻¹' V
  have cover : Y ⊆ U ∪ W := by
    intro y hy
    obtain ⟨_,w,hw,ew,hit⟩ := points y hy
    by_cases zero : (∑ i, l i * w i) = 0
    · exact .inr (hv (hit zero))
    left
    change ∃ i, ∑ j, l j * P y (j,i) ≠ 0
    rw [← ew]
    exact (affine_iff l w hw).mpr zero
  obtain ⟨u,hu,zu,pieces,b,ib,eb⟩ :=
    small _ Y U W ((open_affine l).preimage P.continuous) (vo.preimage F.continuous)
      cover _ a ha za
  let r := C₀ 1 (t+1) rfl K u
  let q := C₀ 2 t rfl β u - boundary t r
  have ir : ChainIn Y r := cap_in hb hc _ _ hu
  have er : boundary t r = C₀ 2 t rfl (K.comp (boundary 1)) u :=
    cap_coboundary hf hb hc K zu
  have iq : ChainIn (Y ∩ W) q := by
    dsimp only [q]
    rw [er]
    refine linear_in (C₀ 2 t rfl β - C₀ 2 t rfl (K.comp (boundary 1))) u ?_
    intro s hs
    rw [LinearMap.sub_apply,hc,hc,LinearMap.comp_apply K (boundary 1),← sub_smul]
    rcases pieces s hs with h | h
    · have good : β (Finsupp.single (fr 2 t rfl s) 1) =
          K (boundary 1 (Finsupp.single (fr 2 t rfl s) 1)) := by
        apply hK
        · rw [hf]
          exact fun x => hu s hs _
        · rw [hf]
          exact fun x => h _
      rw [good,sub_self,zero_smul]
      exact chainIn_zero' _
    · intro z hz
      rw [Finsupp.smul_apply] at hz
      refine single_in _ ?_ z (right_ne_zero_of_smul hz)
      rw [hb]
      exact fun _ => ⟨hu s hs _,h _⟩
  have zq : IsCycle q := sub_cycles (cap_cycle hf hb hc β cl hu zu) (boundary_cycle r)
  obtain ⟨ifill,efill⟩ := cap_filling hf hb hc β cl ib eb
  let g := C₀ 2 (t+1) rfl β b + r
  have ig : ChainIn Y g := chainIn_add ifill ir
  have eg : boundary t g = C₀ 2 t rfl β a - q := by
    dsimp only [g,q]
    rw [map_add,efill]
    abel
  refine ⟨_,chainIn_mono ?_ (push_in F iq),push_cycle F zq,_,
    chainIn_mono ?_ (push_in F ig),?_⟩
  · rintro _ ⟨y,⟨hy,hw⟩,rfl⟩
    exact ⟨(points y hy).1,hw⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (points y hy).1
  · rw [push_boundary,eg,Finsupp.mapDomain_sub]

end Cap

end Route02.Sliced
end
end

-- GeomSub
section
-- Adapted from @scipher888, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee8873138d3129fdfacd600c20a84fe8de539ba0/proofs/wp-hodge-conjecture.R2.H3.R3.H2.lean

-- Credit: @scipher888

/-!
# Proof of `wp-hodge-conjecture.R2.H3.R3.H2` (Hatcher, Algebraic Topology, Prop. 2.21)

Two-set barycentric subdivision for rational singular cycles:
given any topological space `E`, subset `Y ⊆ U ∪ V` with `U, V` open, and any `j`-cycle `a`
supported in `Y`, there exists a `j`-cycle `u` supported in `Y` whose simplices each map
entirely into `U` or entirely into `V`, and a `(j+1)`-chain `b` supported in `Y` with
`boundary j b = a - u`.

Proof outline:
1. Work with formal rational linear combinations of affine simplices `Fin (k + 1) → BarySimplex m`
   (`AffChain k m`), with affine boundary `affBoundary` and cone `affCone`.
2. Define universal barycentric subdivision `subdiv k` and chain homotopy `homotop k` recursively
   on `k`, proving the exact chain-map (`∂ S = S ∂`) and chain-homotopy (`∂ T + T ∂ = id - S`)
   identities via the simplicial cancellation `∂² = 0`.
3. Push `subdiv` and `homotop` to arbitrary topological spaces `E` via `pushChain`, yielding
   natural operators `subdivChain` and `homotopChain` on `Chain k E` that preserve `ChainIn Y`.
4. Prove the `(k / (k + 1))` mesh-diameter contraction in the `ℓ^∞` (`Pi`) metric on `BarySimplex m`
   for each barycentric subdivision step.
5. For a cycle `a` with finite support in `Y ⊆ U ∪ V`, apply the Lebesgue number lemma on the
   compact metric space `BarySimplex j` to each simplex in `a.support`, take a common positive
   Lebesgue number `δ > 0`, pick `r` with `(j / (j + 1))^r < δ`, and set `u = subdivChain^[r] a`
   and `b = ∑ t < r, homotopChain (subdivChain^[t] a)`.
-/

namespace Route02.Barycentrics

open OMA.S_wp_hodge_conjecture SegreTools.Projective Route02.Sliced
open scoped BigOperators

noncomputable section

/-! ### Part 1: Pushforward of singular chains and basic `ChainIn` lemmas -/

private def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

private lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

private lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

private lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

private lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

private lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

private lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Part 2: Affine simplices and affine chains inside `BarySimplex m` -/

private def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

private def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

private lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

private lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

private lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

private lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

private def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).property.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r) = (k : ℝ) + 1 := by
      calc (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r)
          = ∑ _i : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => (v i).property.2
        _ = (k : ℝ) + 1 := by simp
    rw [hsum]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp⟩

private lemma affSimplex_bary {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    affSimplex v (bary w) = bary (fun i => affSimplex v (w i)) := by
  ext r
  simp only [affSimplex_apply, bary]
  calc (∑ j : Fin (l + 1), ((1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j * (v j).val r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / ((k : ℝ) + 1)) * ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), (w i).val j * (v j).val r :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), (w i).val j * (v j).val r := by
        rw [Finset.sum_comm]

/-! ### Part 3: Affine chains, cone operator, and `∂² = 0` -/

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

private lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

private def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

private lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

private lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

private def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

private lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

private def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

private lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
    affBoundary 0 m (affCone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

private lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

private lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

private lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

private def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

private lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

private lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

private lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (p : BarySimplex m) (c : AffChain k m) :
    affMap f (affCone p c) = affCone (f p) (affMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

/-! ### Part 4: Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

private def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

private def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

private lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

private lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (homotop k w) = homotop k (affSimplex f ∘ w)
  | 0, w => by simp [homotop]
  | k + 1, w => by
    rw [homotop, homotop, affMap_affCone, affSimplex_bary]
    congr 1
    rw [map_sub, map_sub, affMap_single, affMap_subdiv, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_homotop f k (w ∘ i.succAbove)]
    rfl

private lemma affBoundary_subdiv :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary k m (subdiv (k + 1) v) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [subdiv, affBoundary_affCone_zero]
    have haug : aug (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove)) = 0 := by
      simp only [subdiv]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
      norm_num
    rw [haug, zero_smul, sub_zero]
  | k + 1, m, v => by
    rw [subdiv, affBoundary_affCone_succ]
    have hzero : affBoundary k m
        (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary k m (((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • subdiv k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_subdiv k m (v ∘ i.succAbove)]
        rfl
      simp_rw [hterm]
      exact double_face_cancel (fun w => subdiv k w) v
    rw [hzero, map_zero, sub_zero]

private lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

private lemma affBoundary_homotop_succ :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary (k + 1) m (homotop (k + 1) v) =
        Finsupp.single v 1 - subdiv (k + 1) v -
          ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have h0 : affBoundary 0 m (Finsupp.single v 1 - subdiv 1 v -
        ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • homotop 0 (v ∘ i.succAbove)) = 0 := by
      simp only [homotop, smul_zero, Finset.sum_const_zero, sub_zero, map_sub,
        affBoundary_single, affBoundary_subdiv, one_smul]
      have heq : (∑ i : Fin 2, Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
          ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [subdiv]
      rw [heq, sub_self]
    rw [h0, map_zero, sub_zero]
  | k + 1, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have hzero : affBoundary (k + 1) m (Finsupp.single v 1 - subdiv (k + 2) v -
        ∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sub, map_sub, affBoundary_single, one_smul, affBoundary_subdiv, map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary (k + 1) m (((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 -
          ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove) -
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • homotop k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_homotop_succ k m (v ∘ i.succAbove), smul_sub, smul_sub]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        double_face_cancel (fun w => homotop k w) v, sub_zero]
      have h1 : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℚ)) =
          ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h1, sub_sub_sub_cancel_right, sub_self]
    rw [hzero, map_zero, sub_zero]

/-! ### Part 5: Subdivision and homotopy operators on singular chains `Chain k E` -/

private def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

private def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

private lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

private lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

private lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (subdivChain (k + 1) c) = subdivChain k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [subdivChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_subdiv, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivChain_single, map_smul, map_smul]
    congr 1
    unfold simplexFace
    rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
        stdVert (k + 1) ∘ i.succAbove := by
      funext a; exact affSimplex_stdVert_apply _ a
    rw [hcomp]

private lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (homotopChain 0 c) = c - subdivChain 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s q =>
    rw [homotopChain_single, subdivChain_single, map_smul, boundary_pushChain,
      ← evalAff_affBoundary, affBoundary_homotop_zero, map_sub, map_sub,
      evalAff_single, pushChain_single, affSimplex_stdVert, ContinuousMap.comp_id,
      smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homotopChain (k + 1) c) + homotopChain k (boundary k c) =
      c - subdivChain (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h := congrArg₂ (· + ·) hx hy
    have hlhs : boundary (k + 1) (homotopChain (k + 1) x) +
        boundary (k + 1) (homotopChain (k + 1) y) +
        (homotopChain k (boundary k x) + homotopChain k (boundary k y)) =
        (boundary (k + 1) (homotopChain (k + 1) x) + homotopChain k (boundary k x)) +
        (boundary (k + 1) (homotopChain (k + 1) y) + homotopChain k (boundary k y)) := by abel
    rw [hlhs, h]
    abel
  | single s q =>
    rw [homotopChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_homotop_succ,
      map_sub, map_sub, map_sub, map_sub, evalAff_single, pushChain_single,
      affSimplex_stdVert, ContinuousMap.comp_id, map_sum, map_sum, subdivChain_single,
      smul_sub, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : (∑ i : Fin (k + 2), homotopChain k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
        ∑ i : Fin (k + 2), pushChain s (evalAff (((-1 : ℚ) ^ i.val) • homotop k (stdVert (k + 1) ∘ i.succAbove))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homotopChain_single, map_smul, map_smul]
      congr 1
      unfold simplexFace
      rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_homotop]
      have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
          stdVert (k + 1) ∘ i.succAbove := by
        funext a; exact affSimplex_stdVert_apply _ a
      rw [hcomp]
    rw [hsum]
    abel

private lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

private lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Part 6: Iterated subdivision and mesh-diameter contraction -/

private lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

private lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

private lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hY : ChainIn Y c) (hc : IsCycle c) :
    ∃ b : Chain (k + 1) E, ChainIn Y b ∧ boundary k b = c - (subdivChain k)^[r] c := by
  refine ⟨∑ t ∈ Finset.range r, homotopChain k ((subdivChain k)^[t] c), ?_, ?_⟩
  · refine chainIn_sum (Finset.range r) _ fun t _ => ?_
    exact chainIn_homotopChain (chainIn_subdivIter t hY)
  · rw [map_sum]
    have hterm : ∀ t ∈ Finset.range r,
        boundary k (homotopChain k ((subdivChain k)^[t] c)) =
          (subdivChain k)^[t] c - (subdivChain k)^[t + 1] c := by
      intro t _
      rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t hc), Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Affine-level iterated subdivision operator `AffChain k m →ₗ[ℚ] AffChain k m`. -/
private def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

private lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

private lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
    subdivChain k (evalAff c) = evalAff (subdivAff k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, subdivChain_single, subdivAff_single, map_smul,
      ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex v ∘ stdVert k = v := by
      funext a; exact affSimplex_stdVert_apply v a
    rw [hcomp]

private lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

private lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Part 7: Metric diameter contraction in `BarySimplex m` -/

private lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
    dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have hx0 : 0 ≤ x.val r := x.property.1 r
  have hy0 : 0 ≤ y.val r := y.property.1 r
  have hx1 : x.val r ≤ 1 := by
    calc x.val r ≤ ∑ i : Fin (m + 1), x.val i :=
          Finset.single_le_sum (fun i _ => x.property.1 i) (Finset.mem_univ r)
      _ = 1 := x.property.2
  have hy1 : y.val r ≤ 1 := by
    calc y.val r ≤ ∑ i : Fin (m + 1), y.val i :=
          Finset.single_le_sum (fun i _ => y.property.1 i) (Finset.mem_univ r)
      _ = 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

private lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq, affSimplex_apply, affSimplex_apply]
  have hdiff : (∑ i : Fin (k + 1), x.val i * (v i).val r) -
      (∑ j : Fin (k + 1), y.val j * (v j).val r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r) := by
    have h1 : (∑ i : Fin (k + 1), x.val i * (v i).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc x.val i * (v i).val r = x.val i * (∑ j : Fin (k + 1), y.val j) * (v i).val r := by
            rw [y.property.2, mul_one]
        _ = (∑ j : Fin (k + 1), x.val i * y.val j) * (v i).val r := by rw [Finset.mul_sum]
        _ = ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin (k + 1), y.val j * (v j).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v j).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc y.val j * (v j).val r = (∑ i : Fin (k + 1), x.val i) * y.val j * (v j).val r := by
            rw [x.property.2, one_mul]
        _ = (∑ i : Fin (k + 1), x.val i * y.val j) * (v j).val r := by rw [Finset.sum_mul]
        _ = ∑ i : Fin (k + 1), x.val i * y.val j * (v j).val r := Finset.sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (x.property.1 i) (y.property.1 j))]
        have hcoord : |(v i).val r - (v j).val r| ≤ D := by
          have := dist_le_pi_dist (v i).val (v j).val r
          rw [Real.dist_eq] at this
          exact this.trans (hv i j)
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = D := by
        have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D) =
            (∑ i : Fin (k + 1), x.val i) * (∑ j : Fin (k + 1), y.val j) * D := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this, x.property.2, y.property.2, one_mul, one_mul]

private lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq]
  change |(1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r| ≤ _
  have hdiff : (1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r =
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_va : (∑ i : Fin (k + 1), (v a).val r) = ((k : ℝ) + 1) * (v a).val r := by
      simp
    have herase : (∑ i : Fin (k + 1), ((v i).val r - (v a).val r)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum_va]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hcard : (Finset.univ.erase a).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  calc (1 / ((k : ℝ) + 1)) * |∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r)|
      ≤ (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, |(v i).val r - (v a).val r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have := dist_le_pi_dist (v i).val (v a).val r
        rw [Real.dist_eq] at this
        exact this.trans (hv i a)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring

private lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (t : BarySimplex k) :
    dist (bary v) (affSimplex v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq, affSimplex_apply]
  have hdiff : (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r =
      ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
    calc (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r
        = (∑ i : Fin (k + 1), t.val i) * (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [t.property.2, one_mul]
      _ = (∑ i : Fin (k + 1), t.val i * (bary v).val r) - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r)|
      ≤ ∑ i : Fin (k + 1), |t.val i * ((bary v).val r - (v i).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), t.val i * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
        have hcoord : |(bary v).val r - (v i).val r| ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
          have := dist_le_pi_dist (bary v).val (v i).val r
          rw [Real.dist_eq] at this
          exact this.trans (dist_bary_vertex_le hD v hv i)
        exact mul_le_mul_of_nonneg_left hcoord (t.property.1 i)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [← Finset.sum_mul, t.property.2, one_mul]

private lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
    {w : Fin (k + 2) → BarySimplex m} (hw : affCone p c w ≠ 0) :
    ∃ w' : Fin (k + 1) → BarySimplex m, c w' ≠ 0 ∧ w = Fin.cons p w' := by
  have hsum : affCone p c = ∑ w' ∈ c.support, Finsupp.single (Fin.cons p w') (c w') := by
    rw [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => by simp
  rw [hsum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w', hw'mem, hw'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨w', Finsupp.mem_support_iff.mp hw'mem, ?_⟩
  by_contra hne
  exact hw'ne (Finsupp.single_eq_of_ne hne)

private lemma subdiv_support_diam :
    ∀ (k m : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (v : Fin (k + 1) → BarySimplex m),
        (∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D) →
        ∀ w : Fin (k + 1) → BarySimplex m, subdiv k v w ≠ 0 →
          (∀ c : Fin (k + 1), ∃ t : BarySimplex k, w c = affSimplex v t) ∧
          (∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, m, D, hD, v, _, w, hw => by
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun c => ⟨stdVert 0 c, (affSimplex_stdVert_apply w c).symm⟩, fun a b => ?_⟩
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | k + 1, m, D, hD, v, hv, w, hw => by
    simp only [subdiv] at hw
    obtain ⟨w', hw'ne, rfl⟩ := support_affCone_mem (bary v) _ hw
    rw [Finsupp.finsetSum_apply] at hw'ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'ne
    have hsub_ne : subdiv k (v ∘ i.succAbove) w' ≠ 0 := by
      intro h0; exact hi (by simp [h0])
    have hv_i : ∀ a b : Fin (k + 1), dist ((v ∘ i.succAbove) a) ((v ∘ i.succAbove) b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := subdiv_support_diam k m hD (v ∘ i.succAbove) hv_i w' hsub_ne
    have hconv_v : ∀ c : Fin (k + 1), ∃ t : BarySimplex (k + 1), w' c = affSimplex v t := by
      intro c
      obtain ⟨t', ht'⟩ := hconv' c
      refine ⟨affSimplex (stdVert (k + 1) ∘ i.succAbove) t', ?_⟩
      rw [ht']
      have hface := simplexFace_affSimplex v i
      unfold simplexFace at hface
      rw [stdSimplex_map_eq_affSimplex] at hface
      exact (congrArg (fun (f : Simplex k (BarySimplex m)) => f t') hface).symm
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · cases c using Fin.cases with
      | zero =>
        refine ⟨bary (stdVert (k + 1)), ?_⟩
        rw [Fin.cons_zero, affSimplex_bary]
        congr 1
        funext j; exact (affSimplex_stdVert_apply v j).symm
      | succ c' =>
        rw [Fin.cons_succ]
        exact hconv_v c'
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp; positivity
        | succ b' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨t, ht⟩ := hconv_v b'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
          obtain ⟨t, ht⟩ := hconv_v a'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
        | succ b' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hratio hD)

private lemma subdivAffIter_diam (k : ℕ) :
    ∀ r : ℕ, ∀ w : Fin (k + 1) → BarySimplex k,
      ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))) w ≠ 0 →
        ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro w hw a b
    have heq : w = stdVert k := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    simpa using dist_le_one_barySimplex (stdVert k a) (stdVert k b)
  | succ r ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))
    have hsum : subdivAff k k c = ∑ v ∈ c.support, c v • subdiv k v := by
      rw [subdivAff, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum, Finsupp.finsetSum_apply] at hw
    obtain ⟨v, hvmem, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsub_ne : subdiv k v w ≠ 0 := by
      intro h0; exact hvne (by simp [h0])
    have hv_diam := ih v (Finsupp.mem_support_iff.mp hvmem)
    have hD0 : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by positivity
    have hstep := (subdiv_support_diam k k hD0 v hv_diam w hsub_ne).2 a b
    simpa [pow_succ'] using hstep

/-! ### Part 8: Compactness of `BarySimplex j` and Lebesgue number lemma -/

private lemma isCompact_barySimplex (j : ℕ) :
    IsCompact (Set.univ : Set (BarySimplex j)) := by
  have hsub : _root_.stdSimplex ℝ (Fin (j + 1)) ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (j + 1))) := by
    have heq : _root_.stdSimplex ℝ (Fin (j + 1)) =
        (⋂ i : Fin (j + 1), {x : Fin (j + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (j + 1) → ℝ | ∑ i : Fin (j + 1), x i = 1} := by
      ext x; simp [_root_.stdSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Fin (j + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset hclosed hsub)
  exact isCompact_univ

private lemma exists_lebesgue_two_open {E : Type} [TopologicalSpace E]
    {Y U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hYUV : Y ⊆ U ∪ V)
    {j : ℕ} (s : Simplex j E) (hsY : ∀ x, s x ∈ Y) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (w : Fin (j + 1) → BarySimplex j),
        (∀ a b : Fin (j + 1), dist (w a) (w b) < δ) →
        (∀ x : BarySimplex j, s (affSimplex w x) ∈ U) ∨
        (∀ x : BarySimplex j, s (affSimplex w x) ∈ V) := by
  let cov : Bool → Set (BarySimplex j) := fun b => if b then s ⁻¹' U else s ⁻¹' V
  have hopen : ∀ b : Bool, IsOpen (cov b) := by
    intro b; cases b <;> simp [cov]
    · exact hV.preimage s.continuous
    · exact hU.preimage s.continuous
  have hcover : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ b : Bool, cov b := by
    intro x _
    rcases hYUV (hsY x) with hxU | hxV
    · exact Set.mem_iUnion.mpr ⟨true, hxU⟩
    · exact Set.mem_iUnion.mpr ⟨false, hxV⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma
    (isCompact_barySimplex j) hopen hcover
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  let x₀ : BarySimplex j := affSimplex w (stdVert j 0)
  obtain ⟨b, hb⟩ := hδ x₀ (Set.mem_univ x₀)
  have hball : ∀ x : BarySimplex j, dist x₀ (affSimplex w x) < δ := by
    intro x
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
    have hD_lt : D < δ := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hw p.1 p.2
    have hD_nonneg : 0 ≤ D := le_trans dist_nonneg
      (Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ ((0 : Fin (j + 1)), (0 : Fin (j + 1)))))
    have hv : ∀ a c : Fin (j + 1), dist (w a) (w c) ≤ D := fun a c =>
      Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ (a, c))
    exact lt_of_le_of_lt (dist_affSimplex_le hD_nonneg w hv (stdVert j 0) x) hD_lt
  cases b
  · right
    intro x
    exact hb (hball x)
  · left
    intro x
    exact hb (hball x)

/-! ### Main theorem -/

private lemma main_proof : Route02.Sliced.H2 := by
  intro E _ Y U V hU hV hYUV j a haY haCyc
  classical
  -- Obtain a positive Lebesgue number δ for each simplex in `a.support`
  have hex : ∀ s ∈ a.support,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (w : Fin (j + 1) → BarySimplex j),
          (∀ p q : Fin (j + 1), dist (w p) (w q) < δ) →
          (∀ x : BarySimplex j, s (affSimplex w x) ∈ U) ∨
          (∀ x : BarySimplex j, s (affSimplex w x) ∈ V) := fun s hs =>
    exists_lebesgue_two_open hU hV hYUV s (haY s (Finsupp.mem_support_iff.mp hs))
  choose δf hδpos hδsmall using hex
  -- Uniform positive lower bound δ across the finite support of `a`
  let δ : ℝ :=
    if hne : a.support.Nonempty then
      a.support.attach.inf' (Finset.attach_nonempty_iff.mpr hne) (fun s => δf s.1 s.2)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro s _
      exact hδpos s.1 s.2
    · exact one_pos
  have hδ_le : ∀ (s : Simplex j E) (hs : s ∈ a.support), δ ≤ δf s hs := by
    intro s hs
    have hne : a.support.Nonempty := ⟨s, hs⟩
    dsimp only [δ]
    rw [dif_pos hne]
    exact Finset.inf'_le (f := fun x : {x // x ∈ a.support} => δf x.1 x.2) (Finset.mem_attach _ ⟨s, hs⟩)
  -- Choose iteration count r with `(j / (j + 1))^r < δ`
  have hq_nonneg : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hq_lt_one : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have htend : Filter.Tendsto (fun r : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend δ hδ_pos)
  have hpow_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ r < δ := by
    have h := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nonneg r)] at h
    exact h
  -- Set u = subdivChain^[r] a and extract b from telescoping homotopy
  refine ⟨(subdivChain j)^[r] a, chainIn_subdivIter r haY, isCycle_subdivIter r haCyc, ?_,
    exists_homotopy_subdivIter r haY haCyc⟩
  -- Verify every simplex in the support of `u` maps into U or into V
  intro σ hσ
  have ha_eq : a = ∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    have hlin : ∀ m : ℕ, ∀ (f : Simplex j E → Chain j E),
        (subdivChain j)^[m] (∑ s ∈ a.support, a s • f s) =
          ∑ s ∈ a.support, a s • (subdivChain j)^[m] (f s) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [map_smul, Function.iterate_succ_apply']
    conv_lhs => rw [ha_eq]
    exact hlin r (fun s => Finsupp.single s (1 : ℚ))
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0; exact hsne (by simp [h0])
  rw [subdivIter_single] at hiter_ne
  set c := (subdivAff j j)^[r] (Finsupp.single (stdVert j) (1 : ℚ))
  have hpush_eq : pushChain s (evalAff c) =
      ∑ w ∈ c.support, Finsupp.single (s.comp (affSimplex w)) (c w) := by
    have heval : evalAff c = ∑ w ∈ c.support, Finsupp.single (affSimplex w) (c w) := by
      rw [evalAff, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun w _ => pushChain_single s (affSimplex w) (c w)
  rw [hpush_eq, Finsupp.finsetSum_apply] at hiter_ne
  obtain ⟨w, hwmem, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hiter_ne
  have hσ_eq : σ = s.comp (affSimplex w) := by
    by_contra hne
    exact hwne (Finsupp.single_eq_of_ne hne)
  subst hσ_eq
  have hw_diam : ∀ p q : Fin (j + 1), dist (w p) (w q) < δf s hs := fun p q =>
    lt_of_le_of_lt (subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem) p q)
      (lt_of_lt_of_le hpow_lt (hδ_le s hs))
  exact hδsmall s hs w hw_diam

end

end Route02.Barycentrics

theorem Route02.subdivide : Route02.Sliced.H2 :=
  Route02.Barycentrics.main_proof
end

-- GeomNear
section
-- Adapted from @William7743, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee8873138d3129fdfacd600c20a84fe8de539ba0/proofs/wp-hodge-conjecture.R2.H3.R3.H3.lean

/-!
# Vanishing on cycles in a neighbourhood of a projective support

Step wp-hodge-conjecture.R2.H3.R3.H3. Credit: @William7743. Original statement by @Hennyrick.

The two registered hypotheses wp-hodge-conjecture.R1.H3.R1.H1.R1.H3
and wp-hodge-conjecture.R2.H3.R3.H3 are identical. The same proof is
used independently on the two branches.

The key point is to retract an open neighbourhood even when the
projective support is singular. This proof first derives a real polynomial
gradient inequality. It uses it to control a continuous iteration and then
writes the projective locus in real polynomial coordinates. Finally the
chain argument uses a local homotopy with its entire prism inside X.
The same open neighbourhood in projective_near works in every degree
and the ambient set can itself be singular.

The compactness and cone calculations adapt the following proofs.
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
The square-zero lift adapts
https://github.com/William7743/open-math-agents/blob/76a27a3fd1b934b4a3dabf73f756a68946ffb3df/proofs/wp-hodge-conjecture.R2.H3.R1.H1.R1.H2.lean
-/

/-!
# A real polynomial gradient inequality on compact sets

By @William7743 for the Hodge neighbourhood and chain steps at LeftToSolve.

The result is a version of the classical Łojasiewicz gradient inequality.
Compare D'Acunto and Kurdyka, Effective Łojasiewicz gradient inequality
for polynomials. No claim of an effective exponent is made here.

The proof uses an algebraic perturbation at fixed parameter, a logarithmic
derivation on the field of real germs, and an exponential barrier on
plane curves. The square-zero lift is adapted from the same author's
proof of wp-hodge-conjecture.R2.H3.R1.H1.R1.H2. No smoothness of the
real zero locus is required.
-/

/-!
Polynomial neighbourhoods, part 1. Elimination above one transcendental
parameter by cancelling leading terms. Avoid any algebraic exceptional
condition which does not hold at the generic point of the chosen curve.
-/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

section Division
variable {S : Type} [CommRing S] [IsDomain S]

def Least (I : Ideal (Polynomial S)) (Q : Polynomial S) : Prop :=
  Q ∈ I ∧ Q ≠ 0 ∧ ∀ P ∈ I, P ≠ 0 → Q.natDegree ≤ P.natDegree

omit [IsDomain S] in
lemma choose_least (I : Ideal (Polynomial S)) (hI : ∃ P ∈ I, P ≠ 0) :
    ∃ Q, Least I Q := by
  classical
  have h : ∃ n : ℕ, ∃ P ∈ I, P ≠ 0 ∧ P.natDegree = n := by
    obtain ⟨P,hp,np⟩ := hI
    exact ⟨_,P,hp,np,rfl⟩
  obtain ⟨q,hq,nq,e⟩ := Nat.find_spec h
  refine ⟨q,hq,nq,?_⟩
  intro p hp np
  rw [e]
  exact Nat.find_min' h ⟨p,hp,np,rfl⟩

lemma clear_divides {I : Ideal (Polynomial S)} (Q : Polynomial S) (hQ : Least I Q)
    (P : Polynomial S) (hP : P ∈ I) :
    ∃ a : S, a ≠ 0 ∧ Q ∣ C a * P := by
  classical
  induction P using WellFounded.induction (measure (fun f : Polynomial S => f.natDegree)).wf with
  | h P ih =>
    by_cases np : P = 0
    · exact ⟨1,one_ne_zero,by simp [np]⟩
    obtain ⟨inQ,nq,mini⟩ := hQ
    have le := mini P hP np
    let z := C P.leadingCoeff * X^(P.natDegree-Q.natDegree)
    let r := C Q.leadingCoeff * P - z * Q
    have lcq := leadingCoeff_ne_zero.mpr nq
    have lcp := leadingCoeff_ne_zero.mpr np
    have nz : z ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcp) (pow_ne_zero _ X_ne_zero)
    have left : C Q.leadingCoeff * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcq) np
    have deg : (C Q.leadingCoeff * P).degree = (z * Q).degree := by
      rw [degree_eq_natDegree left,degree_eq_natDegree (mul_ne_zero nz nq),
        natDegree_C_mul lcq,natDegree_mul nz nq]
      unfold z
      rw [natDegree_C_mul lcp,natDegree_X_pow,Nat.sub_add_cancel le]
    have top : (C Q.leadingCoeff * P).leadingCoeff = (z*Q).leadingCoeff := by
      simp only [z,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
      exact mul_comm _ _
    have left_r : r ∈ I :=
      I.sub_mem (I.mul_mem_left _ hP) (I.mul_mem_left _ inQ)
    have dr : ∃ b : S, b ≠ 0 ∧ Q ∣ C b * r := by
      by_cases nr : r = 0
      · exact ⟨1,one_ne_zero,by simp [nr]⟩
      have lt : r.natDegree < (C Q.leadingCoeff * P).natDegree :=
        natDegree_lt_natDegree nr (degree_sub_lt_left deg left top)
      rw [natDegree_C_mul lcq] at lt
      exact ih r lt left_r
    obtain ⟨b,nb,hb⟩ := dr
    refine ⟨b*Q.leadingCoeff,mul_ne_zero nb lcq,?_⟩
    rw [map_mul,mul_assoc,show C Q.leadingCoeff * P = r + z * Q from (sub_add_cancel _ _).symm,
      mul_add]
    exact dvd_add hb (dvd_mul_of_dvd_right (dvd_mul_left Q z) _)

section
variable {L : Type} [Field L] (u : Polynomial S →+* L)

/-- Multiplying by a coefficient does not change vanishing at the
generic point. An auxiliary polynomial nonzero there separates all
fibres away from finitely many parameter values. -/
lemma exclude {P : Polynomial S} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : S, a ≠ 0 → u (C a) ≠ 0)
    (B : Polynomial S) (hb : u B ≠ 0) :
    ∃ c : S, c ≠ 0 ∧ C c ∈ Ideal.span ({P,B} : Set (Polynomial S)) := by
  let I := Ideal.span ({P,B} : Set (Polynomial S))
  have ip : P ∈ I := Ideal.subset_span (by simp)
  have ib : B ∈ I := Ideal.subset_span (by simp)
  obtain ⟨Q,hQ⟩ := choose_least I ⟨P,ip,hP.2.1⟩
  obtain ⟨a,na,hb'⟩ := clear_divides Q hQ B ib
  have nq : u Q ≠ 0 := by
    intro bad
    obtain ⟨w,hw⟩ := hb'
    have h := congrArg u hw
    rw [map_mul,map_mul,bad,zero_mul] at h
    exact mul_ne_zero (base _ na) hb h
  obtain ⟨b,nb,w,eq⟩ := clear_divides Q hQ P ip
  have nw : w ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at eq
    exact mul_ne_zero (C_ne_zero.mpr nb) hP.2.1 eq
  have uw : u w = 0 := by
    have e := congrArg u eq
    rw [map_mul,map_mul,show u P = 0 from hP.1,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left nq
  have low := hP.2.2 w uw nw
  have hd := congrArg Polynomial.natDegree eq
  rw [natDegree_C_mul nb,natDegree_mul hQ.2.1 nw] at hd
  have zero : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0,?_,?_⟩
  · intro h
    exact hQ.2.1 (by rw [eq_C_of_natDegree_eq_zero zero,h,map_zero])
  · rw [← eq_C_of_natDegree_eq_zero zero]
    exact hQ.1
end
end Division

abbrev Bi := Polynomial (Polynomial ℝ)

def atPair (s y : ℝ) : Bi →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom s) y

lemma away_zero {q : Polynomial ℝ} (nq : q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q.eval s ≠ 0 := by
  have le : 𝓝[>] (0:ℝ) ≤ Filter.cofinite :=
    (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => (ne_of_gt h))).trans
      (nhdsNE_le_cofinite _)
  exact (Polynomial.eventually_cofinite_not_isRoot nq).filter_mono le

lemma away {L : Type} [Field L] (u : Bi →+* L) {P : Bi} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) (B : Bi) (hb : u B ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 → atPair s y B ≠ 0 := by
  obtain ⟨c,nc,hc⟩ := exclude u hP base B hb
  filter_upwards [away_zero nc] with s hs
  intro y hp hy
  have sub : Ideal.span ({P,B} : Set Bi) ≤ RingHom.ker (atPair s y) := by
    apply Ideal.span_le.mpr
    rintro q (rfl | h)
    · exact hp
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hy
  apply hs
  have h : atPair s y (C c) = 0 := sub hc
  simpa [atPair] using h

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def dParam (P : Bi) : Bi :=
  Bivariate.swap (derivative (Bivariate.swap P))

def D (P : Bi) : Bi := -(C X * dParam P)

def excess (P : Bi) (k : ℝ) : Bi :=
  (C (C k) * D P - derivative P) * derivative P

def value (P : Bi) (p : Plane) := atPair p.1 p.2 P

@[simp] lemma atPair_C (x y : ℝ) (a : Polynomial ℝ) : atPair x y (C a) = a.eval x := by
  simp [atPair]

@[simp] lemma atPair_X (x y : ℝ) : atPair x y X = y := by simp [atPair]

lemma atPair_swap (x y : ℝ) (P : Bi) :
    atPair x y (Bivariate.swap P) = atPair y x P := by
  change eval₂ (evalRingHom x) y _ = eval₂ (evalRingHom y) x _
  rw [eval₂_evalRingHom,eval₂_evalRingHom,← coe_aevalAeval_eq_evalEval,
    ← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap]

lemma dParam_C (a : Polynomial ℝ) : dParam (C a) = C (derivative a) := by
  simp only [dParam,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]

lemma dParam_add (P Q : Bi) : dParam (P+Q) = dParam P + dParam Q := by
  simp only [dParam,map_add]

lemma dParam_mul_X (P : Bi) : dParam (P*X) = dParam P * X := by
  simp only [dParam,map_mul,derivative_mul,Bivariate.swap_Y,derivative_C,mul_zero,
    add_zero,Bivariate.swap_X]

lemma smooth_value (P : Bi) : ContDiff ℝ 1 (value P) := by
  unfold value
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [atPair_C]
    exact (a.contDiff_aeval (𝕜 := ℝ) 1).comp contDiff_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X]
    simpa only [map_mul] using ih.mul (contDiff_snd (𝕜 := ℝ) (n := 1) (E := ℝ) (F := ℝ))

lemma deriv_y (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair s r P) (atPair s y (derivative P)) y := by
  have h := (P.map (evalRingHom s)).hasDerivAt y
  simpa only [atPair,coe_eval₂RingHom,eval₂_eq_eval_map,derivative_map] using h

lemma deriv_x (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair r y P) (atPair s y (dParam P)) s := by
  simpa only [dParam,atPair_swap] using deriv_y (Bivariate.swap P) y s

lemma partial_x {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun s => f (s,p.2)) a p.1) : fderiv ℝ f p (1,0) = a := by
  have path : HasDerivAt (fun s : ℝ => (s,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.1 path).unique h

lemma partial_y {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun y => f (p.1,y)) a p.2) : fderiv ℝ f p (0,1) = a := by
  have path : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.2 path).unique h

lemma stationary {f g : Plane → ℝ} {p : Plane} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (maximum : IsLocalMaxOn g {x | f x = f p} p) (E : fderiv ℝ f p (0,1) ≠ 0) :
    fderiv ℝ f p (0,1) * fderiv ℝ g p (1,0) =
    fderiv ℝ f p (1,0) * fderiv ℝ g p (0,1) := by
  have ext : IsLocalExtrOn g {x | f x = f p} p := .inr maximum
  obtain ⟨a,b,ne,h⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt one_ne_zero) (hg.hasStrictFDerivAt one_ne_zero)
  have ev (v : Plane) : a * fderiv ℝ f p v + b * fderiv ℝ g p v = 0 := by
    exact DFunLike.congr_fun h v
  have bn : b ≠ 0 := by
    intro z
    have e := ev (0,1)
    rw [z,zero_mul,add_zero] at e
    exact ne (Prod.ext ((mul_eq_zero.mp e).resolve_right E) z)
  apply mul_left_cancel₀ bn
  linear_combination fderiv ℝ f p (0,1) * ev (1,0) - fderiv ℝ f p (1,0) * ev (0,1)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

def peak (b k : ℝ) (p : Plane) := p.1 * (b - p.1) * Real.exp (-k * p.2)

lemma smooth_peak (b k : ℝ) : ContDiff ℝ 1 (peak b k) := by
  unfold peak
  fun_prop

lemma peak_x (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (1,0) = (b-2*p.1) * Real.exp (-k*p.2) := by
  apply partial_x (smooth_peak _ _)
  unfold peak
  have hx := hasDerivAt_id' p.1
  rw [show b - 2*p.1 = 1*(b-p.1) + p.1*(0-1) by ring]
  exact (hx.mul ((hasDerivAt_const p.1 b).sub hx)).mul_const (Real.exp (-k*p.2))

lemma peak_y (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (0,1) = p.1 * (b-p.1) * (Real.exp (-k*p.2) * -k) := by
  apply partial_y (smooth_peak _ _)
  unfold peak
  simpa only [mul_one] using
    (((hasDerivAt_id' p.2).const_mul (-k)).exp).const_mul (p.1 * (b - p.1))

/-- The barrier vanishes at both ends. A positive local maximum along
a regular branch forces the signed logarithmic slope to be below one. -/
lemma peak_test {P : Bi} {b k : ℝ} {p : Plane} (pos : 0 < p.1) (lt : p.1 < b)
    (ne : value (derivative P) p ≠ 0)
    (maximum : IsLocalMaxOn (peak b k) {u | value P u = value P p} p) :
    value (excess P k) p < 0 := by
  have ex : fderiv ℝ (value P) p (1,0) = value (dParam P) p :=
    partial_x (smooth_value P) p _ (deriv_x P _ _)
  have ey : fderiv ℝ (value P) p (0,1) = value (derivative P) p :=
    partial_y (smooth_value P) p _ (deriv_y P _ _)
  have eq := stationary (smooth_value P) (smooth_peak b k) maximum (by rw [ey]; exact ne)
  rw [ex,ey,peak_x,peak_y] at eq
  have stat : value (derivative P) p * (b - 2*p.1) =
      value (dParam P) p * (p.1 * (b-p.1) * -k) := by
    apply mul_right_cancel₀ (Real.exp_pos (-k*p.2)).ne'
    linear_combination eq
  have E : value (excess P k) p =
      (k * (-(p.1 * value (dParam P) p)) - value (derivative P) p) * value (derivative P) p := by
    simp [excess,D,value]
  have id : (b-p.1) * value (excess P k) p = -(p.1 * (value (derivative P) p)^2) := by
    rw [E]
    linear_combination -(value (derivative P) p) * stat
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr lt.le)
  rw [id]
  exact neg_neg_of_pos (mul_pos pos (sq_pos_of_ne_zero ne))

/-- A regular algebraic curve inside a bounded strip cannot have a
logarithmic velocity bounded away from zero on a whole branch ending
at the zero parameter. No global parametrisation is chosen. -/
lemma strip {P : Bi} {b k M : ℝ}
    (exclude : ∀ s ∈ Ioc 0 b, ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M)
    {s y : ℝ} (hs : 0 < s) (lt : s < b) (hy : |y| ≤ M)
    (zero : atPair s y P = 0) : atPair s y (excess P k) < 0 := by
  by_contra! bad
  let A := (Icc 0 b ×ˢ Icc (-M) M) ∩
    ({p | value P p = 0} ∩ {p | 0 ≤ value (excess P k) p})
  have compact : IsCompact A := by
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq (smooth_value _).continuous continuous_const).inter
        (isClosed_le continuous_const (smooth_value _).continuous))
  have init : (s,y) ∈ A := ⟨⟨⟨hs.le,lt.le⟩,abs_le.mp hy⟩,zero,bad⟩
  obtain ⟨p,hp,best⟩ := compact.exists_isMaxOn ⟨_,init⟩ (smooth_peak b k).continuous.continuousOn
  have pos : 0 < peak b k p :=
    (mul_pos (mul_pos hs (sub_pos.mpr lt)) (Real.exp_pos (-k*y))).trans_le (best init)
  obtain ⟨⟨⟨a0,a1⟩,⟨lo,hi⟩⟩,hP,he⟩ := hp
  have ps : 0 < p.1 := a0.lt_of_ne fun e => by
    simp [peak,← e] at pos
  have pb : p.1 < b := a1.lt_of_ne fun e => by
    simp [peak,e] at pos
  obtain ⟨nz,nx,nu,nl⟩ := exclude p.1 ⟨ps,pb.le⟩ p.2 hP
  have m : IsLocalMaxOn (peak b k) {u | value P u = value P p} p := by
    have around : Ioo 0 b ×ˢ Ioo (-M) M ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨ps,pb⟩,lo.lt_of_ne nl.symm,hi.lt_of_ne nu⟩
    have npos : 0 < value (excess P k) p := lt_of_le_of_ne he (Ne.symm nx)
    have nearby := ((smooth_value (excess P k)).continuous.continuousAt).eventually
      (lt_mem_nhds npos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds around, mem_nhdsWithin_of_mem_nhds nearby] with q hq hbox g
    apply best
    exact ⟨⟨Ioo_subset_Icc_self hbox.1,Ioo_subset_Icc_self hbox.2⟩,
      (show value P q = value P p from hq).trans hP, le_of_lt g⟩
  exact (not_lt_of_ge he) (peak_test ps pb nz m)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

variable {L : Type} [Field L] (u : Bi →+* L) {P : Bi}

lemma regular (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) :
    u (derivative P) ≠ 0 := by
  have pos : P.natDegree ≠ 0 := by
    intro h
    have h0 := eq_C_of_natDegree_eq_zero h
    have nz : P.coeff 0 ≠ 0 := by
      intro z
      rw [z,map_zero] at h0
      exact hP.2.1 h0
    apply base _ nz
    rw [← h0]
    exact hP.1
  intro h
  exact (natDegree_derivative_lt pos).not_ge
    (hP.2.2 _ h (derivative_ne_zero.mpr pos))

lemma slope (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0)
    {k M : ℝ} (nz : u (excess P k) ≠ 0)
    (na : u (X - C (C M)) ≠ 0) (nb : u (X - C (C (-M))) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, |y| ≤ M → atPair s y P = 0 →
      atPair s y (excess P k) < 0 := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M := by
    filter_upwards [away u hP base _ (regular u hP base), away u hP base _ nz,
      away u hP base _ na, away u hP base _ nb] with s hq hk ha hb
    intro y h
    exact ⟨hq _ h,hk _ h,by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using ha _ h,
      by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using hb _ h⟩
  obtain ⟨b,hb,avoid⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  intro y hy h
  exact strip (fun _ hh => avoid hh) hs.1 hs.2 hy h

end
end TameCurve

/-! A univariate real version of the lift in the proof of
wp-hodge-conjecture.R2.H3.R1.H1.R1.H2 by @William7743. -/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

open Algebra

lemma smooth_fields (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    FormallySmooth F K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis F K
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    h.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

lemma smooth_domain (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [FaithfulSMul R K] :
    FormallySmooth R K := by
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  let : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  let : FormallySmooth (FractionRing R) K := smooth_fields _ _
  exact FormallySmooth.comp R (FractionRing R) K

open TrivSqZeroExt

lemma square_zero (K : Type) [Field K] (a b : TrivSqZeroExt K K)
    (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simp [ha,hb]

theorem lift_log {K : Type} [Field K] [Algebra ℝ K] (x : K)
    (hx : Function.Injective (Polynomial.aeval x : Polynomial ℝ →ₐ[ℝ] K)) :
    ∃ d : K →ₐ[ℝ] TrivSqZeroExt K K, (∀ u, (d u).fst = u) ∧ (d x).snd = x := by
  let f : (Polynomial ℝ) →ₐ[ℝ] K := Polynomial.aeval x
  let t : TrivSqZeroExt K K := (x,x)
  let g : Polynomial ℝ →ₐ[ℝ] TrivSqZeroExt K K := Polynomial.aeval t
  let p : (TrivSqZeroExt K K) →ₐ[ℝ] K := TrivSqZeroExt.fstHom ℝ K K
  have gx : g Polynomial.X = t := Polynomial.aeval_X (R := ℝ) t
  have fx : f Polynomial.X = x := Polynomial.aeval_X (R := ℝ) x
  have h : p.comp g = f := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    rw [gx,fx]
    rfl
  let : Algebra (Polynomial ℝ) K := f.toAlgebra
  let : Algebra (Polynomial ℝ) (TrivSqZeroExt K K) := g.toAlgebra
  let : FaithfulSMul (Polynomial ℝ) K := (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) K).2 hx
  let : Algebra.FormallySmooth (Polynomial ℝ) K := smooth_domain (Polynomial ℝ) K
  let q : (TrivSqZeroExt K K) →ₐ[(Polynomial ℝ)] K :=
    { p.toRingHom with
      commutes' := fun r => DFunLike.congr_fun h r }
  have sur : Function.Surjective q := fun y => ⟨TrivSqZeroExt.inl y,rfl⟩
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (_root_.pow_two (RingHom.ker q.toRingHom)).trans ?_
    change _ = (⊥ : Ideal (TrivSqZeroExt K K))
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro a ha b' hb
    exact (Ideal.mem_bot).mpr (square_zero K a b' ha hb)
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial ℝ) K) q sur nil
  have he (r : (Polynomial ℝ)) : e (f r) = g r := e.commutes r
  let D : K →ₐ[ℝ] (TrivSqZeroExt K K) :=
    { e.toRingHom with
      commutes' := fun c => by
        have eq := he (algebraMap ℝ (Polynomial ℝ) c)
        rw [f.commutes, g.commutes] at eq
        exact eq }
  refine ⟨D,?_,?_⟩
  · exact fun u => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial ℝ) K) q sur nil u
  · have v := he Polynomial.X
    rw [fx, gx] at v
    exact congrArg TrivSqZeroExt.snd v

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

structure Arc {ι : Type} (l : Filter ι) (t : ι → ℝ)
    (K : Type) [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K] where
  g : (ι → ℝ) →ₐ[ℝ] K
  onto : Function.Surjective g
  ker : ∀ f h, g f = g h ↔ f =ᶠ[l] h
  small : Tendsto t l (𝓝[>] 0)
  base : ∀ p : Polynomial ℝ, algebraMap (Polynomial ℝ) K p = aeval (g t) p
  d : K →ₐ[ℝ] TrivSqZeroExt K K
  fst : ∀ x, (d x).fst = x
  log : (d (g t)).snd = g t

lemma const_alg {ι : Type} (u : Ultrafilter ι) :
    ∃ F : Algebra ℝ (Germ (u : Filter ι) ℝ),
      ∀ z : ℝ, @algebraMap ℝ _ _ _ F z = Germ.const z := by
  let f : ℝ →+* Germ (u : Filter ι) ℝ :=
    { toFun := fun z => Germ.const z
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨f.toAlgebra,fun _ => rfl⟩

lemma g_eval {ι K : Type} [Field K] [Algebra ℝ K]
    (g : (ι → ℝ) →ₐ[ℝ] K) (t : ι → ℝ) (p : Polynomial ℝ) :
    g (fun i => p.eval (t i)) = (aeval (g t) p : K) := by
  have m_add (f h : ι → ℝ) : g (fun i => f i + h i) = g f + g h := map_add g f h
  have m_mul (f h : ι → ℝ) : g (fun i => f i * h i) = g f * g h := map_mul g f h
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [eval_C,aeval_C]
    exact g.commutes a
  | add p q hp hq => simp only [eval_add,map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X,map_mul,aeval_X,m_mul] at ih ⊢
    rw [ih]

lemma makeArc {ι : Type} (u : Ultrafilter ι) {t : ι → ℝ}
    (ht : Tendsto t (u : Filter ι) (𝓝[>] 0)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : Algebra (Polynomial ℝ) K)
      (_ : FaithfulSMul (Polynomial ℝ) K), Nonempty (Arc (u : Filter ι) t K) := by
  obtain ⟨alg,hc⟩ := const_alg u
  let G := Germ (u : Filter ι) ℝ
  let g : (ι → ℝ) →ₐ[ℝ] G :=
    { toFun := fun f => Germ.ofFun f
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun z => (hc z).symm }
  have onto : Function.Surjective g := fun y =>
    Germ.inductionOn y (fun f => ⟨f,rfl⟩)
  have ker (f h) : g f = g h ↔ f =ᶠ[(u : Filter ι)] h := Germ.coe_eq
  have inj : Function.Injective (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G) := by
    intro p q e
    by_contra hn
    have he : g (fun i => (p-q).eval (t i)) = g 0 := by
      rw [g_eval,map_sub,e,sub_self,map_zero]
    obtain ⟨i,eq,nz⟩ := (((ker _ _).mp he).and
      (ht.eventually (away_zero (sub_ne_zero.mpr hn)))).exists
    exact nz eq
  obtain ⟨d,fst,log⟩ := lift_log _ inj
  let : Algebra (Polynomial ℝ) G := (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G).toAlgebra
  let : FaithfulSMul (Polynomial ℝ) G :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) G).2 inj
  exact ⟨G,inferInstance,alg,inferInstance,inferInstance,⟨⟨g,onto,ker,ht,fun _ => rfl,d,fst,log⟩⟩⟩

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma strip_powers {R : Type} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q : Polynomial R, p = X^n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q,e,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero] at e h
  exact ⟨_,q,e,mt X_dvd_iff.mpr h⟩

lemma power_gap {ι : Type} {l : Filter ι} {t w : ι → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 0)) {P : Bi} (np : P ≠ 0)
    (rel : ∀ᶠ i in l, atPair (t i) (w i) P = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have ns : Bivariate.swap P ≠ 0 := by
    intro h
    apply np
    rw [← Bivariate.swap_swap_apply P,h,map_zero]
  obtain ⟨m,Q,eq,nq⟩ := strip_powers ns
  obtain ⟨a,r,er,nr⟩ := strip_powers nq
  have rp : 0 < |r.eval 0| := abs_pos.mpr (by rwa [← coeff_zero_eq_eval_zero])
  let R := Q.divX
  have lim := (((smooth_value R).continuous.tendsto (0,0)).comp
    (hw.prodMk_nhds (ht.mono_right nhdsWithin_le_nhds)))
  have small : ∀ᶠ i in l, |w i * atPair (w i) (t i) R| < |r.eval (w i)| := by
    exact (hw.mul lim).abs.eventually_lt ((r.continuous.tendsto _).comp hw).abs (by simpa using rp)
  refine ⟨a+1,Nat.succ_pos _,?_⟩
  filter_upwards [small,ht.eventually self_mem_nhdsWithin,rel] with i h pos hz
  change 0 < t i at pos
  rw [← atPair_swap,eq,map_mul,map_pow,atPair_X] at hz
  have hq := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ pos.ne')
  have he : t i * atPair (w i) (t i) R + (w i)^a * r.eval (w i) = 0 := by
    have e : atPair (w i) (t i) (X * R + C (Q.coeff 0)) = 0 := by
      rw [show X * R + C (Q.coeff 0) = Q from X_mul_divX_add Q,hq]
    rwa [map_add,map_mul,atPair_X,atPair_C,er,eval_mul,eval_pow,eval_X] at e
  have ha : (w i)^(a+1) * r.eval (w i) = -(t i * (w i * atPair (w i) (t i) R)) := by
    rw [pow_succ]
    linear_combination w i * he
  apply le_of_mul_le_mul_right _ ((abs_nonneg _).trans_lt h)
  rw [← abs_pow,← abs_mul,ha,abs_neg,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_left h.le pos.le

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

def vel (x : K) : K := (A.d x).snd

lemma vel_add (x y : K) : A.vel (x+y) = A.vel x + A.vel y := by
  rw [vel,map_add]
  rfl

lemma vel_mul (x y : K) : A.vel (x*y) = x * A.vel y + A.vel x * y := by
  have h (a b : TrivSqZeroExt K K) : (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
  rw [vel,map_mul,h,A.fst,A.fst]
  rfl

lemma vel_zero : A.vel 0 = 0 := by rw [vel,map_zero]; rfl

lemma vel_const (c : ℝ) : A.vel (algebraMap ℝ K c) = 0 := by
  rw [vel,A.d.commutes]
  rfl

lemma vel_t : A.vel (A.g t) = A.g t := A.log

lemma vel_param (p : Polynomial ℝ) :
    A.vel (aeval (A.g t) p) = A.g t * aeval (A.g t) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C,vel_const,derivative_C,map_zero,mul_zero]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,derivative_mul (g := X),derivative_X]
    simp only [map_add,map_mul,map_one,aeval_X,vel_t]
    ring

def pair (a : ι → ℝ) : Bi →+* K := (aeval (A.g a) : Bi →ₐ[Polynomial ℝ] K).toRingHom

lemma pair_C (a : ι → ℝ) (p : Polynomial ℝ) :
    A.pair a (C p) = aeval (A.g t) p :=
  (aeval_C _ _).trans (A.base _)

lemma pair_X (a : ι → ℝ) : A.pair a X = A.g a := aeval_X _

lemma pair_eval (a : ι → ℝ) (P : Bi) :
    A.g (fun i => atPair (t i) (a i) P) = A.pair a P := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [atPair_C,pair_C,g_eval]
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X,m_mul,pair_X] at ih ⊢
    rw [ih]

lemma vel_pair (a : ι → ℝ) (P : Bi) :
    A.vel (A.pair a P) = A.g t * A.pair a (dParam P) +
        A.vel (A.g a) * A.pair a (derivative P) := by
  induction P using Polynomial.induction_on with
  | C p => rw [pair_C,vel_param,dParam_C,pair_C,derivative_C,map_zero,mul_zero,add_zero]
  | add p q hp hq =>
    rw [map_add,vel_add,hp,hq,dParam_add,map_add,map_add,map_add]
    ring
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,dParam_mul_X,derivative_mul (g := X),derivative_X]
    simp only [map_mul,map_add,map_one,pair_X]
    ring

lemma implicit (a : ι → ℝ) {P : Bi} (eq : A.pair a P = 0) :
    A.vel (A.g a) * A.pair a (derivative P) = A.pair a (D P) := by
  have h := A.vel_pair a P
  rw [eq,vel_zero] at h
  rw [D,map_neg,map_mul,pair_C,aeval_X]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)


end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

lemma pair_zero {a : ι → ℝ} {P : Bi} (h : A.pair a P = 0) :
    ∀ᶠ i in l, atPair (t i) (a i) P = 0 := by
  exact (A.ker _ 0).mp ((A.pair_eval a P).trans (h.trans (map_zero A.g).symm))

lemma pair_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (P : Bi) :
    IsAlgebraic (Polynomial ℝ) (A.pair a P) := by
  induction P using Polynomial.induction_on with
  | C p =>
    rw [pair_C,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,pair_X]
    exact ih.mul ha

lemma get_least {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    ∃ P, Least (RingHom.ker (A.pair a)) P := by
  obtain ⟨P,np,hp⟩ := ha
  exact choose_least _ ⟨P,hp,np⟩

variable [FaithfulSMul (Polynomial ℝ) K]

lemma on_param (a : ι → ℝ) (p : Polynomial ℝ) (np : p ≠ 0) :
    A.pair a (C p) ≠ 0 := by
  rw [pair_C,← A.base]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 np

lemma vel_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    IsAlgebraic (Polynomial ℝ) (A.vel (A.g a)) := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have reg := regular _ hP (A.on_param a)
  rw [(eq_div_iff reg).mpr (A.implicit a (show A.pair a P = 0 from hP.1))]
  rw [div_eq_mul_inv]
  exact (A.pair_alg ha _).mul (A.pair_alg ha _).inv

variable [l.NeBot]

omit [FaithfulSMul (Polynomial ℝ) K] in
lemma avoid_constant {a : ι → ℝ} {c : ℝ} (avoid : ∀ᶠ i in l, a i ≠ c) :
    A.pair a (X - C (C c)) ≠ 0 := by
  intro h
  obtain ⟨i,bad,ne⟩ := ((A.pair_zero h).and avoid).exists
  exact ne (by simpa only [map_sub,atPair_X,atPair_C,eval_C,sub_eq_zero] using bad)

lemma scale_vel {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) (k : ℝ) :
    ∀ᶠ i in l, k * w i ≤ 1 := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have hz : A.pair a P = 0 := hP.1
  have ha' := A.pair_zero hz
  have reg := regular _ hP (A.on_param a)
  have ne := A.small.eventually (away _ hP (A.on_param a) _ reg)
  have bad : ∀ᶠ i in l, atPair (t i) (a i) (excess P k) ≤ 0 := by
    by_cases e : A.pair a (excess P k) = 0
    · exact (A.pair_zero e).mono fun _ h => h.le
    have avoid₁ : ∀ᶠ i in l, a i ≠ M := bound.mono fun _ h => (abs_lt.mp h).2.ne
    have avoid₂ : ∀ᶠ i in l, a i ≠ -M := bound.mono fun _ h => (abs_lt.mp h).1.ne'
    have sl := A.small.eventually (slope _ hP (A.on_param a) e
      (A.avoid_constant avoid₁) (A.avoid_constant avoid₂))
    filter_upwards [sl,ha',bound] with i hs hi hb using (hs _ hb.le hi).le
  have v : ∀ᶠ i in l, w i * atPair (t i) (a i) (derivative P) = atPair (t i) (a i) (D P) := by
    let f := fun i => atPair (t i) (a i) (derivative P)
    let h := fun i => atPair (t i) (a i) (D P)
    apply (A.ker (w*f) h).mp
    unfold h f
    rw [map_mul,hw,A.pair_eval,A.pair_eval,A.implicit a hz]
  filter_upwards [bad,ne,v,ha'] with i hb hn hv hi
  have nz := sq_pos_of_ne_zero (hn _ hi)
  rw [excess,map_mul,map_sub,map_mul,atPair_C,eval_C,← hv] at hb
  apply le_of_mul_le_mul_right _ nz
  linear_combination hb

end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)


variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

lemma vel_small {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    Tendsto w l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [A.scale_vel bound ha hw (2/ε), A.scale_vel bound ha hw (-2/ε)]
    with i pos neg
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at pos neg
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

/-- Every bounded real algebraic coordinate gains a positive power of t
under a logarithmic derivation. The coordinate may select different
real roots at different points of the index set. -/
lemma gain {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have alg : IsAlgebraic (Polynomial ℝ) (A.g w) := hw.symm ▸ A.vel_alg ha
  obtain ⟨P,hP⟩ := A.get_least alg
  exact power_gap A.small (A.vel_small bound ha hw) hP.2.1 (A.pair_zero hP.1)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- One more polynomial than variables forces a relation. -/
lemma dependent (x : Option σ → MvPolynomial σ ℝ) :
    ∃ p : MvPolynomial (Option σ) ℝ, p ≠ 0 ∧ aeval x p = 0 := by
  by_contra! bad
  have h : AlgebraicIndependent ℝ x :=
    algebraicIndependent_iff.mpr fun p e => Classical.byContradiction fun np => bad p np e
  have c := h.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,
    Cardinal.mk_fintype,Fintype.card_option] at c
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp c)

lemma common_point (P : σ → MvPolynomial (Option (Option σ)) ℝ) (nz : ∀ i, P i ≠ 0) :
    ∃ w : Option (Option σ) → ℝ, w (some none) ≠ 0 ∧ ∀ i, eval w (P i) ≠ 0 := by
  let Q := X (some none) * ∏ i, P i
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
  by_contra no
  apply hQ
  apply MvPolynomial.funext
  intro w
  rw [map_zero]
  by_contra nw
  unfold Q at nw
  rw [map_mul,eval_X,map_prod] at nw
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp nw
  exact no ⟨w,h₁,fun i => Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ i)⟩

def append {R : Type} (t : R) (x : σ → R) : Option σ → R
  | none => t
  | some i => x i

def specialize (v : σ → ℝ) : Option (Option σ) → Bi :=
  append Polynomial.X (append (Polynomial.C Polynomial.X)
    (fun i => (Polynomial.C Polynomial.X)^8 * Polynomial.C (Polynomial.C (v i))))

def paired (s y : ℝ) : Bi →ₐ[ℝ] ℝ :=
  { atPair s y with
    commutes' := fun c => by
      change atPair s y (Polynomial.C (Polynomial.C c)) = c
      simp }

omit [Fintype σ] in
lemma specialized (v : σ → ℝ) (s y : ℝ) (P : MvPolynomial (Option (Option σ)) ℝ) :
    atPair s y (aeval (specialize v) P) = eval (append y (append s (fun i => s^8*v i))) P := by
  change paired s y (aeval (specialize v) P) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  congr 2
  funext j
  change atPair s y (specialize v j) = _
  rcases j with _ | (_ | i) <;> simp [specialize,append]

/-- A single real coefficient vector works for every parameter.
No isolatedness or continuity of the chosen solutions is assumed. -/
lemma select_perturbation (U : σ → MvPolynomial (Option σ) ℝ) :
    ∃ v : σ → ℝ, ∀ j : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), (∀ i, eval (append s x) (U i) = s^8*v i) →
        atPair s (x j) P = 0 := by
  classical
  choose R nr hr using fun j : σ => dependent (append (X (some j))
    (append (X none) U))
  obtain ⟨w,nt,nw⟩ := common_point R nr
  let v (i : σ) := w (some (some i)) / w (some none)^8
  have e : append (w none) (append (w (some none)) (fun i => w (some none)^8 * v i)) = w := by
    funext j
    rcases j with _ | (_ | i)
    · rfl
    · rfl
    · exact mul_div_cancel₀ _ (pow_ne_zero 8 nt)
  refine ⟨v,fun j => ⟨aeval (specialize v) (R j),?_,?_⟩⟩
  · intro z
    have h := specialized v (w (some none)) (w none) (R j)
    rw [z,map_zero,e] at h
    exact nw j h.symm
  · intro s x eq
    have h := congrArg (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ) (hr j)
    rw [comp_aeval_apply,map_zero] at h
    rw [specialized]
    have a : (fun k => (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ)
        (append (X (some j)) (append (X none) U) k)) =
        append (x j) (append s (fun i => s^8*v i)) := by
      funext k
      rcases k with _ | (_ | i)
      · exact aeval_X _ _
      · exact aeval_X _ _
      · exact eq i
    rw [a] at h
    exact h

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

abbrev Pol (σ : Type) := MvPolynomial σ ℝ

section Taylor
variable {K : Type} [Field K] [Algebra ℝ K] (x v : σ → K)

def tangent (f : Pol σ) : K := ∑ i, aeval x (pderiv i f) * v i

lemma tan_const (a : ℝ) : tangent x v (C a) = 0 := by simp [tangent]

lemma tan_add (f g : Pol σ) : tangent x v (f+g) = tangent x v f + tangent x v g := by
  simp only [tangent,map_add,add_mul,Finset.sum_add_distrib]

lemma tan_X (j : σ) : tangent x v (X j) = v j := by
  unfold tangent
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [pderiv_X_self,map_one,one_mul]
  · intro i _ ne
    rw [pderiv_X_of_ne ne.symm,map_zero,zero_mul]

lemma tan_mul (f g : Pol σ) :
    tangent x v (f*g) = tangent x v f * aeval x g + aeval x f * tangent x v g := by
  unfold tangent
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

end Taylor

lemma smooth_poly (f : Pol σ) : ContDiff ℝ 1 (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

lemma path_deriv (f : Pol σ) {p : ℝ → σ → ℝ} {s : ℝ} {v : σ → ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (v i) s) :
    HasDerivAt (fun t => eval (p t) f) (tangent (p s) v f) s := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,tan_const]
    exact hasDerivAt_const _ _
  | add f g hf hg => simp only [map_add,tan_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X,tan_mul,tan_X,aeval_X]
    exact hf.mul (hp i)

lemma at_min (f : Pol σ) {x : σ → ℝ} (m : IsLocalMin (fun y => eval y f) x) (i : σ) :
    eval x (pderiv i f) = 0 := by
  classical
  let v : σ → ℝ := Pi.single i 1
  let p : ℝ → σ → ℝ := fun t => x + t • v
  have ep : p 0 = x := by simp [p]
  have dp (j) : HasDerivAt (fun t => p t j) (v j) 0 := by
    simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (x j))
  have localmin : IsLocalMin (fun t => eval (p t) f) 0 := by
    have c : Continuous p := by unfold p; fun_prop
    have h := c.tendsto 0
    rw [ep] at h
    simpa only [IsLocalMin,IsMinFilter,ep] using (h.eventually m)
  have h := localmin.hasDerivAt_eq_zero (path_deriv f dp)
  rw [ep,tangent,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · simpa [v] using h
  · intro j _ ne
    simp [v,ne]

def energy (f : Pol σ) : Pol σ := ∑ i, (pderiv i f)^2

lemma energy_eval (f : Pol σ) (x : σ → ℝ) :
    eval x (energy f) = ∑ i, (eval x (pderiv i f))^2 := by
  rw [energy,map_sum]
  simp only [map_pow]

lemma energy_ge (f : Pol σ) (x : σ → ℝ) (i : σ) :
    (eval x (pderiv i f))^2 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.single_le_sum (f := fun j => (eval x (pderiv j f))^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_nonneg (f : Pol σ) (x : σ → ℝ) : 0 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma tendsto_zero_sq {ι : Type} {l : Filter ι} {x y : ι → ℝ}
    (hy : Tendsto y l (𝓝 0)) (bound : ∀ᶠ i in l, (x i)^2 ≤ y i) :
    Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hy.eventually (gt_mem_nhds (sq_pos_of_pos hε)),bound] with i hi hb
  rw [Real.dist_eq,sub_zero]
  by_contra! bad
  have h := pow_le_pow_left₀ hε.le bad 2
  rw [sq_abs] at h
  exact (lt_irrefl _) ((h.trans hb).trans_lt hi)

lemma scaled_sq {r n : ℕ} {p b w t : ℝ}
    (hn : 0 < n) (hr : n ≤ r) (ht : 0 < t) (ts : t ≤ 1)
    (hb : 0 ≤ b) (bad : b^r * t < 1)
    (lower : |w|^n ≤ t) (upper : p^2 ≤ (b+1)*t^2) :
    (p*w/t)^2 ≤ |w| + w^2 := by
  have le : b^n * t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big hr) ht.le).trans bad.le
    · exact mul_le_one₀ (pow_le_one₀ hb (le_of_not_ge big)) ht.le ts
  have key : b * |w| ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [one_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left lower (pow_nonneg hb _)).trans le
  have small := mul_le_mul_of_nonneg_right key (abs_nonneg w)
  rw [mul_assoc,← sq,sq_abs,one_mul] at small
  rw [div_pow,mul_pow,div_le_iff₀ (sq_pos_of_pos ht)]
  calc
    _ ≤ (b+1)*t^2*w^2 := mul_le_mul_of_nonneg_right upper (sq_nonneg _)
    _ = (b*w^2 + w^2)*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left small _) (sq_nonneg _)

lemma scaled_zero {ι : Type} {l : Filter ι} {t b w p : ι → ℝ} {r : ι → ℕ}
    (ht : Tendsto t l (𝓝[>] 0)) (hr : Tendsto r l atTop)
    (nonneg : ∀ᶠ i in l, 0 ≤ b i) (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    (hw : Tendsto w l (𝓝 0)) (gain : ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i)
    (upper : ∀ᶠ i in l, (p i)^2 ≤ (b i + 1)*(t i)^2) :
    Tendsto (fun i => p i * w i / t i) l (𝓝 0) := by
  obtain ⟨n,hn,hg⟩ := gain
  have h : Tendsto (fun i => |w i| + (w i)^2) l (𝓝 0) := by
    simpa using hw.abs.add (hw.pow 2)
  apply tendsto_zero_sq h
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one),
    hr.eventually (eventually_ge_atTop n),nonneg,bad,hg,upper] with i hi hi' hb hbad lo up
  exact scaled_sq hn hi' hi.1 hi.2.le hb hbad lo up

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

/-- Comparing a minimum with the original point controls both the
cost of the residual and the perturbed gradient. Here b = g(x)/t². -/
lemma comparison {r : ℕ} {t b u y g v w : ℝ}
    (hr : 1 ≤ r) (ht : 0 < t) (ht' : t ≤ 1) (_hb : 0 ≤ b)
    (bad : b^r*t < 1) (eq : b*t^2 = u) (ng : 0 ≤ g)
    (error : t^2 * (v-w) ≤ 1)
    (opt : (y-t)^2 + t^4*g + t^8*w ≤ t^4*u + t^8*v) :
    (y/t-1)^2 ≤ 2*t^2 ∧ g ≤ (b+1)*t^2 := by
  have e : (y-t)^2 + t^4*g ≤ t^4*((b+1)*t^2) := by
    rw [← eq] at opt
    linear_combination opt + t^6 * error
  have bnd : b*t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ big (Nat.one_le_iff_ne_zero.mp hr)) ht.le).trans bad.le
    · exact mul_le_one₀ (le_of_not_ge big) ht.le ht'
  have ub : (b+1)*t^2 ≤ 2 := by
    have a := mul_le_mul_of_nonneg_right bnd ht.le
    have c := pow_le_one₀ (n := 2) ht.le ht'
    nlinarith
  constructor
  · rw [div_sub_one ht.ne',div_pow,div_le_iff₀ (sq_pos_of_pos ht)]
    have q := (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le 4) ng)).trans e
    apply (q.trans (mul_le_mul_of_nonneg_left ub (pow_nonneg ht.le 4))).trans
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_left _ (pow_pos ht 4)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans e

lemma small_penalty {E ι : Type} [TopologicalSpace E] {s : Set E} (hs : IsCompact s)
    {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l (𝓝 0)) (v : E → ℝ) (hv : Continuous v) :
    ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, (t i)^2 * (v x - v y) ≤ 1 := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hv.continuousOn
  have h : Tendsto (fun i => (t i)^2 * (M+M)) l (𝓝 0) := by
    simpa using (ht.pow 2).mul_const (M+M)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  intro x hx y hy
  have hx' := (abs_le.mp (show |v x| ≤ M from hM _ hx)).2
  have hy' := (abs_le.mp (show |v y| ≤ M from hM _ hy)).1
  exact (mul_le_mul_of_nonneg_left (by linarith : v x-v y ≤ M+M) (sq_nonneg _)).trans hi.le

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def linear (v : σ → ℝ) : Pol σ := ∑ i, C (v i) * X i

lemma pderiv_linear (v : σ → ℝ) (i : σ) : pderiv i (linear v) = C (v i) := by
  unfold linear
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ ne
    rw [pderiv_C_mul,pderiv_X_of_ne ne,mul_zero]

def objective (f : Pol σ) (v : σ → ℝ) (s : ℝ) : Pol σ :=
  (f - C s)^2 + C (s^4) * energy f + C (s^8) * linear v

lemma objective_eval (f : Pol σ) (v x : σ → ℝ) (s : ℝ) :
    eval x (objective f v s) =
      (eval x f-s)^2 + s^4 * eval x (energy f) + s^8 * eval x (linear v) := by
  simp only [objective,map_add,map_sub,map_mul,map_pow,eval_C]

def critical (f : Pol σ) (i : σ) : Pol (Option σ) :=
  -(2 * (rename some f - X none) * rename some (pderiv i f)) -
    X none^4 * rename some (pderiv i (energy f))

lemma critical_eq (f : Pol σ) (v x : σ → ℝ) (s : ℝ)
    (m : IsLocalMin (fun y => eval y (objective f v s)) x) (i : σ) :
    eval (append s x) (critical f i) = s^8*v i := by
  have h := at_min _ m i
  simp only [objective,map_add] at h
  rw [pderiv_C_mul,pderiv_C_mul,pderiv_linear] at h
  simp only [pderiv_pow,map_sub,pderiv_C,
    sub_zero,map_pow,map_mul,eval_C,map_natCast] at h
  simp only [critical,map_sub,map_neg,map_mul,map_pow,eval_X,eval_rename,
    show append s x ∘ some = x from rfl,show append s x none = s from rfl,map_ofNat]
  norm_num at h
  linear_combination -h

lemma force_relations (f : Pol σ) :
    ∃ v : σ → ℝ, ∀ i : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), IsLocalMin (fun y => eval y (objective f v s)) x →
        atPair s (x i) P = 0 := by
  obtain ⟨v,hv⟩ := select_perturbation (critical f)
  refine ⟨v,fun i => ?_⟩
  obtain ⟨P,hP,sol⟩ := hv i
  exact ⟨P,hP,fun s x m => sol s x (critical_eq f v x s m)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

def coords (x : ι → σ → ℝ) : σ → K := fun j => A.g (fun i => x i j)

omit [Fintype σ] in
lemma evaluate (x : ι → σ → ℝ) (p : Pol σ) :
    A.g (fun i => eval (x i) p) = aeval (A.coords x) p := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,aeval_C]
    exact A.g.commutes c
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,m_mul,eval_X,aeval_X,hp,coords]

lemma vel_poly (x : σ → K) (f : Pol σ) :
    A.vel (aeval x f) = tangent x (fun j => A.vel (x j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C,vel_const,tan_const]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,tan_add]
  | mul_X p j hp => rw [map_mul,vel_mul,hp,tan_mul,tan_X,aeval_X,add_comm]

omit [Fintype σ] in
include A in
lemma alg_poly (x : σ → K) (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (x j)) (f : Pol σ) :
    IsAlgebraic (Polynomial ℝ) (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,← Polynomial.aeval_C (A.g t) c,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul,aeval_X]; exact hp.mul (hx j)

omit [Fintype σ] in
lemma coords_alg {x : ι → σ → ℝ}
    (hx : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) :
    ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j) := by
  intro j
  obtain ⟨P,np,h⟩ := hx j
  refine ⟨P,np,?_⟩
  change A.pair (fun i => x i j) P = 0
  rw [← A.pair_eval,← map_zero A.g]
  exact (A.ker _ _).mpr h

omit [Fintype σ] in
lemma ratio_alg [FaithfulSMul (Polynomial ℝ) K] {x : ι → σ → ℝ} {F : ι → ℝ}
    (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j)) (f : Pol σ)
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) :
    IsAlgebraic (Polynomial ℝ) (A.g F) := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate,mul_comm] at eq
  have hg : algebraMap (Polynomial ℝ) K Polynomial.X = A.g t := by
    rw [A.base,Polynomial.aeval_X]
  have nz : A.g t ≠ 0 := by
    rw [← hg]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 Polynomial.X_ne_zero
  rw [(eq_div_iff nz).mpr eq,div_eq_mul_inv,← hg]
  exact (A.alg_poly _ hx _).mul (isAlgebraic_algebraMap _).inv

lemma tangent_eq {x : ι → σ → ℝ} {F dF : ι → ℝ} {w : σ → ι → ℝ}
    (f : Pol σ) (e : ∀ᶠ i in l, t i * F i = eval (x i) f)
    (hd : A.g dF = A.vel (A.g F))
    (hw : ∀ j, A.g (w j) = A.vel (A.coords x j)) :
    ∀ᶠ i in l, F i + dF i = ∑ j, eval (x i) (pderiv j f) * w j i / t i := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate] at eq
  have derivative := congrArg A.vel eq
  rw [vel_mul,vel_t,← hd,vel_poly,tangent] at derivative
  let h (j : σ) (i : ι) := eval (x i) (pderiv j f) * w j i
  have left : A.g ((F+dF)*t) = A.g (∑ j, h j) := by
    rw [map_mul,map_add,map_sum]
    have q (j) : A.g (h j) = aeval (A.coords x) (pderiv j f) * A.vel (A.coords x j) := by
      change A.g ((fun i => eval (x i) (pderiv j f)) * w j) = _
      rw [map_mul,A.evaluate,hw]
    simp_rw [q]
    rw [← derivative]
    ring
  filter_upwards [(A.ker _ _).mp left,A.small.eventually self_mem_nhdsWithin] with i hi pos
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,eq_div_iff (ne_of_gt pos)]
  rw [Finset.sum_apply] at hi
  exact hi

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

include A in
/-- The left hand side of the tangent equation tends to one.
The right hand side tends to zero if the gradient estimate fails. -/
lemma no_bad {r : ι → ℕ} (hr : Tendsto r l atTop) (f : Pol σ)
    {b : ι → ℝ} (nonneg : ∀ᶠ i in l, 0 ≤ b i)
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    {x : ι → σ → ℝ} {M : ℝ} (bound : ∀ i j, |x i j| < M)
    (relations : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0)
    (upper : ∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2)
    {F : ι → ℝ} (hF : Tendsto F l (𝓝 1))
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) : False := by
  have alg := A.coords_alg (x := x) relations
  obtain ⟨dF,hd⟩ := A.onto (A.vel (A.g F))
  have Fb : ∀ᶠ i in l, |F i| < 2 := hF.abs.eventually (gt_mem_nhds (by norm_num))
  have limd := A.vel_small Fb (A.ratio_alg alg f e) hd
  choose w hw using fun j => A.onto (A.vel (A.coords x j))
  have eq := A.tangent_eq f e hd hw
  have part (j : σ) : Tendsto (fun i => eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    have hj : ∀ᶠ i in l, |x i j| < M := Eventually.of_forall fun i => bound i j
    exact scaled_zero A.small hr nonneg bad
      (A.vel_small hj (alg j) (hw j)) (A.gain hj (alg j) (hw j))
      (upper.mono fun i hi => (energy_ge f (x i) j).trans hi)
  have rhs : Tendsto (fun i => ∑ j, eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => part j)
  have lhs : Tendsto (fun i => F i + dF i) l (𝓝 1) := by simpa using hF.add limd
  exact one_ne_zero (tendsto_nhds_unique (lhs.congr' eq) rhs)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

variable {ι : Type} {l : Filter ι} {t : ι → ℝ}

lemma eventually_inside {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {x : ι → σ → ℝ} (hx : ∀ i, x i ∈ S) (lim : Tendsto (fun i => eval (x i) f) l (𝓝 0)) :
    ∀ᶠ i in l, S ∈ 𝓝 (x i) := by
  have cl := ((hs.diff (isOpen_interior (s := S))).image (smooth_poly f).continuous).isClosed
  have ne : (0:ℝ) ∈ ((fun y => eval y f) '' (S \ interior S))ᶜ := by
    rintro ⟨y,⟨hy,ho⟩,he⟩
    exact ho (inside y hy he)
  filter_upwards [lim.eventually (cl.isOpen_compl.mem_nhds ne)] with i hi
  apply mem_interior_iff_mem_nhds.mp
  by_contra hn
  exact hi ⟨_,⟨hx i,hn⟩,rfl⟩

lemma move_to_curve {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {z : ι → σ → ℝ} (hz : ∀ i, z i ∈ S) (hz' : ∀ i, t i = eval (z i) f)
    {r : ι → ℕ} (hr : Tendsto r l atTop) (ht : Tendsto t l (𝓝[>] 0))
    {b : ι → ℝ} (hb : ∀ᶠ i in l, 0 ≤ b i)
    (beq : ∀ᶠ i in l, b i * (t i)^2 = eval (z i) (energy f))
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1) :
    ∃ (x : ι → σ → ℝ) (M : ℝ) (F : ι → ℝ),
      (∀ i j, |x i j| < M) ∧
      (∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) ∧
      (∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2) ∧
      Tendsto F l (𝓝 1) ∧ (∀ᶠ i in l, t i * F i = eval (x i) f) := by
  obtain ⟨v,hv⟩ := force_relations f
  choose x hx best using fun i => hs.exists_isMinOn (show S.Nonempty from ⟨_,hz i⟩)
    (smooth_poly (objective f v (t i))).continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (continuousOn_id' (s := S))
  let F (i : ι) := eval (x i) f / t i
  have tt := ht.mono_right nhdsWithin_le_nhds
  have small := small_penalty hs tt _ (smooth_poly (linear v)).continuous
  have cmp : ∀ᶠ i in l, (F i - 1)^2 ≤ 2*(t i)^2 ∧
      eval (x i) (energy f) ≤ (b i + 1)*(t i)^2 := by
    filter_upwards [small,hb,beq,bad,hr.eventually (eventually_ge_atTop 1),
      ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i h hi e o ni ti
    have hbest : eval (x i) (objective f v (t i)) ≤ eval (z i) (objective f v (t i)) :=
      best i (hz i)
    rw [objective_eval,objective_eval,← hz' i,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hbest
    exact comparison ni ti.1 ti.2.le hi o e (energy_nonneg f _) (h _ (hz i) _ (hx i)) hbest
  have hF : Tendsto F l (𝓝 1) := by
    have lim : Tendsto (fun i => 2*(t i)^2) l (𝓝 0) := by simpa using (tt.pow 2).const_mul 2
    have diff : Tendsto (fun i => F i-1) l (𝓝 0) := tendsto_zero_sq lim (cmp.mono fun _ h => h.1)
    simpa using diff.add_const 1
  have eq : ∀ᶠ i in l, t i * F i = eval (x i) f := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    exact mul_div_cancel₀ _ (ne_of_gt hi)
  have lim : Tendsto (fun i => eval (x i) f) l (𝓝 0) := by
    have q : Tendsto (fun i => t i * F i) l (𝓝 0) := by simpa using tt.mul hF
    exact q.congr' eq
  have int := eventually_inside hs f inside hx lim
  refine ⟨x,B+1,F,?_,?_,cmp.mono fun _ h => h.2,hF,eq⟩
  · intro i j
    have h := (norm_le_pi_norm (x i) j).trans (hB _ (hx i))
    exact h.trans_lt (lt_add_one B)
  · intro j
    obtain ⟨P,hn,kill⟩ := hv j
    exact ⟨P,hn,int.mono fun i hi => kill _ _ ((best i).isLocalMin hi)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- A power form of the polynomial gradient inequality on a compact
set with no boundary zeros. Equivalently, with g the squared length
of the gradient, g^(n) ≥ f^(2n−1) for small positive f. -/
theorem polynomial_gradient {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S) :
    ∃ n : ℕ, 0 < n ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ S, 0 < eval x f → eval x f < ε →
        1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f := by
  by_contra! h
  choose z hz pos lt bad using fun i : ℕ =>
    h (i+1) (Nat.succ_pos _) (1/((i:ℝ)+1)) (by positivity)
  let t (i : ℕ) := eval (z i) f
  let b (i : ℕ) := eval (z i) (energy f) / (t i)^2
  let r : ℕ → ℕ := fun i => i+1
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  have le : l ≤ atTop := Ultrafilter.of_le _
  have tt : Tendsto t atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (pos i).le) (fun i => (lt i).le)
  have ht : Tendsto t l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt.mono_left le,Eventually.of_forall pos⟩
  have hr : Tendsto r l atTop := (tendsto_add_atTop_nat 1).mono_left le
  have hb : ∀ᶠ i in l, 0 ≤ b i :=
    Eventually.of_forall fun _ => div_nonneg (energy_nonneg f _) (sq_nonneg _)
  have eq : ∀ᶠ i in l, b i*(t i)^2 = eval (z i) (energy f) :=
    Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne')
  have fail : ∀ᶠ i in l, b i ^ r i * t i < 1 := Eventually.of_forall bad
  obtain ⟨x,M,F,bound,rels,upper,lim,prod⟩ :=
    move_to_curve hs f inside hz (fun _ => rfl) hr ht hb eq fail
  obtain ⟨K,k,al,ap,fa,⟨A⟩⟩ := makeArc u ht
  exact A.no_bad hr f hb fail bound rels upper lim prod

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- A continuous descent scheme retracts onto its fixed points when
a nonnegative potential controls path length and vanishes at every
fixed point. No uniform rate of convergence is needed. -/
lemma descent_limit {E : Type} [MetricSpace E] [CompleteSpace E]
    (F : E → E) (V : E → ℝ) (hF : Continuous F) (hV : Continuous V)
    (nonneg : ∀ x, 0 ≤ V x)
    (decr : ∀ x, dist x (F x) ≤ V x - V (F x))
    (zero : ∀ x, F x = x → V x = 0) :
    ∃ R : E → E, Continuous R ∧ (∀ x, F (R x) = R x) ∧ ∀ x, F x = x → R x = x := by
  let a (x : E) (n : ℕ) := F^[n] x
  have step (x n) : a x (n+1) = F (a x n) := Function.iterate_succ_apply' _ _ _
  have along (x : E) (n m : ℕ) (h : n ≤ m) :
      dist (a x n) (a x m) ≤ V (a x n) - V (a x m) := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [step]
      exact (dist_triangle _ (a x m) _).trans (by linarith [decr (a x m)])
  have converges (x : E) : ∃ y, Tendsto (a x) atTop (𝓝 y) := by
    let d (n : ℕ) := V (a x n)
    have anti : Antitone d := fun n m h =>
      sub_nonneg.mp (dist_nonneg.trans (along x n m h))
    have lo : BddBelow (range d) := ⟨0,by rintro _ ⟨n,rfl⟩; exact nonneg _⟩
    have lim := tendsto_atTop_ciInf anti lo
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0' (fun n => d n - ⨅ i, d i)
    · intro n m h
      exact (along x n m h).trans (sub_le_sub_left (ciInf_le lo m) _)
    · simpa using lim.sub_const (⨅ i, d i)
  choose R lim using converges
  have fix (x : E) : F (R x) = R x := by
    have h := (hF.tendsto _).comp (lim x)
    have h' : Tendsto (fun n => F (a x n)) atTop (𝓝 (R x)) := by
      simpa only [Function.comp_def,step] using (lim x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h h'
  have bound (x : E) (n : ℕ) : dist (a x n) (R x) ≤ V (a x n) := by
    apply le_of_tendsto (tendsto_const_nhds.dist (lim x))
    filter_upwards [eventually_ge_atTop n] with m h
    exact (along x n _ h).trans (sub_le_self _ (nonneg _))
  refine ⟨R,?_,fix,?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have q := (hV.tendsto _).comp (lim x)
    rw [zero _ (fix x)] at q
    obtain ⟨n,h⟩ := (q.eventually (gt_mem_nhds (by linarith : 0 < ε/3))).exists
    change V (a x n) < ε/3 at h
    have c : Continuous (fun z => a z n) := hF.iterate n
    filter_upwards [((hV.comp c).tendsto x).eventually (gt_mem_nhds h),
      (c.tendsto x).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε/3))] with y hy hm
    change V (a y n) < ε/3 at hy
    change dist (a y n) (a x n) < ε/3 at hm
    have yb := (bound y n).trans_lt hy
    rw [dist_comm] at yb
    exact (dist_triangle4 (R y) (a y n) (a x n) (R x)).trans_lt
      (by linarith [(bound x n).trans_lt h])
  · intro x hx
    have h := bound x 0
    change dist x (R x) ≤ V x at h
    rw [zero x hx] at h
    exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def NeighbourhoodRetract {E : Type} [TopologicalSpace E] (Z : Set E) :=
  ∃ (U : Set E) (R : E → E), IsOpen U ∧ Z ⊆ U ∧ ContinuousOn R U ∧ MapsTo R U Z ∧
    ∀ x ∈ Z, R x = x

lemma descent_on {E : Type} [MetricSpace E] {K Z : Set E} (compact : IsCompact K)
    (start : Z ⊆ interior K) (F : E → E) (V : E → ℝ)
    (hF : Continuous F) (hV : Continuous V) (step : MapsTo F K K)
    (nonneg : ∀ x ∈ K, 0 ≤ V x) (decr : ∀ x ∈ K, dist x (F x) ≤ V x - V (F x))
    (stop : ∀ x ∈ K, F x = x → x ∈ Z) (zero : ∀ x ∈ Z, V x = 0) :
    NeighbourhoodRetract Z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let g : K → K := fun x => ⟨F x,step x.property⟩
  have hg : Continuous g := (hF.comp continuous_subtype_val).subtype_mk _
  have stop' (x : K) (e : g x = x) : x.val ∈ Z := stop _ x.property (congrArg Subtype.val e)
  obtain ⟨r,hr,hrfix,hrid⟩ := descent_limit g (fun x => V x.val) hg
    (hV.comp continuous_subtype_val) (fun x => nonneg _ x.property)
    (fun x => decr _ x.property) (fun x h => zero _ (stop' x h))
  let R : E → E := fun x => if h : x ∈ K then (r ⟨x,h⟩).val else x
  have hit (x) (h : x ∈ K) : R x = (r ⟨x,h⟩).val := dif_pos h
  have cr : ContinuousOn R K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : K.domRestrict R = fun x => (r x).val := funext fun x => hit _ x.property
    rw [eq]
    exact continuous_subtype_val.comp hr
  refine ⟨interior K,R,isOpen_interior,start,cr.mono interior_subset,?_,?_⟩
  · intro x h
    rw [hit _ (interior_subset h)]
    exact stop' _ (hrfix _)
  · intro x hx
    have hk := interior_subset (start hx)
    have d := decr _ hk
    rw [zero _ hx] at d
    have a : F x = x := (dist_eq_zero.mp (le_antisymm
      (d.trans (by linarith [nonneg _ (step hk)])) dist_nonneg)).symm
    have fix : g ⟨x,hk⟩ = ⟨x,hk⟩ := Subtype.ext a
    rw [hit x hk,hrid _ fix]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- Find a compact region at distance one from the zero set on
the outside, then shrink the sublevel to leave room for one step. -/
lemma compact_core {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (compact : IsCompact {x | f x = 0}) :
    ∃ S : Set E, IsCompact S ∧ {x | f x = 0} ⊆ interior S ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∀ x ∈ S, f x ≤ δ → ∀ y, ‖y-x‖ ≤ 1 → y ∈ S := by
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn
    (continuousOn_id' (s := {x | f x = 0}))
  let S := Metric.closedBall (0:E) (B+2)
  let V := Metric.ball (0:E) (B+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hv : IsOpen V := Metric.isOpen_ball
  have start : {x | f x = 0} ⊆ V := by
    intro x hx
    simp only [V,Metric.mem_ball,dist_zero_right]
    exact (bound _ hx).trans_lt (lt_add_one _)
  have sub : V ⊆ S := by
    intro x hx
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (by linarith))
  refine ⟨S,hs,start.trans (interior_maximal sub hv),?_⟩
  intro ε he
  have cl := ((hs.diff hv).image hf).isClosed
  have ne : (0:ℝ) ∈ (f '' (S \ V))ᶜ := by
    rintro ⟨x,⟨_,ho⟩,eq⟩
    exact ho (start eq)
  obtain ⟨d,hd,out⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds ne)
  refine ⟨min (d/2) (ε/2),by positivity,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x hx le y hy
  have xin : x ∈ V := by
    by_contra bad
    have small : f x ∈ Metric.ball (0:ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (nn x)]
      exact (le.trans (min_le_left _ _)).trans_lt (by linarith)
    exact out small ⟨_,⟨hx,bad⟩,rfl⟩
  simp only [V,Metric.mem_ball,dist_zero_right] at xin
  simp only [S,Metric.mem_closedBall,dist_zero_right]
  have a := norm_add_le (y-x) x
  rw [sub_add_cancel] at a
  linarith

lemma sublevel_start {E : Type} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f)
    {S : Set E} (hs : {x | f x = 0} ⊆ interior S) {δ : ℝ} (hd : 0 < δ) :
    {x | f x = 0} ⊆ interior (S ∩ {x | f x ≤ δ}) := by
  intro x hx
  rw [interior_inter]
  refine ⟨hs hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (hf.tendsto x).eventually (ge_mem_nhds (lt_of_eq_of_lt (show f x = 0 from hx) hd))

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Elementary uniform Taylor estimate between any two points of
a compact set. The proof simultaneously bounds first differences. -/
lemma compact_taylor {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ L Q : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧
      ∀ x ∈ S, ∀ y ∈ S, |eval y f - eval x f| ≤ L * ‖y-x‖ ∧
        |eval y f - eval x f - tangent x (y-x) f| ≤ Q * ‖y-x‖^2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,0,le_rfl,le_rfl,?_⟩
    intro x _ y _
    simp [tan_const]
  | add p q hp hq =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,R,hm,hr,bq⟩ := hq
    refine ⟨L+M,Q+R,add_nonneg hl hm,add_nonneg hu hr,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    obtain ⟨c,d⟩ := bq x hx y hy
    rw [map_add,map_add,tan_add,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
    exact ⟨(abs_add_le _ _).trans (add_le_add a c),(abs_add_le _ _).trans (add_le_add b d)⟩
  | mul_X p i hp =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn (smooth_poly p).continuous.continuousOn
    obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    refine ⟨L*|B|+|M|,Q*|B|+L,by positivity,by positivity,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    have c : |x i| ≤ |B| := (show |x i| ≤ B from hb x hx).trans (le_abs_self _)
    have d : |eval y p| ≤ |M| := (show |eval y p| ≤ M from hm y hy).trans (le_abs_self _)
    have e : |y i - x i| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) i
    have z : eval y (p * X i) - eval x (p * X i) =
        (eval y p - eval x p) * x i + eval y p * (y i - x i) := by
      rw [map_mul,map_mul,eval_X,eval_X]
      ring
    have r : eval y (p * X i) - eval x (p * X i) - tangent x (y-x) (p * X i) =
        (eval y p - eval x p - tangent x (y-x) p)*x i +
          (eval y p-eval x p)*(y i-x i) := by
      rw [z,tan_mul,tan_X,aeval_X,Pi.sub_apply,aeval_eq_eval]
      ring
    constructor
    · rw [z]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul a c (abs_nonneg _) (by positivity))
        (mul_le_mul d e (abs_nonneg _) (by positivity))).trans_eq (by ring)
    · rw [r]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul b c (abs_nonneg _) (by positivity))
        (mul_le_mul a e (abs_nonneg _) (by positivity))).trans_eq (by ring)

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def downhill (f : Pol σ) (x : σ → ℝ) (i : σ) := -eval x (pderiv i f)

lemma downhill_cont (f : Pol σ) : Continuous (downhill f) := by
  exact continuous_pi fun i => (smooth_poly (pderiv i f)).continuous.neg

lemma downhill_norm (f : Pol σ) (x : σ → ℝ) :
    ‖downhill f x‖^2 ≤ eval x (energy f) := by
  have le : ‖downhill f x‖ ≤ Real.sqrt (eval x (energy f)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    apply Real.le_sqrt_of_sq_le
    rw [downhill,norm_neg,Real.norm_eq_abs,sq_abs]
    exact energy_ge f x j
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt (energy_nonneg f x))

def update (f : Pol σ) (s : ℝ) (x : σ → ℝ) := x + s • downhill f x

lemma update_cont (f : Pol σ) (s : ℝ) : Continuous (update f s) :=
  continuous_id.add ((downhill_cont f).const_smul s)

lemma update_len (f : Pol σ) {s : ℝ} (hs : 0 < s) (x : σ → ℝ) :
    ‖update f s x - x‖ = s * ‖downhill f x‖ := by
  rw [update,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

lemma update_cost (f : Pol σ) (s : ℝ) (x : σ → ℝ) :
    tangent x (update f s x - x) f = -(s * eval x (energy f)) := by
  rw [update,add_sub_cancel_left,tangent,energy_eval,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,downhill,aeval_eq_eval,smul_eq_mul]
  ring

/-- Take one common step small enough for all starting points in S.
When the endpoint also belongs to S the Taylor bound applies. -/
lemma step_size {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ S, ‖update f s x - x‖ ≤ 1 ∧
      (update f s x ∈ S → s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f)) := by
  obtain ⟨_,Q,_,hq,err⟩ := compact_taylor hs f
  obtain ⟨B,bound⟩ := hs.exists_bound_of_continuousOn (downhill_cont f).continuousOn
  let s := 1/(1+|B|+2*Q)
  have h : 0 < s := by unfold s; positivity
  have sml : 2*Q*s ≤ 1 := by
    unfold s
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  refine ⟨s,h,fun x hx => ⟨?_,?_⟩⟩
  · rw [update_len f h]
    apply (mul_le_mul_of_nonneg_left (bound x hx) h.le).trans
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [le_abs_self B]
  · intro hy
    have e := (abs_le.mp (err x hx _ hy).2).2
    rw [update_cost,update_len f h,mul_pow] at e
    have a := downhill_norm f x
    have b := energy_nonneg f x
    linear_combination 2 * e + 2 * Q * s^2 * a + s * eval x (energy f) * sml

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def radius (n : ℕ) (y : ℝ) := y ^ (((2*n : ℕ) : ℝ)⁻¹)

def budget (n : ℕ) (y : ℝ) := 2 * ((2*n : ℕ) : ℝ) * radius n y

lemma budget_cont (n : ℕ) : Continuous (budget n) := by
  exact continuous_const.mul (Real.continuous_rpow_const (by positivity))

lemma budget_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ budget n y := by
  unfold budget radius
  positivity

lemma budget_zero {n : ℕ} (hn : 0 < n) : budget n 0 = 0 := by
  have h : 0 < (((2*n : ℕ) : ℝ)⁻¹) := by positivity
  rw [budget,radius,Real.zero_rpow h.ne',mul_zero]

lemma radius_pow {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (radius n y)^(2*n) = y := Real.rpow_inv_natCast_pow hy (by positivity)

lemma power_drop {A B : ℝ} (b : 0 ≤ B) (h : B ≤ A) (m : ℕ) :
    (A^m-B^m)*A ≤ (m:ℝ)*(A-B)*A^m := by
  have a := b.trans h
  induction m with
  | zero => simp
  | succ m ih =>
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b h m)
      (mul_nonneg (sub_nonneg.mpr h) a)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination A * ih + e

lemma reach {n : ℕ} (hn : 0 < n) {y g w : ℝ}
    (hy : 0 < y) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 1 ≤ (g/y^2)^n * y) :
    w*y ≤ radius n y * g := by
  have sq : y^2 ≤ (radius n y)^2 * g := by
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (sq_nonneg _) hg)
    rw [mul_pow,← pow_mul (radius n y),radius_pow hn hy.le,mul_comm y]
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at grad
    exact grad
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (show 0 ≤ radius n y from Real.rpow_nonneg hy.le _) hg)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul hw sq (sq_nonneg _) hg).trans_eq (by ring)

/-- The same fixed step controls both descent and distance. -/
lemma budget_drop {n : ℕ} (hn : 0 < n) {y z g w s : ℝ}
    (hs : 0 < s) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 0 < y → 1 ≤ (g/y^2)^n * y)
    (drop : s*g ≤ 2*(y-z)) :
    s*w ≤ budget n y - budget n z := by
  have h : z ≤ y := by linarith [mul_nonneg hs.le hg]
  rcases hy.eq_or_lt with e | pos
  · have z0 := hz.antisymm (h.trans e.ge)
    have g0 : g = 0 := by
      apply le_antisymm _ hg
      apply le_of_mul_le_mul_left _ hs
      linarith
    have w0 : w = 0 := by nlinarith
    rw [← e,← z0,w0,mul_zero,sub_self]
  have ab : radius n z ≤ radius n y := Real.rpow_le_rpow hz h (by positivity)
  have d := power_drop (show 0 ≤ radius n z from Real.rpow_nonneg hz _) ab (2*n)
  rw [radius_pow hn hz,radius_pow hn hy] at d
  have a : 0 ≤ radius n y := Real.rpow_nonneg hy _
  apply le_of_mul_le_mul_right _ pos
  unfold budget
  linear_combination s * reach hn pos hg hw (grad pos) + radius n y * drop + 2*d

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Neighbourhood retraction of any compact zero locus of a
nonnegative real polynomial in finitely many real coordinates. -/
theorem polynomial_retract (f : Pol σ) (nn : ∀ x, 0 ≤ eval x f)
    (compact : IsCompact {x | eval x f = 0}) :
    NeighbourhoodRetract {x | eval x f = 0} := by
  have cf := (smooth_poly f).continuous
  obtain ⟨S,hs,start,room⟩ := compact_core cf nn compact
  obtain ⟨n,hn,ε,he,grad⟩ := polynomial_gradient hs f (fun _ _ h => start h)
  obtain ⟨δ,hd,de,inner⟩ := room ε he
  obtain ⟨s,h,step⟩ := step_size hs f
  let K := S ∩ {x | eval x f ≤ δ}
  have hk : IsCompact K := hs.inter_right (isClosed_le cf continuous_const)
  have loss (x : σ → ℝ) (hx : x ∈ K) : update f s x ∈ K ∧
      s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f) := by
    have hy := inner x hx.1 hx.2 (update f s x) (step x hx.1).1
    have e := (step x hx.1).2 hy
    have le : eval x f ≤ δ := hx.2
    exact ⟨⟨hy,by show eval (update f s x) f ≤ δ; linarith [mul_nonneg h.le (energy_nonneg f x)]⟩,e⟩
  have power (x) (hx : x ∈ K) (pos : 0 < eval x f) :
      1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f :=
    grad x hx.1 pos (lt_of_le_of_lt hx.2 de)
  refine descent_on hk (sublevel_start cf start hd) (update f s) (fun x => budget n (eval x f))
    (update_cont f s) ((budget_cont n).comp cf) (fun x hx => (loss x hx).1)
    (fun x _ => budget_nonneg _ (nn x)) ?_ ?_ ?_
  · intro x hx
    rw [dist_comm,dist_eq_norm,update_len f h]
    exact budget_drop hn h (nn _) (nn _) (energy_nonneg _ _) (downhill_norm _ _)
      (power x hx) (loss x hx).2
  · intro x hx fixed
    have d := (loss x hx).2
    rw [fixed,sub_self,mul_zero] at d
    have g0 : eval x (energy f) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right d h) (energy_nonneg _ _)
    change eval x f = 0
    by_contra ne
    have p := power x hx (lt_of_le_of_ne (nn x) (Ne.symm ne))
    rw [g0,zero_div,zero_pow hn.ne',zero_mul] at p
    exact zero_lt_one.not_ge p
  · intro x hx
    change eval x f = 0 at hx
    rw [hx,budget_zero hn]

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- The real ideal of all polynomials vanishing on Z. -/
def vanishes (Z : Set (σ → ℝ)) : Ideal (Pol σ) :=
  ⨅ z : Z, RingHom.ker (eval z.val)

omit [Fintype σ] in
lemma mem_vanishes {Z : Set (σ → ℝ)} {p : Pol σ} :
    p ∈ vanishes Z ↔ ∀ z ∈ Z, eval z p = 0 := by
  simp only [vanishes,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

/-- Real polynomial separation suffices. A finite set of generators
is combined into one nonnegative polynomial. -/
lemma algebraic_retract {Z : Set (σ → ℝ)} (compact : IsCompact Z)
    (sep : ∀ x, (∀ p ∈ vanishes Z, eval x p = 0) → x ∈ Z) :
    NeighbourhoodRetract Z := by
  classical
  obtain ⟨s,hs⟩ := (vanishes Z).fg_of_isNoetherianRing
  let f := ∑ p ∈ s, p^2
  have e (x) : eval x f = ∑ p ∈ s, (eval x p)^2 := by
    simp only [f,map_sum,map_pow]
  have he : Z = {x | eval x f = 0} := by
    ext x
    rw [mem_ofPred_eq,e]
    constructor
    · intro hx
      refine Finset.sum_eq_zero fun p hp => ?_
      have h : p ∈ vanishes Z := hs ▸ Ideal.subset_span (show p ∈ (s : Set (Pol σ)) from hp)
      rw [mem_vanishes.mp h x hx,sq,zero_mul]
    · intro h
      have zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p _ => sq_nonneg (eval x p))).mp h
      have sub : vanishes Z ≤ RingHom.ker (eval x) := by
        rw [← hs]
        apply Ideal.span_le.mpr
        intro p hp
        exact sq_eq_zero_iff.mp (zero p hp)
      exact sep x (fun p hp => sub hp)
  rw [he] at compact ⊢
  exact polynomial_retract f (fun x => by
    rw [e]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _) compact

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} 

def RealPoly (f : (σ → ℝ) → ℝ) : Prop := ∃ p : Pol σ, ∀ x, eval x p = f x

def ComplexPoly (f : (σ → ℝ) → ℂ) : Prop :=
  RealPoly (fun x => (f x).re) ∧ RealPoly (fun x => (f x).im)

namespace RealPoly

lemma const (c : ℝ) : RealPoly (σ := σ) (fun _ => c) := ⟨C c,fun _ => eval_C c⟩

lemma coord (i : σ) : RealPoly (fun x => x i) := ⟨X i,fun _ => eval_X _⟩

variable {f g : (σ → ℝ) → ℝ}

lemma add (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

lemma sub (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

lemma mul (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

lemma neg (h : RealPoly f) : RealPoly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩

end RealPoly

namespace ComplexPoly
variable {f g : (σ → ℝ) → ℂ}

lemma const (c : ℂ) : ComplexPoly (σ := σ) (fun _ => c) :=
  ⟨RealPoly.const c.re,RealPoly.const c.im⟩

lemma add (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x + g x) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

lemma sub (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x - g x) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

lemma conj (h : ComplexPoly f) : ComplexPoly (fun x => star (f x)) :=
  ⟨h.1,h.2.neg⟩

lemma mul (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x * g x) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → (σ → ℝ) → ℂ} (h : ∀ i, ComplexPoly (f i)) :
    ComplexPoly (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, ComplexPoly (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma compose {ι : Type} {z : (σ → ℝ) → ι → ℂ}
    (h : ∀ i, ComplexPoly (fun x => z x i)) (p : MvPolynomial ι ℂ) :
    ComplexPoly (fun x => eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (h i)
end ComplexPoly

/-- Real coordinates for all complex entries, independently. -/
def flatten (z : σ → ℂ) : σ ⊕ σ → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

def unpack (x : σ ⊕ σ → ℝ) (i : σ) : ℂ := ⟨x (.inl i),x (.inr i)⟩

@[simp] lemma unpack_flatten (z : σ → ℂ) : unpack (flatten z) = z := rfl

@[simp] lemma flatten_unpack (x : σ ⊕ σ → ℝ) : flatten (unpack x) = x := by
  funext i
  cases i <;> rfl

lemma unpack_poly (i : σ) : ComplexPoly (fun x => unpack x i) :=
  ⟨RealPoly.coord (σ := σ ⊕ σ) (.inl i),RealPoly.coord (σ := σ ⊕ σ) (.inr i)⟩

lemma flatten_cont : Continuous (flatten (σ := σ)) := by
  apply continuous_pi
  rintro (i|i)
  · exact Complex.continuous_re.comp (continuous_apply i)
  · exact Complex.continuous_im.comp (continuous_apply i)

lemma unpack_cont : Continuous (unpack (σ := σ)) := by
  apply continuous_pi
  intro i
  have e : (fun x : σ ⊕ σ → ℝ => unpack x i) =
      (fun x : σ ⊕ σ → ℝ => (x (.inl i) : ℂ) + (x (.inr i) : ℂ) * Complex.I) := by
    funext x
    exact (Complex.re_add_im (unpack x i)).symm
  rw [e]
  fun_prop

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

lemma complex_retract {Z : Set (σ → ℂ)} (compact : IsCompact Z)
    (sep : ∀ x : σ ⊕ σ → ℝ, (∀ F, ComplexPoly F →
      (∀ z ∈ Z, F (flatten z) = 0) → F x = 0) → unpack x ∈ Z) :
    NeighbourhoodRetract Z := by
  have real : NeighbourhoodRetract (flatten '' Z) := by
    apply algebraic_retract (compact.image flatten_cont)
    intro x hx
    refine ⟨unpack x,sep x ?_,flatten_unpack x⟩
    rintro F ⟨⟨p,hp⟩,⟨q,hq⟩⟩ z
    have vp : p ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hp,z a ha,Complex.zero_re]
    have vq : q ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hq,z a ha,Complex.zero_im]
    exact Complex.ext ((hp x).symm.trans (hx p vp)) ((hq x).symm.trans (hx q vq))
  obtain ⟨U,r,op,start,cont,hit,fix⟩ := real
  refine ⟨flatten ⁻¹' U,fun x => unpack (r (flatten x)),op.preimage flatten_cont,
    fun x hx => start ⟨x,hx,rfl⟩,?_,?_,?_⟩
  · exact unpack_cont.comp_continuousOn (cont.comp flatten_cont.continuousOn (fun _ h => h))
  · intro x hx
    obtain ⟨a,ha,e⟩ := hit (show flatten x ∈ U from hx)
    simp only [← e,unpack_flatten]
    exact ha
  · intro x hx
    simp only [fix _ ⟨x,hx,rfl⟩,unpack_flatten]

end
end TameCurve

/-!
The compactness argument below is from my proof of R3.H2.R1.H2,
adapting @tharunekam, @AnilAlapati and @matthewalbert-tech.
-/

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

open PairCompact OMA.S_wp_hodge_conjecture

variable {n : ℕ}

def column (x : HSpace n) (k i : Fin (n+1)) := x (i,k)

lemma col_proj (z : Fin (n+1) → ℂ) (k : Fin (n+1)) :
    column (projPt z) k = (star (z k) / (∑ i, z i * star (z i))) • z := by
  funext i
  simp only [column,projPt,Pi.smul_apply,smul_eq_mul]
  ring

lemma trace_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ∑ i, projPt z (i,i) = 1 := by
  simp only [projPt,div_eq_mul_inv]
  rw [← Finset.sum_mul,mul_inv_cancel₀ (normSum_ne_zero' hz)]

lemma col_identity (z : Fin (n+1) → ℂ) (i j k : Fin (n+1)) :
    projPt z (i,k) * star (projPt z (j,k)) = projPt z (i,j)*projPt z (k,k) := by
  have e : star (∑ i, z i * star (z i)) = ∑ i, z i * star (z i) := by
    rw [star_sum]
    simp only [star_mul,star_star]
  simp only [projPt,star_div₀,e,star_mul,star_star]
  ring

lemma recover_column {x : HSpace n} (tr : ∑ i, x (i,i) = 1)
    (eq : ∀ i j k, x (i,k)*star (x (j,k)) = x (i,j)*x (k,k)) :
    ∃ k, column x k ≠ 0 ∧ projPt (column x k) = x := by
  obtain ⟨k,nk⟩ : ∃ k, x (k,k) ≠ 0 := by
    by_contra! h
    simp [h] at tr
  have den : ∑ i, column x k i * star (column x k i) = x (k,k) := by
    simp only [column,eq,← Finset.sum_mul,tr,one_mul]
  refine ⟨k,fun h => nk (congrFun h k),?_⟩
  funext ij
  rw [projPt,den,column,column,eq,mul_div_cancel_right₀ _ nk]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

open OMA.S_wp_hodge_conjecture PairCompact MvPolynomial

/-- All projective algebraic sets in the statement's projector model
have an ordinary open neighbourhood retraction, including singular,
reducible and empty ones. -/
theorem projective_retract {n : ℕ} {Z : Set (HSpace n)} (h : ProjAlg n Z) :
    NeighbourhoodRetract Z := by
  apply complex_retract (projective_compact h)
  intro x pass
  obtain ⟨S,hom,eq⟩ := h
  have tr : ∑ i, unpack x (i,i) = 1 := by
    apply sub_eq_zero.mp
    apply pass (fun y => (∑ i, unpack y (i,i)) - (1:ℂ))
    · exact (ComplexPoly.sum (f := fun i y => unpack y (i,i))
        (fun i => unpack_poly _)).sub (ComplexPoly.const _)
    · intro z hz
      obtain ⟨w,hw,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (trace_proj hw)
  have quadratic (i j k) : unpack x (i,k) * star (unpack x (j,k)) =
      unpack x (i,j) * unpack x (k,k) := by
    apply sub_eq_zero.mp
    apply pass (fun y => unpack y (i,k) * star (unpack y (j,k)) -
      unpack y (i,j) * unpack y (k,k))
    · exact ((unpack_poly _).mul (unpack_poly _).conj).sub ((unpack_poly _).mul (unpack_poly _))
    · intro z hz
      obtain ⟨w,_,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (col_identity w i j k)
  obtain ⟨k,nk,hk⟩ := recover_column tr quadratic
  apply (eq _).mpr
  refine ⟨_,nk,hk,?_⟩
  intro p hp
  apply pass (fun y => eval (column (unpack y) k) p)
  · exact ComplexPoly.compose (z := fun y => column (unpack y) k)
      (fun i => unpack_poly (i,k)) _
  · intro z hz
    obtain ⟨w,_,rfl,kill⟩ := (eq z).mp hz
    obtain ⟨d,hd⟩ := hom p hp
    rw [unpack_flatten,col_proj,eval_smul hd,kill p hp,mul_zero]

end
end TameCurve

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def segment {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) := s p.1 + p.2.val 1 • (q p.1 - s p.1)

lemma segment_cont {n : ℕ} (s : Simplex n E) {q : BarySimplex n → E} (hq : Continuous q) :
    Continuous (segment s q) := by
  have a : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have b := s.continuous.comp (continuous_fst (Y := BarySimplex 1))
  exact b.add (a.smul ((hq.comp continuous_fst).sub b))

lemma segment_near {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) :
    dist (segment s q p) (s p.1) ≤ dist (q p.1) (s p.1) := by
  rw [segment,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (p.2.property.1 _),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (_root_.stdSimplex.le_one _ _)

lemma segment_zero {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 0) = s x := by
  simp [segment]

lemma segment_one {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 1) = q x := by
  simp [segment]

/-- A face-compatible change of the parameterized simplex that stays
near its input can be followed by a local retraction. -/
lemma close_push {X U : Set E} {R : E → E} (cont : ContinuousOn R U)
    (hit : Set.MapsTo R U X) (fix : ∀ x ∈ X, R x = x)
    {ρ : ℝ} (tube : Metric.thickening ρ X ⊆ U)
    (G : (n : ℕ) → Simplex n E → Prop)
    (q : (n : ℕ) → Simplex n E → BarySimplex n → E)
    (f : (n : ℕ) → Simplex n E → Simplex n E)
    (inside : ∀ n s, G n s → ∀ x, s x ∈ X)
    (cq : ∀ n s, G n s → Continuous (q n s))
    (near : ∀ n s, G n s → ∀ x, dist (q n s x) (s x) < ρ)
    (faces : ∀ n s, G (n+1) s → ∀ i, G n (simplexFace s i) ∧
      ∀ x, q (n+1) s (_root_.stdSimplex.map i.succAbove x) = q n (simplexFace s i) x)
    (last : ∀ n s, G n s → ∀ x, R (q n s x) = f n s x)
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    ∃ b, ChainIn X b ∧ edge j b = c - push f j c := by
  classical
  have ok (n s) (h : G n s) (p) : segment s (q n s) p ∈ U :=
    tube (Metric.mem_thickening_iff.mpr ⟨_,inside n s h p.1,
      (segment_near s (q n s) p).trans_lt (near n s h p.1)⟩)
  let H : Motion E := fun n s =>
    if h : G n s then ⟨R ∘ segment s (q n s),
      cont.comp_continuous (segment_cont s (cq n s h)) (ok n s h)⟩
    else ⟨fun p => s p.1,s.continuous.comp continuous_fst⟩
  have run (n s) (h : G n s) (p) : H n s p = R (segment s (q n s) p) := by
    simp only [H,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  refine ⟨sweep H j c,sweep_inside H ?_,sweep_bound G H f ?_ ?_ ?_ c hc good⟩
  · intro s hs p
    rw [run _ _ (good s hs)]
    exact hit (ok j s (good s hs) p)
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 0) = s x
    rw [run _ _ h,segment_zero,fix _ (inside n s h x)]
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 1) = f n s x
    rw [run _ _ h,segment_one,last n s h]
  · intro n s h i x r
    obtain ⟨hi,e⟩ := faces n s h i
    rw [run _ _ h,run _ _ hi]
    simp only [segment,e]
    rfl

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open TameCurve Set Filter
open scoped Topology

/-- The same ambient open set works for every degree. On it each
cycle of X is homologous in X to a cycle carried by T. -/
lemma near_move {X T : Set E} (hx : IsCompact X) (tx : T ⊆ X)
    (rx : NeighbourhoodRetract X) (rt : NeighbourhoodRetract T) :
    ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ (j : ℕ) (c : Chain j E), ChainIn (X ∩ V) c → IsCycle c →
      ∃ a : Chain j E, ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ edge j b = c - a := by
  classical
  obtain ⟨U,R,op,xU,rc,rh,rf⟩ := rx
  obtain ⟨D,P,od,td,pc,ph,pf⟩ := rt
  obtain ⟨ρ,pos,tube⟩ := hx.exists_thickening_subset_open op xU
  let V := interior {x | x ∈ D ∧ dist (P x) x < ρ}
  have start : T ⊆ V := by
    intro x hx'
    apply mem_interior_iff_mem_nhds.mpr
    have csr := pc.continuousAt (od.mem_nhds (td hx'))
    have f : ContinuousAt (fun y => dist (P y) y) x := csr.dist continuousAt_id
    have d : dist (P x) x < ρ := by rw [pf x hx',dist_self]; exact pos
    exact inter_mem (od.mem_nhds (td hx')) (f.eventually (gt_mem_nhds d))
  let G := fun n (s : Simplex n E) => ∀ t, s t ∈ X ∩ V
  have good (n s) (h : G n s) (t) : s t ∈ D ∧ dist (P (s t)) (s t) < ρ :=
    show s t ∈ {x | x ∈ D ∧ dist (P x) x < ρ} from interior_subset (h t).2
  have cP (n s) (h : G n s) : Continuous (P ∘ s) :=
    pc.comp_continuous s.continuous (fun t => (good _ _ h t).1)
  let f : (n : ℕ) → Simplex n E → Simplex n E := fun n s =>
    if h : G n s then ⟨P ∘ s,cP n s h⟩ else s
  have e (n s) (h : G n s) (t) : f n s t = P (s t) := by
    simp only [f,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  refine ⟨V,isOpen_interior,start,?_⟩
  intro j c hc cyc
  obtain ⟨b,hb,eq⟩ := close_push rc rh rf tube G
    (fun _ s => P ∘ s) f
    (fun _ _ h t => (h t).1) cP (fun n s h t => (good _ _ h t).2)
    (fun n s h i => ⟨fun t => h (_root_.stdSimplex.map i.succAbove t),fun _ => rfl⟩)
    (fun n s h t => (rf _ (tx (ph (good _ _ h t).1))).trans (e _ _ h t).symm)
    c cyc hc
  refine ⟨push f j c,?_,moved_cycle cyc eq,b,hb,eq⟩
  refine carry (push f j) c (fun s : Simplex j E => ∀ t, s t ∈ T) ?_
  intro s hs
  rw [push_one]
  apply on_single (fun s : Simplex j E => ∀ t, s t ∈ T)
  intro t
  rw [e _ _ (hc s hs)]
  exact ph (good _ _ (hc s hs) t).1

theorem projective_near {n : ℕ} {X T : Set (HSpace n)} (hx : ProjAlg n X)
    (tx : T ⊆ X) (ht : ProjAlg n T) :
    ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ (j : ℕ) (c : Chain j (HSpace n)),
      ChainIn (X ∩ V) c → IsCycle c →
      ∃ a : Chain j (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ edge j b = c - a :=
  near_move (PairCompact.projective_compact hx) tx (projective_retract hx) (projective_retract ht)

end
end WordPrism

theorem Route02.near : Route02.Sliced.H3 := by
  intro n d X hx T tx ht j L closed kill
  obtain ⟨V,op,start,move⟩ := WordPrism.projective_near hx.1 tx ht
  refine ⟨V,op,start,?_⟩
  intro c hc cyc
  obtain ⟨a,ha,_,b,hb,eq⟩ := move j c hc cyc
  have h : L (WordPrism.edge j b) = 0 := closed b hb
  rwa [eq,map_sub,kill a ha,sub_zero] at h
end

-- LineSliceDefs
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

-- The three face maps and their specifications are adapted from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee8873138d3129fdfacd600c20a84fe8de539ba0/reductions/wp-hodge-conjecture.R2.H3.R3.lean#L1493-L1526
def capFront : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
def capBack : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
def capOp : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (capFront p t d s) 1)) • Finsupp.single (capBack p t d s) (1 : ℚ)
lemma capFront_spec : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), capFront p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
lemma capBack_spec : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), capBack p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
lemma capOp_spec : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    capOp p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (capFront p t d s) 1)) • Finsupp.single (capBack p t d s) (1 : ℚ) := by
    intros
    simp only [capOp,Finsupp.linearCombination_single,one_smul]

end Route02.Line
end
end

-- LineSliceCap
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open SegreTools.Projective
variable {n N d j k t : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (e : Fin (n+1) × Fin 2 ≃ Fin (N+1))

def pickAlpha := alpha.comp (push (lineProj e) 2)

theorem read_cap (c : Chain (t+2) (HSpace N)) :
    readLine e t c = push (sourceProj e) t (capOp 2 t rfl (pickAlpha e) c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b h k => by simp only [map_add,h,k]) ?_
  intro s q
  have hs : Finsupp.single s q = q • Finsupp.single s (1:ℚ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [hs,map_smul,map_smul,map_smul,read_single,one_smul,capOp_spec,map_smul,
    push_single,pickAlpha,LinearMap.comp_apply,push_single]
  rfl

lemma pick_closed (hl : MapsTo (lineProj e) Y (line 1))
    (b : Chain 3 (HSpace N)) (hb : ChainIn Y b) :
    pickAlpha e (boundary 2 b) = 0 := by
  rw [pickAlpha,LinearMap.comp_apply,← push_boundary]
  exact alpha_boundary _ (push_in _ hl hb)

theorem read_boundary (hx : MapsTo (sourceProj e) Y X)
    (hl : MapsTo (lineProj e) Y (line 1)) {b : Chain (t+2+1) (HSpace N)}
    (hb : ChainIn Y b) :
    ∃ v, ChainIn X v ∧ boundary t v = readLine e t (boundary (t+2) b) := by
  obtain ⟨inY,h⟩ := Sliced.cap_filling capFront_spec capBack_spec capOp_spec
    (pickAlpha e) (pick_closed e hl) hb
      (show boundary (t+2) b = boundary (t+2) b - 0 by rw [sub_zero])
  refine ⟨_,push_in (sourceProj e) hx inY,?_⟩
  rw [push_boundary,h,map_zero,sub_zero,read_cap]

end Route02.Line
end
end

-- LineStepData
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open SegreTools.Projective
variable {n N d j k t : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (e : Fin (n+1) × Fin 2 ≃ Fin (N+1))

structure Pad (X : Set (HSpace n)) (Y : Set (HSpace N)) (d : ℕ) : Prop where
  src : SmoothProj n d X
  dst : SmoothProj N (d+1) Y
  rep : ∀ y, y ∈ Y ↔ ∃ x ∈ X, ∃ v ∈ line 1, segMap e (x,v) = y
  trace : ∀ k : ℕ, ∀ Z ⊆ Y, SmallSupport N k Z → SmallSupport n k (sourceProj e '' Z)

lemma proj_mem {A : Set (HSpace n)} (h : ProjAlg n A) : A ⊆ line n := by
  obtain ⟨_,_,q⟩ := h
  intro x hx
  obtain ⟨z,hz,he,_⟩ := (q x).mp hx
  exact ⟨z,hz,he⟩

lemma pad_exists (h : SmoothProj n d X) :
    ∃ (N : ℕ) (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) (Y : Set (HSpace N)), Pad e X Y d := by
  obtain ⟨N,l,Z,hZ,rep,tr⟩ := Route02.padding n d X h
  refine ⟨N,l,Z,h,hZ,?_,tr⟩
  intro y
  rw [rep]
  constructor
  · rintro ⟨x,hx,v,hv,e⟩
    refine ⟨x,hx,_,⟨v,hv,rfl⟩,?_⟩
    funext p
    obtain ⟨⟨⟨i,j⟩,⟨a,b⟩⟩,rfl⟩ := (l.prodCongr l).surjective p
    exact (seg_coord l x (projPt v) i j a b).trans (e i j a b).symm
  · rintro ⟨x,hx,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨x,hx,v,hv,seg_coord l _ _⟩

variable {e}
lemma Pad.into (p : Pad e X Y d) : MapsTo (segMap e) (X ×ˢ line 1) Y :=
  fun y hy => (p.rep _).mpr ⟨_,hy.1,_,hy.2,rfl⟩

lemma Pad.first (p : Pad e X Y d) : MapsTo (sourceProj e) Y X := by
  intro y hy
  obtain ⟨x,hx,v,hv,rfl⟩ := (p.rep _).mp hy
  rwa [source_left e _ hv]

lemma Pad.second (p : Pad e X Y d) : MapsTo (lineProj e) Y (line 1) := by
  intro y hy
  obtain ⟨x,hx,v,hv,rfl⟩ := (p.rep _).mp hy
  rwa [line_left e (proj_mem p.src.1 hx)]

lemma Pad.components (p : Pad e X Y d) (y : HSpace N) (hy : y ∈ Y) :
    ∃ (z : Vec n) (w : Vec 1), z ≠ 0 ∧ w ≠ 0 ∧
      projPt (tensorVec e z w) = y ∧ projPt z ∈ X ∧ sourceProj e y = projPt z ∧
      lineProj e y = projPt w := by
  obtain ⟨x,hx,v,hv,rfl⟩ := (p.rep _).mp hy
  obtain ⟨z,hz,rfl⟩ := proj_mem p.src.1 hx
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨z,w,hz,hw,(seg_formula e z w).symm,hx,source_left e _ ⟨w,hw,rfl⟩,
    line_left e ⟨z,hz,rfl⟩ _⟩

end Route02.Line
end
end

-- LineSliceTransfer
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open SegreTools.Projective
variable {n N d j k t : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable {e : Fin (n+1) × Fin 2 ≃ Fin (N+1)}

def Supported (X : Set (HSpace n)) (k : ℕ) (c : Chain t (HSpace n)) : Prop :=
  ∃ Z ⊆ X, SmallSupport n k Z ∧ ∃ a, ChainIn Z a ∧ IsCycle a ∧
    ∃ b, ChainIn X b ∧ boundary t b = c - a

theorem Pad.read_small (p : Pad e X Y d) {Z : Set (HSpace N)} (hz : Z ⊆ Y)
    (hZ : SmallSupport N (k+1) Z)
    {c : Chain (t+2) (HSpace N)} (hc : ChainIn Z c) (zc : IsCycle c) :
    Supported X k (readLine e t c) := by
  have full (z : Vec n) (w : Vec 1) (hne : z ≠ 0) (_ : w ≠ 0) :
      lineProj e (projPt (tensorVec e z w)) = projPt w := by
    rw [← seg_formula,line_left e (x:=projPt z) ⟨z,hne,rfl⟩]
  obtain ⟨T,l,sub,small,pts⟩ := Sliced.fibre_choice p.src.1 hZ e (sourceProj e)
    (lineProj e) (fun y hy => p.components y (hz hy)) full
  obtain ⟨v,hv,zv,b,hb,eb⟩ := Sliced.slice_cap Route02.subdivide Route02.near
    capFront_spec capBack_spec capOp_spec p.src sub small.1 (sourceProj e) (lineProj e)
      l pts alpha alpha_boundary hc zc
  refine ⟨T,sub,small,v,hv,zv,b,hb,?_⟩
  rw [read_cap]
  exact eb

theorem Pad.read_support (p : Pad e X Y d)
    {c : Chain (t+2) (HSpace N)} (hc : Supported Y (k+1) c) :
    Supported X k (readLine e t c) := by
  obtain ⟨Z,hZ,sZ,u,hu,zu,b,hb,eb⟩ := hc
  obtain ⟨T,hT,sT,v,hv,zv,w,hw,ew⟩ := p.read_small hZ sZ hu zu
  obtain ⟨r,hr,er⟩ := read_boundary e p.first p.second hb
  refine ⟨T,hT,sT,v,hv,zv,r+w,chainIn_add hr hw,?_⟩
  rw [map_add,er,eb,map_sub,ew]
  abel

theorem Pad.reflects (p : Pad e X Y d) {c : Chain t (HSpace n)} (hc : ChainIn X c)
    (h : Supported Y (k+1) (spread (segMap e) t c)) : Supported X k c := by
  have q := p.read_support h
  rwa [read_spread e (chainIn_mono (proj_mem p.src.1) hc)] at q

end Route02.Line
end
end

-- LineStepChart
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
variable {n N d D j k t : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {e : Fin (n+1) × Fin 2 ≃ Fin (N+1)}

def Good (X : Set (HSpace n)) (d k : ℕ) (c : Chain (2*k) (HSpace n)) : Prop :=
  ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ β, OffDiagonalTest X d k β → period β c = 0

def ChartMap (X : Set (HSpace n)) (Y : Set (HSpace N))
    (J : HSpace n →L[ℝ] HSpace N) (Q : HChartSpace d →L[ℂ] HChartSpace D) : Prop :=
  MapsTo J X Y ∧
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Vec n), HolLiftInto X U g →
    ∃ (U' : Set (HChartSpace D)) (G : HChartSpace D → Vec N),
      HolLiftInto Y U' G ∧ MapsTo Q U U' ∧ ∀ x, chart G (Q x) = J (chart g x)

variable {J : HSpace n →L[ℝ] HSpace N} {Q : HChartSpace d →L[ℂ] HChartSpace D}

lemma ChartMap.pull (hj : ChartMap X Y J Q) {β : AmbientForm (HSpace N) (2*k)}
    (hb : OffDiagonalTest Y D k β) :
    OffDiagonalTest X d k (fun z => (β (J z)).compContinuousLinearMap J) := by
  obtain ⟨sm,a,b,tot,ne,test⟩ := hb
  refine ⟨smooth_pull _ sm,a,b,tot,ne,?_⟩
  intro U g hg x hx
  obtain ⟨U',G,hG,hu,hq⟩ := hj.2 U g hg
  have dg : DifferentiableAt ℝ (chart g) x := lift_differentiable hg hx
  have dG : DifferentiableAt ℝ (chart G) (Q x) := lift_differentiable hG (hu hx)
  have dQ : HasFDerivAt Q (Q.restrictScalars ℝ) x := Q.hasFDerivAt.restrictScalars ℝ
  have formula (v : HChartSpace d) :
      fderiv ℝ (chart G) (Q x) (Q v) = J (fderiv ℝ (chart g) x v) := by
    have h : chart G ∘ Q = J ∘ chart g := funext hq
    have e := congrArg (fun f => fderiv ℝ f x) h
    rw [(dG.hasFDerivAt.comp x dQ).fderiv,
      (J.hasFDerivAt.comp x dg.hasFDerivAt).fderiv] at e
    exact DFunLike.congr_fun e v
  obtain ⟨h₁,h₂⟩ := test _ _ hG _ (hu hx)
  constructor
  · intro v
    have h : extDeriv β (chart G (Q x)) (fun i => fderiv ℝ (chart G) (Q x) (Q (v i))) = 0 :=
      h₁ (fun i => Q (v i))
    simp only [formula,hq] at h
    rw [pull_exterior _ sm]
    exact h
  · intro z hz v
    let T := fderiv ℝ (chart G) (Q x)
    have h : β (chart G (Q x)) (fun i => T (z • Q (v i))) =
        (z^a * (star z)^b) * β (chart G (Q x)) (fun i => T (Q (v i))) :=
      h₂ z hz (fun i => Q (v i))
    simp only [T,← map_smul Q,formula,hq] at h
    exact h

end Route02.Line
end
end

-- LineStepSection
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

open OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
variable {n N d D j k t : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {e : Fin (n+1) × Fin 2 ≃ Fin (N+1)}

variable {J : HSpace n →L[ℝ] HSpace N} {Q : HChartSpace d →L[ℂ] HChartSpace D}

def con (J : HSpace n →L[ℝ] HSpace N) : C(HSpace n,HSpace N) := ⟨J,J.continuous⟩

lemma ChartMap.good (hj : ChartMap X Y J Q) {c : Chain (2*k) (HSpace n)} (h : Good X d k c) :
    Good Y D k (push (con J) _ c) := by
  obtain ⟨hc,sc,zc,hp⟩ := h
  obtain ⟨b,hb,sb,zb,rfl,per⟩ := image_cycle J hj.1 hc sc zc
  exact ⟨hb,sb,zb,fun β hβ => (per β).trans (hp _ (hj.pull hβ))⟩

def ins (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) : HSpace n →L[ℝ] HSpace N where
  toFun x := segMap e (x,base)
  map_add' x y := by
    funext p
    exact add_mul _ _ _
  map_smul' r x := by
    funext p
    exact smul_mul_assoc r (x ((e.symm p.1).1,(e.symm p.2).1)) (base ((e.symm p.1).2,(e.symm p.2).2))
  cont := by fun_prop

lemma base_mem : base ∈ line 1 := ⟨_,basis0_ne,rfl⟩

lemma Pad.ins_chart (p : Pad e X Y d) : ChartMap X Y (ins e) (W d) := by
  refine ⟨fun _ hx => p.into ⟨hx,base_mem⟩,?_⟩
  intro U g hg
  refine ⟨_,_,plot_hol e 0 hg p.into,?_,?_⟩
  · intro u hu
    change tail₀ d (W d u) ∈ U
    rwa [tail_W]
  · intro x
    have hf : frame 0 0 = basis0 := by funext i; fin_cases i <;> rfl
    change projPt (pairPlot e g 0 (W d x)) = segMap e (projPt (g x),projPt basis0)
    rw [seg_formula,pairPlot,tail_W,W_zero,hf]

lemma push_ins (e : Fin (n+1) × Fin 2 ≃ Fin (N+1)) (c : Chain t (HSpace n)) :
    push (sourceProj e) _ (push (con (ins e)) _ c) = c := by
  rw [push_comp]
  exact push_fix (A:=univ) (fun _ _ => source_left e _ base_mem) (fun _ _ _ => mem_univ _)

end Route02.Line
end
end

-- LineStepDrop
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N d D j k t : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {e : Fin (n+1) × Fin 2 ≃ Fin (N+1)}


lemma Supported.image {F : C(HSpace n,HSpace N)} (hf : MapsTo F X Y)
    (hsmall : ∀ Z ⊆ X, SmallSupport n k Z → SmallSupport N k (F '' Z))
    {c : Chain t (HSpace n)} (h : Supported X k c) : Supported Y k (push F t c) := by
  obtain ⟨Z,hZ,sZ,a,ha,za,b,hb,eb⟩ := h
  refine ⟨F '' Z, (hf.mono_left hZ).image_subset, hsmall Z hZ sZ,
    push F t a, Sliced.push_in F ha, Sliced.push_cycle F za, push F (t+1) b, push_in F hf hb, ?_⟩
  rw [push_boundary, eb, map_sub]

lemma Pad.drop_support (p : Pad e X Y d) {c : Chain t (HSpace N)} (h : Supported Y k c) :
    Supported X k (push (sourceProj e) t c) :=
  h.image p.first (p.trace k)

lemma find_linear (X : Set (HSpace n)) (k : ℕ) (c : Chain t (HSpace n)) :
    ∃ L : Chain t (HSpace n) →ₗ[ℚ] ℚ,
      (∀ a, Supported X k a → L a = 0) ∧ (L c = 0 → Supported X k c) := by
  by_cases h : Supported X k c
  · exact ⟨0, fun _ _ => rfl, fun _ => h⟩
  obtain ⟨L,nz,closed,zero⟩ := (Sliced.obstruction_iff (j:=k) X c).mp h
  refine ⟨L,?_,fun e => (nz e).elim⟩
  rintro _ ⟨Z,hZ,sZ,a,ha,za,b,hb,eb⟩
  have q := closed b hb
  rwa [eb,map_sub,zero Z hZ sZ a ha za,sub_zero] at q

end Route02.Line
end
end

-- LineTensorWord
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
abbrev Label (n r : ℕ) := Fin (n+1) × (Fin r → Fin 2)
abbrev Index (n r N : ℕ) := Label n r ≃ Fin (N+1)

variable (e : Index n r N)

def word (x : HSpace n) (v : Fin r → HSpace 1) : HSpace N := fun p =>
  x ((e.symm p.1).1,(e.symm p.2).1) *
    ∏ i, v i ((e.symm p.1).2 i,(e.symm p.2).2 i)

def slot (X : Set (HSpace n)) (S : Finset (Fin r)) : Set (HSpace N) :=
  {y | ∃ x ∈ X, ∃ v : Fin r → HSpace 1, (∀ i, v i ∈ line 1) ∧
    (∀ i ∉ S, v i = base) ∧ word e x v = y}

lemma slot_mono {S T : Finset (Fin r)} (h : S ⊆ T) : slot e X S ⊆ slot e X T := by
  rintro y ⟨x,hx,v,hv,hf,rfl⟩
  exact ⟨x,hx,v,hv,fun i hi => hf i (fun h' => hi (h h')),rfl⟩

lemma slot_univ (X : Set (HSpace n)) (y : HSpace N) :
    y ∈ slot e X Finset.univ ↔ ∃ x ∈ X, ∃ v : Fin r → {w : Fin 2 → ℂ // w ≠ 0},
      y = fun p => x ((e.symm p.1).1,(e.symm p.2).1) *
        ∏ i, projPt (v i).val ((e.symm p.1).2 i,(e.symm p.2).2 i) := by
  constructor
  · rintro ⟨x,hx,v,hv,_,rfl⟩
    change ∀ i, ∃ u : Vec 1, u ≠ 0 ∧ projPt u = v i at hv
    choose w hw eq using hv
    refine ⟨x,hx,fun i => ⟨w i,hw i⟩,?_⟩
    rw [← funext eq]
    rfl
  · rintro ⟨x,hx,v,rfl⟩
    exact ⟨x,hx,fun i => projPt (v i).val,fun i => ⟨_,(v i).property,rfl⟩,
      fun i hi => (hi (Finset.mem_univ _)).elim,rfl⟩

def unitIndex (n : ℕ) : Index n 0 n where
  toFun p := p.1
  invFun i := (i,Fin.elim0)
  left_inv p := Prod.ext rfl (funext fun i => Fin.elim0 i)
  right_inv i := rfl

lemma slot_unit (X : Set (HSpace n)) (S : Finset (Fin 0)) :
    slot (unitIndex n) X S = X := by
  have hw (x : HSpace n) (v : Fin 0 → HSpace 1) : word (unitIndex n) x v = x := by
    funext p
    simp [word,unitIndex]
  ext y
  constructor
  · rintro ⟨x,hx,v,_,_,rfl⟩
    rwa [hw]
  · intro h
    exact ⟨y,h,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,hw _ _⟩

end Route02.Line
end
end

-- LineTensorStep
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (e : Index n r N) (i : Fin (N+1) × Fin 2 ≃ Fin (M+1))

def step : Index n (r+1) M where
  toFun p := i (e (p.1, fun j => p.2 j.succ),p.2 0)
  invFun l := ((e.symm (i.symm l).1).1, Fin.cons (i.symm l).2 (e.symm (i.symm l).1).2)
  left_inv p := by
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext rfl (funext fun j => by cases j using Fin.cases <;> simp)
  right_inv l := by
    simp only [Fin.cons_succ,Fin.cons_zero,Prod.mk.eta,e.apply_symm_apply,i.apply_symm_apply]

lemma step_word (x : HSpace n) (v : Fin (r+1) → HSpace 1) :
    word (step e i) x v = segMap i (word e x (fun j => v j.succ),v 0) := by
  funext p
  simp only [word,step,Equiv.coe_fn_symm_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    segMap,ContinuousMap.coe_mk]
  ring

def rest (S : Finset (Fin (r+1))) : Finset (Fin r) :=
  Finset.univ.filter fun j => j.succ ∈ S

@[simp] lemma rest_mem (S : Finset (Fin (r+1))) (j : Fin r) : j ∈ rest S ↔ j.succ ∈ S := by
  simp [rest]

@[simp] lemma rest_all : rest (Finset.univ : Finset (Fin (r+1))) = Finset.univ := by
  ext
  simp

lemma slot_step (S : Finset (Fin (r+1))) (y : HSpace M) :
    y ∈ slot (step e i) X S ↔ ∃ z ∈ slot e X (rest S), ∃ v ∈ line 1,
      (0 ∉ S → v = base) ∧ segMap i (z,v) = y := by
  constructor
  · rintro ⟨x,hx,v,hv,hf,rfl⟩
    exact ⟨_,⟨x,hx,fun j => v j.succ,fun j => hv _,fun j hj =>
      hf _ (mt (rest_mem S j).mpr hj),rfl⟩,_,hv 0,hf 0,(step_word e i x v).symm⟩
  · rintro ⟨z,⟨x,hx,v,hv,hf,rfl⟩,u,hu,fix,rfl⟩
    refine ⟨x,hx,Fin.cons u v,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hu
      | succ j => simpa using hv j
    · intro j
      cases j using Fin.cases with
      | zero => simpa using fix
      | succ j => simpa using hf j
    · simp only [step_word,Fin.cons_zero,Fin.cons_succ]

end Route02.Line
end
end

-- LineTensorMap
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (e : Index n r N) (i : Fin (N+1) × Fin 2 ≃ Fin (M+1))

lemma make_pad (h : SmoothProj N d (slot e X Finset.univ)) :
    ∃ (M : ℕ) (i : Fin (N+1) × Fin 2 ≃ Fin (M+1)),
      Pad i (slot e X Finset.univ) (slot (step e i) X Finset.univ) d := by
  obtain ⟨M,i,Z,p⟩ := pad_exists h
  suffices h : Z = slot (step e i) X Finset.univ from ⟨M,i,h ▸ p⟩
  ext y
  simp only [p.rep,slot_step,rest_all,Finset.mem_univ,not_true_eq_false,
    false_implies,true_and]

lemma slot_seg {S : Finset (Fin (r+1))} (zero : 0 ∈ S) :
    MapsTo (segMap i) ((slot e X (rest S)) ×ˢ line 1) (slot (step e i) X S) :=
  fun p hp => (slot_step e i S _).mpr ⟨_,hp.1,_,hp.2,fun h => (h zero).elim,rfl⟩

lemma slot_ins (S : Finset (Fin (r+1))) :
    MapsTo (con (ins i)) (slot e X (rest S)) (slot (step e i) X S) :=
  fun p hp => (slot_step e i S _).mpr ⟨_,hp,_,base_mem,fun _ => rfl,rfl⟩

lemma slot_source (S : Finset (Fin (r+1))) :
    MapsTo (sourceProj i) (slot (step e i) X S) (slot e X (rest S)) := by
  intro y hy
  obtain ⟨z,hz,v,hv,_,rfl⟩ := (slot_step e i S y).mp hy
  rwa [source_left i _ hv]

lemma slot_fixed (h : ProjAlg N (slot e X Finset.univ))
    {S : Finset (Fin (r+1))} (hS : 0 ∉ S) :
    MapsTo (lineProj i) (slot (step e i) X S) {base} := by
  intro y hy
  obtain ⟨z,hz,v,hv,fix,rfl⟩ := (slot_step e i S y).mp hy
  rw [line_left i (proj_mem h (slot_mono e (Finset.subset_univ _) hz))]
  exact fix hS

lemma subset_rest {S T : Finset (Fin (r+1))} (h : 0 ∈ S → 0 ∈ T)
    (ht : rest S ⊆ rest T) : S ⊆ T := by
  intro j
  cases j using Fin.cases with
  | zero => exact h
  | succ j => exact fun h' => (rest_mem T j).mp (ht ((rest_mem S j).mpr h'))

end Route02.Line
end
end

-- LineTensorDetect
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable {P : Prop} {e : Index n r N} {S : Finset (Fin (r+1))}
  {i : Fin (N+1) × Fin 2 ≃ Fin (M+1)}

def Detector (e : Index n r N) (X : Set (HSpace n)) (U : Finset (Fin r))
    (d k : ℕ) (P : Prop) : Prop :=
  SmoothProj N d (slot e X Finset.univ) ∧
  ∃ (w : Chain (2*k) (HSpace N)) (L : Chain (2*k) (HSpace N) →ₗ[ℚ] ℚ),
    Good (slot e X Finset.univ) d k w ∧ ChainIn (slot e X U) w ∧
    (∀ a, Supported (slot e X Finset.univ) k a → L a = 0) ∧
    (∀ T, ¬ U ⊆ T → ∀ a, ChainIn (slot e X T) a → L a = 0) ∧
    (L w = 0 → P)

lemma detector_start (h : SmoothProj n d X) {c : Chain (2*k) (HSpace n)}
    (hc : Good X d k c) (U : Finset (Fin 0)) :
    Detector (unitIndex n) X U d k (Supported X k c) := by
  obtain ⟨L,z,f⟩ := find_linear X k c
  unfold Detector
  simp only [slot_unit]
  exact ⟨h,c,L,hc,hc.1,z,fun _ hh => (hh (fun {j} _ => Fin.elim0 j)).elim,f⟩

lemma Detector.inactive (h : Detector e X (rest S) d k P) (hz : 0 ∉ S)
    (p : Pad i (slot e X Finset.univ) (slot (step e i) X Finset.univ) d) :
    Detector (step e i) X S (d+1) k P := by
  obtain ⟨_,w,L,g,hw,small,van,det⟩ := h
  refine ⟨p.dst,_,L.comp (push (sourceProj i) _),p.ins_chart.good g,
    push_in _ (slot_ins e i S) hw,fun _ ha => small _ (p.drop_support ha),?_,?_⟩
  · intro T hT a ha
    have ht : ¬ rest S ⊆ rest T :=
      fun he => hT (subset_rest (fun h0 => (hz h0).elim) he)
    exact van _ ht _ (push_in _ (slot_source e i T) ha)
  · rw [LinearMap.comp_apply,push_ins]
    exact det

lemma Detector.active (h : Detector e X (rest S) d k P) (hz : 0 ∈ S) (hk : 0 < k)
    (p : Pad i (slot e X Finset.univ) (slot (step e i) X Finset.univ) d) :
    Detector (step e i) X S (d+1) (k+1) P := by
  obtain ⟨_,w,L,⟨cw,sw,zw,pw⟩,hw,small,van,det⟩ := h
  refine ⟨p.dst,spread (segMap i) (2*k) w,L.comp (readLine i (2*k)),
    spread_hodge i p.into hk cw sw zw pw,
    push_in _ (slot_seg e i hz) (cross_in hw),fun _ ha => small _ (p.read_support ha),?_,?_⟩
  · intro T hT a ha
    rw [LinearMap.comp_apply]
    by_cases h0 : 0 ∈ T
    · have ht : ¬ rest S ⊆ rest T := fun he => hT (subset_rest (fun _ => h0) he)
      exact van _ ht _ (read_in i (c:=a) (fun s hs u => slot_source e i T (ha s hs u)))
    · have h := read_fixed i (j:=2*k) (c:=a)
        (fun s hs u => slot_fixed e i p.src.1 h0 (ha s hs u))
      rw [h,map_zero]
  · rw [LinearMap.comp_apply,read_spread i (c:=w) (fun s hs u => proj_mem p.src.1 (cw s hs u))]
    exact det

end Route02.Line
end
end

-- LineTensorMain
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
lemma card_rest (S : Finset (Fin (r+1))) :
    (rest S).card = (S.erase 0).card := by
  have h : (rest S).map (Fin.succEmb r) = S.erase 0 := by
    ext j
    cases j using Fin.cases <;> simp [Finset.mem_map]
  rw [← h,Finset.card_map]

theorem detector_exists (h : SmoothProj n d X) {c : Chain (2*k) (HSpace n)}
    (hc : Good X d k c) (hk : 0 < k) (S : Finset (Fin r)) :
    ∃ (N : ℕ) (e : Index n r N), Detector e X S (d+r) (k+S.card) (Supported X k c) := by
  induction r with
  | zero =>
    have q : S = ∅ := Finset.ext fun i => Fin.elim0 i
    rw [q,Finset.card_empty,Nat.add_zero,Nat.add_zero]
    exact ⟨n,unitIndex n,detector_start h hc _⟩
  | succ r ih =>
    obtain ⟨N,e,H⟩ := ih (rest S)
    obtain ⟨M,i,p⟩ := make_pad e H.1
    refine ⟨M,step e i,?_⟩
    by_cases h0 : 0 ∈ S
    · have eq : (k+(rest S).card)+1 = k+S.card := by
        rw [Nat.add_assoc,card_rest,Finset.card_erase_add_one h0]
      rw [← eq]
      exact H.active h0 (by omega) p
    · have eq : (rest S).card = S.card := by rw [card_rest,Finset.erase_eq_of_notMem h0]
      rw [← eq]
      exact H.inactive h0 p

theorem many_lines (h : SmoothProj n (2*k) X) {c : Chain (2*k) (HSpace n)}
    (hc : Good X (2*k) k c) (hk : 0 < k) (s : ℕ) :
    ∃ (N : ℕ) (e : Index n (2*k+2*s) N) (U : Finset (Fin (2*k+2*s))),
      U.card = s+k ∧ Detector e X U (2*k+(2*k+2*s)) (2*k+s) (Supported X k c) := by
  let U := (Finset.univ : Finset (Fin (s+k))).map (Fin.castLEEmb (show s+k ≤ 2*k+2*s by omega))
  have eq : U.card = s+k := by simp [U]
  obtain ⟨N,e,H⟩ := detector_exists h hc hk U
  rw [show k+U.card = 2*k+s by omega] at H
  exact ⟨N,e,U,eq,H⟩

end Route02.Line
end
end

-- LineCoordShift
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (f : Equiv.Perm (Fin (n+1)))

def relabel : HSpace n →L[ℝ] HSpace n :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℝ) (f p.1, f p.2)

lemma relabel_at (x : HSpace n) (p) :
    relabel f x p = x (f p.1,f p.2) := rfl

lemma relabel_left (x : HSpace n) :
    relabel f.symm (relabel f x) = x := by
  funext p
  simp only [relabel_at,Equiv.apply_symm_apply]

lemma vec_ne {z : Vec n} (hz : z ≠ 0) : z ∘ f ≠ 0 := by
  intro h
  apply hz
  exact funext fun i => by simpa using congrFun h (f.symm i)

lemma relabel_point (z : Vec n) :
    relabel f (projPt z) = projPt (z ∘ f) := by
  funext p
  simp only [relabel_at,projPt,Function.comp_apply]
  rw [Equiv.sum_comp f (fun i => z i * star (z i))]

lemma relabel_chart (h : MapsTo (relabel f) X X) :
    ChartMap X X (relabel f) (ContinuousLinearMap.id ℂ (HChartSpace d)) := by
  refine ⟨h,?_⟩
  intro U g hg
  let G := fun u => g u ∘ f
  refine ⟨U,G,⟨hg.1,?_,?_⟩,fun _ hu => hu,fun x => (relabel_point f _).symm⟩
  · exact differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hg.2.1 (f i)
  · intro x hx
    obtain ⟨nz,mem⟩ := hg.2.2 x hx
    exact ⟨vec_ne f nz, (relabel_point f (g x)) ▸ h mem⟩

open MvPolynomial in
lemma algebraic_image (h : ProjAlg n X) :
    ProjAlg n (con (relabel f) '' X) := by
  obtain ⟨A,hom,mem⟩ := h
  refine ⟨rename (R:=ℂ) f.symm '' A,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨d,hd⟩ := hom p hp
    exact ⟨d,hd.rename_isHomogeneous⟩
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl,h⟩ := (mem _).mp hx
    refine ⟨z ∘ f,vec_ne f hz,(relabel_point f z).symm,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [eval_rename,show (z ∘ f) ∘ f.symm = z by funext i; simp]
    exact h p hp
  · rintro ⟨z,hz,rfl,h⟩
    refine ⟨relabel f.symm (projPt z),(mem _).mpr ⟨z ∘ f.symm,vec_ne _ hz,
      (relabel_point _ z).symm,?_⟩,relabel_left f.symm _⟩
    intro p hp
    rw [← eval_rename]
    exact h _ ⟨p,hp,rfl⟩

end Route02.Line
end
end

-- LineCoordTurn
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (f : Equiv.Perm (Fin (n+1)))

lemma small_relabel (h : SmallSupport n k X) :
    SmallSupport n k (con (relabel f) '' X) := by
  obtain ⟨alg,L,h⟩ := h
  refine ⟨algebraic_image f alg,fun j i => L j (f i),?_⟩
  intro z hz hz'
  obtain ⟨x,hx,e⟩ := hz'
  have mem : projPt (z ∘ f.symm) ∈ X := by
    change relabel f x = projPt z at e
    rwa [← relabel_point,← e,relabel_left]
  obtain ⟨j,hj⟩ := h _ (vec_ne _ hz) mem
  refine ⟨j,?_⟩
  rw [← Equiv.sum_comp f.symm (fun i => L j (f i) * z i)]
  simp only [Equiv.apply_symm_apply]
  exact hj

variable (e : Index n r N) (π : Equiv.Perm (Fin r))
def indexPerm : Equiv.Perm (Fin (N+1)) where
  toFun l := e ((e.symm l).1, (e.symm l).2 ∘ π)
  invFun l := e ((e.symm l).1, (e.symm l).2 ∘ π.symm)
  left_inv l := by simp [Function.comp_def]
  right_inv l := by simp [Function.comp_def]

def shiftLines (e : Index n r N) (π : Equiv.Perm (Fin r)) (t : ℕ) :
    Chain t (HSpace N) →ₗ[ℚ] Chain t (HSpace N) :=
  push (con (relabel (indexPerm e π))) t

lemma index_trans (τ : Equiv.Perm (Fin r)) (l : Fin (N+1)) :
    indexPerm e π (indexPerm e τ l) = indexPerm e (π.trans τ) l := by
  simp only [indexPerm,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  rfl

lemma turn_trans (τ : Equiv.Perm (Fin r)) (c : Chain t (HSpace N)) :
    shiftLines e τ t (shiftLines e π t c) = shiftLines e (π.trans τ) t c := by
  unfold shiftLines
  rw [push_comp]
  congr 2
  apply ContinuousMap.ext
  intro z
  funext p
  change z (indexPerm e π (indexPerm e τ p.1),indexPerm e π (indexPerm e τ p.2)) = _
  rw [index_trans,index_trans]
  rfl

lemma turn_back (c : Chain t (HSpace N)) : shiftLines e π.symm t (shiftLines e π t c) = c := by
  unfold shiftLines
  rw [push_comp]
  exact push_fix (A:=univ) (fun _ _ => relabel_left (indexPerm e π) _) (fun _ _ _ => mem_univ _)

end Route02.Line
end
end

-- LineCoordSlot
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable (e : Index n r N) (π : Equiv.Perm (Fin r))

lemma turn_word (x : HSpace n) (v : Fin r → HSpace 1) :
    relabel (indexPerm e π) (word e x v) = word e x (v ∘ π.symm) := by
  funext p
  simp only [relabel_at,word,indexPerm,Equiv.coe_fn_mk,Equiv.symm_apply_apply,
    Function.comp_apply]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.prod_comp π (fun j => v (π.symm j) ((e.symm p.1).2 j,(e.symm p.2).2 j))

lemma slot_turn {U T : Finset (Fin r)} (h : ∀ j ∈ U, π j ∈ T) :
    MapsTo (relabel (indexPerm e π)) (slot e X U) (slot e X T) := by
  rintro y ⟨x,hx,v,hv,hf,rfl⟩
  exact ⟨x,hx,v ∘ π.symm,fun j => hv _,fun j hj => hf (π.symm j)
    (fun he => hj (by simpa using h (π.symm j) he)),(turn_word e π x v).symm⟩

lemma turn_space :
    MapsTo (relabel (indexPerm e π)) (slot e X Finset.univ) (slot e X Finset.univ) :=
  slot_turn e π (fun _ _ => Finset.mem_univ _)

lemma turn_good {c : Chain (2*k) (HSpace N)} (h : Good (slot e X Finset.univ) d k c) :
    Good (slot e X Finset.univ) d k (shiftLines e π _ c) :=
  (relabel_chart _ (turn_space e π)).good h

lemma turn_supported {c : Chain t (HSpace N)} (h : Supported (slot e X Finset.univ) k c) :
    Supported (slot e X Finset.univ) k (shiftLines e π _ c) :=
  h.image (F:=con (relabel (indexPerm e π))) (turn_space e π) (fun _ _ => small_relabel _) 

lemma turn_slot {U : Finset (Fin r)} {c : Chain t (HSpace N)}
    (h : ChainIn (slot e X U) c) :
    ChainIn (slot e X (U.map π.toEmbedding)) (shiftLines e π _ c) :=
  push_in _ (slot_turn e π (fun j hj => Finset.mem_map.mpr ⟨j,hj,rfl⟩)) h

end Route02.Line
end
end

-- LineCoordPlace
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
lemma place_subset (U : Finset (Fin r)) :
    ∃ π : Finset (Fin r) → Equiv.Perm (Fin r), ∀ S, S.card = U.card →
      U.map (π S).toEmbedding = S := by
  classical
  suffices h : ∀ S : Finset (Fin r), ∃ p : Equiv.Perm (Fin r),
      S.card = U.card → U.map p.toEmbedding = S by
    choose p hp using h
    exact ⟨p,hp⟩
  intro S
  by_cases h : S.card = U.card
  · let g : {i : Fin r // i ∈ U} ≃ {i : Fin r // i ∈ S} := Finset.equivOfCardEq h.symm
    refine ⟨g.extendSubtype,fun _ => Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact g.extendSubtype_mem _ hi
    · rw [Finset.card_map,h]
  exact ⟨Equiv.refl _,fun e => (h e).elim⟩

lemma subset_pull {U S T : Finset (Fin r)} {π : Equiv.Perm (Fin r)}
    (hπ : U.map π.toEmbedding = S) (hne : S ≠ T) (hcard : S.card = T.card) :
    ¬ U ⊆ T.map π.symm.toEmbedding := by
  intro h
  apply hne
  refine Finset.eq_of_subset_of_card_le ?_ hcard.ge
  rw [← hπ]
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp (h hi)
  simpa using hk

lemma good_zero (X : Set (HSpace n)) (d k : ℕ) : Good X d k 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    exact (hs rfl).elim
  · intro s hs
    exact (hs rfl).elim
  · exact SegreTools.Projective.isCycle_zero'
  · intro β _
    simp [period]

end Route02.Line
end
end

-- LineOrbitProjection
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {C : Type} [AddCommGroup C] [Module ℚ C]
variable {r s a : ℕ} {P : Prop} {small good : C → Prop}
  {actL : Equiv.Perm (Fin r) → C →ₗ[ℚ] C}

def OrbitData (r s a : ℕ) (P : Prop) (small good : C → Prop)
    (actL : Equiv.Perm (Fin r) → C →ₗ[ℚ] C) : Prop :=
  ∃ (A : Submodule ℚ C) (D : Finset (Fin r) → Set C),
    (∀ w, small w → w ∈ A) ∧
    (∀ S, ∀ w ∈ D S, good w) ∧
    (∀ S, S.card ≤ s → D S ⊆ A) ∧
    ((∀ S, S.card ≤ a → D S ⊆ A) → P) ∧
    (∀ S T, S.card = T.card → ∀ w ∈ D S, w ∉ A →
      ∃ π, actL π w ∈ D T ∧ actL π w ∉ A) ∧
    ∀ S, ∃ F : C →ₗ[ℚ] C, (∀ w ∈ A, F w ∈ A) ∧
      (∀ w ∈ D S, F w = w) ∧ ∀ T, MapsTo F (D T) (D (T ∩ S))

def family (v : Finset (Fin r) → C) (a : ℕ) (S : Finset (Fin r)) : Set C :=
  {x | x = 0 ∨ S.card = a ∧ x = v S}

def vanishAll (L : Finset (Fin r) → C →ₗ[ℚ] ℚ) : Submodule ℚ C where
  carrier := {x | ∀ S, L S x = 0}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy S => by rw [map_add,hx S,hy S,add_zero]
  smul_mem' := fun c _ hx S => by rw [map_smul,hx S,smul_zero]

lemma orbit_projection (v : Finset (Fin r) → C) (L : Finset (Fin r) → C →ₗ[ℚ] ℚ)
    (nz : ∀ S, S.card = a → L S (v S) ≠ 0)
    (sep : ∀ S T, S.card = a → T.card = a → S ≠ T → L S (v T) = 0)
    (S : Finset (Fin r)) :
    let A := vanishAll L
    let D := family v a
    ∃ F : C →ₗ[ℚ] C, (∀ w ∈ A, F w ∈ A) ∧
      (∀ w ∈ D S, F w = w) ∧ ∀ T, MapsTo F (D T) (D (T ∩ S)) := by
  intro A D
  by_cases hS : S.card = a
  · let F := (L S).smulRight ((L S (v S))⁻¹ • v S)
    have fix : F (v S) = v S := by
      unfold F
      rw [LinearMap.smulRight_apply,smul_smul,mul_inv_cancel₀ (nz S hS),one_smul]
    refine ⟨F,?_,?_,?_⟩
    · intro w hw
      have hz : L S w = 0 := hw S
      unfold F
      rw [LinearMap.smulRight_apply,hz,zero_smul]
      exact A.zero_mem
    · rintro _ (rfl | ⟨_,rfl⟩)
      exact map_zero _
      exact fix
    · rintro T _ (rfl | ⟨hT,rfl⟩)
      · exact Or.inl (map_zero _)
      by_cases h : S = T
      · subst T
        rw [Finset.inter_self]
        exact Or.inr ⟨hS,fix⟩
      · exact Or.inl (by unfold F; rw [LinearMap.smulRight_apply,sep _ _ hS hT h,zero_smul])
  · refine ⟨0,fun _ _ => A.zero_mem,?_,fun _ _ _ => Or.inl rfl⟩
    rintro w (rfl | ⟨h,_⟩)
    exact rfl
    exact (hS h).elim

end Route02.Line
end
end

-- LineOrbitFinish
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {C : Type} [AddCommGroup C] [Module ℚ C]
variable {r s a : ℕ} {P : Prop} {small good : C → Prop}
  {actL : Equiv.Perm (Fin r) → C →ₗ[ℚ] C}

lemma orbit_trivial (p : P) : OrbitData r s a P small good actL := by
  exact ⟨⊤,fun _ => ∅,fun _ _ => Submodule.mem_top,fun _ _ h => h.elim,
    fun _ _ _ h => h.elim,fun _ => p,fun _ _ _ _ h => h.elim,
    fun _ => ⟨LinearMap.id,fun _ h => h,fun _ _ => rfl,fun _ _ h => h.elim⟩⟩

lemma orbit_build (U : Finset (Fin r)) (hu : U.card = a) (ha : s < a)
    (v : Finset (Fin r) → C) (L : Finset (Fin r) → C →ₗ[ℚ] ℚ)
    (z : good 0) (hv : ∀ S, good (v S))
    (hit : ∀ S x, small x → L S x = 0)
    (nz : ∀ S, S.card = a → L S (v S) ≠ 0)
    (sep : ∀ S T, S.card = a → T.card = a → S ≠ T → L S (v T) = 0)
    (move : ∀ S T, ∃ π, actL π (v S) = v T) :
    OrbitData r s a P small good actL := by
  let A := vanishAll L
  have out (S : Finset (Fin r)) (h : S.card = a) : v S ∉ A :=
    fun hv => nz S h (hv S)
  refine ⟨A,family v a,?_,?_,?_,?_,?_,orbit_projection v L nz sep⟩
  · exact fun x hx => fun S => hit S x hx
  · rintro S _ (rfl | ⟨_,rfl⟩)
    exact z
    exact hv S
  · rintro S hS _ (rfl | ⟨h,_⟩)
    exact A.zero_mem
    exact (ha.not_ge (h ▸ hS)).elim
  · intro h
    exact (out U hu (h U hu.le (show v U ∈ family v a U from Or.inr ⟨hu,rfl⟩))).elim
  · rintro S T eq _ (rfl | ⟨hS,rfl⟩) hn
    · exact (hn A.zero_mem).elim
    obtain ⟨π,hπ⟩ := move S T
    have hT := eq.symm.trans hS
    refine ⟨π,?_⟩
    rw [hπ]
    exact ⟨Or.inr ⟨hT,rfl⟩,out T hT⟩

end Route02.Line
end
end

-- LineOrbitMain
section
noncomputable section
namespace Route02.Line
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology

variable {n N M d r t k a : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
variable {e : Index n r N} {P : Prop} {U : Finset (Fin r)} {s : ℕ}

theorem Detector.orbit (h : Detector e X U d k P) (hu : U.card = a) (ha : s < a) :
    OrbitData r s a P (fun c : Chain (2*k) (HSpace N) => Supported (slot e X Finset.univ) k c)
      (Good (slot e X Finset.univ) d k) (fun π => shiftLines e π (2*k)) := by
  by_cases hp : P
  · exact orbit_trivial hp
  obtain ⟨_,w,L,hw,hU,small,van,det⟩ := h
  obtain ⟨π,hπ⟩ := place_subset U
  let v := fun S => shiftLines e (π S) (2*k) w
  let F := fun S => L.comp (shiftLines e (π S).symm (2*k))
  refine orbit_build U hu ha v F (good_zero _ _ _) (fun S => turn_good e (π S) hw)
    (fun S _ h => small _ (turn_supported e (π S).symm h)) ?_ ?_ ?_
  · intro S _
    change L (shiftLines e (π S).symm (2*k) (shiftLines e (π S) (2*k) w)) ≠ 0
    rw [turn_back]
    exact mt det hp
  · intro S T hS hT hne
    have sub := subset_pull (hπ S (hS.trans hu.symm)) hne (hS.trans hT.symm)
    have ht : ChainIn (slot e X T) (v T) := by
      have t := turn_slot e (π T) hU
      rwa [hπ T (hT.trans hu.symm)] at t
    exact van _ sub _ (turn_slot e (π S).symm ht)
  · intro S T
    refine ⟨(π S).symm.trans (π T),?_⟩
    unfold v
    rw [← turn_trans,turn_back]

end Route02.Line
end
end

open OMA.S_wp_hodge_conjecture Route02.Line

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R2.H2 := by
  intro n k X h hk c hc sc zc test s
  obtain ⟨N,e,U,hu,H⟩ := many_lines h (c:=c) ⟨hc,sc,zc,test⟩ (by omega) s
  refine ⟨N,e,slot e X Finset.univ,H.1,slot_univ e X,?_⟩
  exact H.orbit hu (show s < s+k by omega)
