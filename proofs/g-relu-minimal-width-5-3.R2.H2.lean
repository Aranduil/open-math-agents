import OMAReductions.R_g_relu_minimal_width_5_3_R2
import Mathlib

/-!
Projection obstruction by isolation of the complex normal coordinate.
Given a close homeomorphism, the complex line constructed below splits the zero
set over the zero slice. A nonzero complex function on the exterior three-sphere
has a logarithm, so the separated factor may be normalized at infinity. This
forces the punctured cone pair to be nullhomotopic.
-/

-- ComplexLine
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace ReLU53Separation

/- A line in ℂ² with slope z/l, completed by the vertical line where l=0.
   We keep a redundant second equation so no division at a pole is needed. -/
namespace Line
abbrev V := ℂ × ℂ

def good (l m : ℝ) (z : ℂ) (v : V) : Prop :=
  (l : ℂ) * v.2 = z * v.1 ∧ (m : ℂ) * v.1 = 0

def op (l m : ℝ) (z : ℂ) (v : V) : V :=
  let c := (l : ℂ) * v.1 + conj z * v.2
  ((l : ℂ) * c, z * c + m * v.2)

lemma op_good {l m : ℝ} (h : l * m = 0) (z : ℂ) (v : V) :
    good l m z (op l m z v) := by
  rcases mul_eq_zero.mp h with h|h
  · simp [good, op, h]
  · simp [good, op, h, mul_left_comm]

lemma op_ne {l m : ℝ} {z : ℂ} {v : V}
    (hm : 0 ≤ m) (hp : l = 0 → z = 0 → m ≠ 0)
    (hv : v ≠ 0) (hg : good l m z v) : op l m z v ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := hg
  have hpos : 0 < l^2 + Complex.normSq z + m := by
    have hn := Complex.normSq_nonneg z
    by_contra! h
    have l0 : l = 0 := by nlinarith
    have z0 : z = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
    exact hp l0 z0 (by nlinarith)
  have hc : (↑(l^2 + Complex.normSq z + m) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  intro h
  have h₃ := congrArg Prod.fst h
  have h₄ := congrArg Prod.snd h
  simp only [op, Prod.fst_zero, Prod.snd_zero] at h₃ h₄
  have h₅ := Complex.mul_conj z
  apply hv
  refine Prod.ext (mul_left_cancel₀ hc ?_) (mul_left_cancel₀ hc ?_)
  · push_cast
    simp only [Prod.fst_zero, mul_zero]
    linear_combination h₃ + h₂ - (conj z)*h₁ - v.1*h₅
  · push_cast
    simp only [Prod.snd_zero, mul_zero]
    linear_combination h₄ + (l:ℂ)*h₁ - v.2*h₅

lemma normalize {l m : ℝ} {z : ℂ} {v : V} (h : good l m z v) (c : ℝ) :
    good l m z (c • v) := by
  simp only [good, Prod.smul_fst, Prod.smul_snd, Complex.real_smul] at *
  constructor
  · rw [mul_left_comm, h.1, mul_left_comm]
  · rw [mul_left_comm, h.2, mul_zero]

/-- Sufficiently short moves of a continuous family of these lines never
    annihilate a unit section under the new projection. -/
lemma step {K : Type} [TopologicalSpace K] [CompactSpace K]
    (l m : ℝ × K → ℝ) (z : ℝ × K → ℂ)
    (hl : Continuous l) (hm : Continuous m) (hz : Continuous z)
    (hpos : ∀ p, 0 ≤ m p) (hnever : ∀ p, l p = 0 → z p = 0 → m p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ I, ∀ k : K, ∀ v : V, ‖v‖ = 1 →
      good (l (r,k)) (m (r,k)) (z (r,k)) v →
      ∀ d : ℝ, |d| < ε → op (l (r+d,k)) (m (r+d,k)) (z (r+d,k)) v ≠ 0 := by
  let a : ℝ × ((I × K) × sphere (0 : V) 1) → ℝ × K := fun p => (p.2.1.1.val,p.2.1.2)
  let b : ℝ × ((I × K) × sphere (0 : V) 1) → ℝ × K := fun p => (p.2.1.1.val + p.1,p.2.1.2)
  let w : ℝ × ((I × K) × sphere (0 : V) 1) → V := fun p => p.2.2.val
  let U : Set (ℝ × ((I × K) × sphere (0 : V) 1)) := {p |
    (l (a p) : ℂ) * (w p).2 ≠ z (a p) * (w p).1 ∨
    (m (a p) : ℂ) * (w p).1 ≠ 0 ∨
    op (l (b p)) (m (b p)) (z (b p)) (w p) ≠ 0}
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hu : IsOpen U := by
    exact IsOpen.union (isOpen_ne_fun (by fun_prop) (by fun_prop)) <|
      IsOpen.union (isOpen_ne_fun (by fun_prop) continuous_const)
        (isOpen_ne_fun (by unfold op; fun_prop) continuous_const)
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set ((I × K) × sphere (0 : V) 1)) ⊆ U := by
    rintro ⟨d,⟨⟨r,k⟩,v⟩⟩ ⟨hd,_⟩
    change d = 0 at hd
    subst d
    simp only [U, Set.mem_ofPred_eq, a, b, w, add_zero]
    by_cases h₁ : (l (r.val,k) : ℂ) * v.val.2 = z (r.val,k) * v.val.1
    · by_cases h₂ : (m (r.val,k) : ℂ) * v.val.1 = 0
      · right; right
        apply op_ne (hpos _) (hnever _) _ ⟨h₁,h₂⟩
        exact ne_of_mem_sphere v.property one_ne_zero
      · exact Or.inr (Or.inl h₂)
    · exact Or.inl h₁
  obtain ⟨u,t,hu',_,h0,ht,hut⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hu hs
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hu' 0 (h0 (mem_singleton _))
  refine ⟨ε,hε,?_⟩
  intro r hr k v hv hg d hd
  let p : ((I × K) × sphere (0 : V) 1) := ((⟨r,hr⟩,k),⟨v,by simpa [mem_sphere] using hv⟩)
  have h := hut (show (d,p) ∈ u ×ˢ t from ⟨hsub (by simpa [mem_ball] using hd),ht (mem_univ _)⟩)
  exact (h.resolve_left (not_not.mpr hg.1)).resolve_left (not_not.mpr hg.2)

lemma unit_good {l m : ℝ} {z : ℂ} (hlm : l * m = 0) :
    ∃ v : V, ‖v‖ = 1 ∧ good l m z v := by
  by_cases h : l = 0
  · refine ⟨(0,1), ?_, ?_⟩
    · simp [Prod.norm_def]
    · simp [good, h]
  · let v : V := (l,z)
    have hn : v ≠ 0 := fun hv => h (Complex.ofReal_eq_zero.mp (congrArg Prod.fst hv))
    have hg : good l m z v := by
      simp only [good,v,mul_comm (z : ℂ)]
      simp [(mul_eq_zero.mp hlm).resolve_left h]
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn], normalize hg _⟩

/-- Transport a nonvanishing section outwards from a constant family. -/
theorem section_exists {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (l m : ℝ × K → ℝ) (z : ℝ × K → ℂ)
    (hl : Continuous l) (hm : Continuous m) (hz : Continuous z)
    (hpos : ∀ p, 0 ≤ m p) (hnever : ∀ p, l p = 0 → z p = 0 → m p ≠ 0)
    (hlm : ∀ p, l p * m p = 0)
    (hzero : ∀ p q : K, l (0,p) = l (0,q) ∧ m (0,p) = m (0,q) ∧ z (0,p) = z (0,q)) :
    ∃ v : K → V, Continuous v ∧ ∀ k, v k ≠ 0 ∧ good (l (1,k)) (m (1,k)) (z (1,k)) (v k) := by
  obtain ⟨ε,hε,hstep⟩ := step l m z hl hm hz hpos hnever
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let d : ℝ := 1 / ((n : ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have hend : ((n+1 : ℕ) : ℝ) * d = 1 := by
    push_cast
    unfold d
    field_simp
  let S (r : ℝ) := ∃ v : K → V, Continuous v ∧ ∀ k, ‖v k‖ = 1 ∧
    good (l (r,k)) (m (r,k)) (z (r,k)) (v k)
  have loop (i : ℕ) (hi : i ≤ n + 1) : S (i*d) := by
    induction i with
    | zero =>
      let q : K := Classical.arbitrary _
      obtain ⟨w,hw,hw'⟩ := unit_good (z := z (0,q)) (hlm (0,q))
      refine ⟨fun _ => w,continuous_const,fun k => ⟨hw,?_⟩⟩
      obtain ⟨h1,h2,h3⟩ := hzero k q
      simpa only [Nat.cast_zero, zero_mul,h1,h2,h3] using hw'
    | succ i ih =>
      have hi' : i ≤ n + 1 := by omega
      obtain ⟨v,hv,hvg⟩ := ih hi'
      have hr : (i:ℝ)*d ∈ I := by
        refine ⟨by positivity, ?_⟩
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') hd.le).trans_eq hend
      have hi'' : (↑(i+1 : ℕ) : ℝ) * d = i*d + d := by push_cast; ring
      rw [hi'']
      let w (k : K) := op (l (i*d+d,k)) (m (i*d+d,k)) (z (i*d+d,k)) (v k)
      have hw : Continuous w := by unfold w op; fun_prop
      have hne (k) : w k ≠ 0 :=
        hstep _ hr _ _ (hvg k).1 (hvg k).2 d (by rw [abs_of_pos hd]; exact hn)
      refine ⟨fun k => ‖w k‖⁻¹ • w k, (hw.norm.inv₀ (fun k => norm_ne_zero_iff.mpr (hne k))).smul hw,
        fun k => ⟨?_, normalize (op_good (hlm _) _ _) _⟩⟩
      simp [norm_smul, hne k]
  have hfinal : S 1 := hend ▸ loop (n+1) le_rfl
  obtain ⟨v,hv,hg⟩ := hfinal
  refine ⟨v,hv,fun k => ⟨?_,(hg k).2⟩⟩
  exact norm_ne_zero_iff.mp ((hg k).1.trans_ne one_ne_zero)

end Line
end ReLU53Separation

end


-- Exterior
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace ReLU53Separation

abbrev X := Fin 5 → ℝ
abbrev Y := Fin 3 → ℝ
abbrev Z := ℝ × Y
abbrev D := X × ℂ
abbrev W := Y × Z


namespace Exterior

/-- Two overlapping charts on punctured four-space. -/
def slit (s : ℝ) : Set Z := {z | 0 < s * z.1 ∨ z.2 ≠ 0}

lemma open_slit (s : ℝ) : IsOpen (slit s) :=
  IsOpen.union (isOpen_lt (g := fun z : Z => s * z.1) (f := fun _ => (0:ℝ)) continuous_const
    (by fun_prop)) (isOpen_ne_fun (g := fun _ => (0:Y)) continuous_snd continuous_const)

lemma slit_ne (s : ℝ) : slit s ⊆ ({0}ᶜ : Set Z) := by
  intro z h hz
  change z = 0 at hz
  simp [slit, hz] at h

lemma simple_slit (s : ℝ) (hs : s ≠ 0) : IsSimplyConnected (slit s) := by
  have hsq : 0 < s*s := mul_self_pos.mpr hs
  have h : StarConvex ℝ (s,0) (slit s) := by
    intro z hz a b ha hb hab
    by_cases h : b = 0
    · have ha' : a = 1 := by linarith
      simp [slit,h,ha',hsq]
    rcases hz with hz|hz
    · left
      change 0 < s * (a*s + b*z.1)
      have hh := mul_pos (lt_of_le_of_ne hb (Ne.symm h)) hz
      nlinarith [mul_nonneg ha hsq.le]
    · right
      simpa [h] using smul_ne_zero h hz
  have : ContractibleSpace (slit s) := h.contractibleSpace ⟨(s,0),Or.inl hsq⟩
  exact inferInstanceAs (SimplyConnectedSpace (slit s))

lemma logarithm (g : Z → ℂ) (hg : ContinuousOn g {0}ᶜ) (hne : ∀ x ≠ 0, g x ≠ 0) :
    ∃ f : Z → ℂ, ContinuousOn f {0}ᶜ ∧ ∀ x ≠ 0, Complex.exp (f x) = g x := by
  classical
  have logs (s : ℝ) (hs : s ≠ 0) :=
    Complex.exists_continuousOn_eqOn_exp_comp (simple_slit s hs) (open_slit s)
      (hg.mono (slit_ne s)) (by
        rintro ⟨x,hx,hx'⟩
        exact hne x (slit_ne s hx) hx')
  obtain ⟨f,hf,hfe⟩ := logs 1 one_ne_zero
  obtain ⟨f',hf',hfe'⟩ := logs (-1) (by norm_num)
  let U : Set Z := (univ : Set ℝ) ×ˢ ({0}ᶜ : Set Y)
  have hp : IsPathConnected U :=
    isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp [Y])) 0)
  have hu (s : ℝ) : U ⊆ slit s := fun _ h => Or.inr h.2
  obtain ⟨p,hp'⟩ := hp.nonempty
  let b (x : Z) := f' x + (f p - f' p)
  have hb : ContinuousOn b (slit (-1)) := hf'.add continuousOn_const
  have hbe : ∀ x ∈ slit (-1), Complex.exp (b x) = g x := by
    intro x hx
    have hp0 : g p ≠ 0 := hne p (slit_ne 1 (hu 1 hp'))
    unfold b
    rw [ Complex.exp_add, Complex.exp_sub, show Complex.exp (f p) = g p from hfe (hu 1 hp'),
      show Complex.exp (f' p) = g p from hfe' (hu (-1) hp'), div_self hp0, mul_one]
    exact hfe' hx
  have heq : EqOn f b U := by
    apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hp.isConnected.isPreconnected
      (hf.mono (hu 1)) (hb.mono (hu (-1))) _ hp' (by unfold b; ring)
    intro z hz
    apply Subtype.ext
    exact (hfe (hu 1 hz)).trans (hbe z (hu (-1) hz)).symm
  let F := fun z : Z => if z ∈ slit 1 then f z else b z
  have eq₁ : EqOn F f (slit 1) := fun x h => by simp [F,h]
  have eq₂ : EqOn F b (slit (-1)) := by
    intro z hz
    dsimp [F]
    split_ifs with h
    · apply heq
      refine ⟨mem_univ _, ?_⟩
      change z.2 ≠ 0
      rcases hz with hz | hz <;> rcases h with h|h <;> first | assumption | linarith
    · rfl
  have cover (z : Z) (hz : z ≠ 0) : z ∈ slit 1 ∨ z ∈ slit (-1) := by
    by_cases h : z.2 = 0
    · have h₁ : z.1 ≠ 0 := fun e => hz (Prod.ext e h)
      rcases lt_or_gt_of_ne h₁ with hl|hl
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr h)
  refine ⟨F,?_,?_⟩
  · intro z hz
    rcases cover z hz with hi | hi
    · exact ((hf.congr eq₁).continuousAt ((open_slit _).mem_nhds hi)).continuousWithinAt
    · exact ((hb.congr eq₂).continuousAt ((open_slit _).mem_nhds hi)).continuousWithinAt
  · intro z hz
    rcases cover z hz with hi|hi
    · rw [eq₁ hi]; exact hfe hi
    · rw [eq₂ hi]; exact hbe _ hi

/-- A nonzero complex-valued function on a three-sphere extends without zeros. -/
theorem fill (R : ℝ) (hR : 0 < R) (g : Z → ℂ) (hg : Continuous g)
    (hne : ∀ z : Z, ‖z‖ = R → g z ≠ 0) :
    ∃ B : Z → ℂ, Continuous B ∧ (∀ z, B z ≠ 0) ∧ ∀ z, ‖z‖ = R → B z = g z := by
  let r : Z → Z := fun z => (R / ‖z‖) • z
  have hr : ContinuousOn r {0}ᶜ := by
    exact (continuousOn_const.div continuous_norm.continuousOn
      (fun _ hx => norm_ne_zero_iff.mpr hx)).smul continuousOn_id
  have hh (x : Z) (hx : x ≠ 0) : g (r x) ≠ 0 := by
    apply hne
    simp [r,norm_smul, abs_of_pos hR, hx]
  obtain ⟨f,hf,he⟩ := logarithm (g ∘ r) (hg.comp_continuousOn hr) hh
  have hs : sphere (0 : Z) R ⊆ {0}ᶜ := fun _ h => ne_of_mem_sphere h hR.ne'
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension (show IsClosed (sphere (0 : Z) R) from isClosed_sphere).isClosedEmbedding_subtypeVal (⟨_, (hf.mono hs).domRestrict⟩ : C(sphere (0 : Z) R,ℂ))
  refine ⟨fun z => Complex.exp (F z),by fun_prop,fun _ => Complex.exp_ne_zero _,?_⟩
  intro z hz
  have hzs : z ∈ sphere (0 : Z) R := by simpa [mem_sphere] using hz
  have h₁ : F z = f z := DFunLike.congr_fun hF ⟨z,hzs⟩
  change Complex.exp (F z) = g z
  rw [h₁,he z (hs hzs)]
  simp [r,hz,hR.ne']

end Exterior
section Clip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def clip (R : ℝ) (x : E) : E := (R / max R ‖x‖) • x
lemma clip_cont {R : ℝ} (hr : 0 < R) : Continuous (clip (E:=E) R) := by
  unfold clip
  exact (continuous_const.div (continuous_const.max continuous_id.norm)
    (fun x => (lt_of_lt_of_le hr (le_max_left _ _)).ne')).smul continuous_id
lemma clip_eq {R : ℝ} (hr : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : clip R x = x := by
  simp [clip,max_eq_left hx,hr.ne']
lemma clip_norm {R : ℝ} (hr : 0 < R) {x : E} (hx : R ≤ ‖x‖) : ‖clip R x‖ = R := by
  have hn := (hr.trans_le hx).ne'
  rw [clip,norm_smul,max_eq_right hx,Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_mul_cancel₀ _ hn
lemma clip_le {R : ℝ} (hr : 0 < R) (x : E) : ‖clip R x‖ ≤ R := by
  rcases le_total ‖x‖ R with h|h
  · rwa [clip_eq hr h]
  · exact (clip_norm hr h).le
end Clip

end ReLU53Separation

end


-- Factor
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace ReLU53Separation

/-- The first three coordinates approximate a norm-preserving (not necessarily
    linear) cone all across a thickened disk. -/
def Close (F : X → Y) (H : D ≃ₜ W) : Prop :=
  ∀ p : D, ‖p‖ ≤ 4 → ‖(H p).1 - F p.1‖ < 1/2

namespace Separation

def leftWeight (r : ℝ) := min 1 (max 0 (3 - r))
def rightWeight (r : ℝ) := max 0 (r - 3)

lemma weights (r : ℝ) : leftWeight r * rightWeight r = 0 := by
  rcases le_total r 3 with hr|hr
  · simp [rightWeight, max_eq_left (sub_nonpos.mpr hr)]
  · simp [leftWeight,max_eq_left (sub_nonpos.mpr hr)]

lemma left_zero (r : ℝ) (hr : leftWeight r = 0) : 3 ≤ r := by
  by_contra! h
  exact (lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr h))).ne' hr

lemma left_one (r : ℝ) (hr : r ≤ 1) : leftWeight r = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

lemma no_shell {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    (p : D) (hy : ‖(H p).1‖ ≤ 2) (ht : p.2 = 0) (hx : ‖p.1‖ = 3) : False := by
  have h := hc p (by rw [Prod.norm_def,hx,ht,norm_zero]; norm_num)
  have hb := norm_sub_norm_le (F p.1) (H p).1
  rw [hn,hx,norm_sub_rev] at hb
  linarith

/-- The section is pulled back to the entire ambient space, clamping each
    block at its outer radius. -/
def cut (R : ℝ) (w : W) : W := (clip 2 w.1, clip R w.2)

lemma cut_cont (R : ℝ) (hR : 0 < R) : Continuous (cut R) :=
  ((clip_cont (by norm_num : (0 : ℝ) < 2)).comp continuous_fst).prodMk
    ((clip_cont hR).comp continuous_snd)

lemma transport {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    (R : ℝ) (hR : 2 < R) :
    ∃ v : W → Line.V, Continuous v ∧ ∀ w : W,
      let q := H.symm (cut R w)
      v w ≠ 0 ∧ Line.good (leftWeight ‖q.1‖) (rightWeight ‖q.1‖) q.2 (v w) := by
  have hr : 0 < R := by linarith
  let K := closedBall (0 : W) R
  have hi : (0 : W) ∈ K := mem_closedBall_self hr.le
  have : Nonempty K := ⟨⟨0,hi⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let p : ℝ × K → D := fun u => H.symm (cut R (u.1 • u.2.val))
  have hp : Continuous p :=
    H.symm.continuous.comp ((cut_cont R hr).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  let l : ℝ × K → ℝ := fun u => leftWeight ‖(p u).1‖
  let m : ℝ × K → ℝ := fun u => rightWeight ‖(p u).1‖
  let z : ℝ × K → ℂ := fun u => (p u).2
  have hl : Continuous l := by unfold l leftWeight; fun_prop
  have hm : Continuous m := by unfold m rightWeight; fun_prop
  have hs (u : ℝ × K) (h1 : l u = 0) (h2 : z u = 0) (h3 : m u = 0) : False := by
    have h4 := left_zero _ h1
    have h5 : ‖(p u).1‖ - 3 ≤ 0 := le_trans (le_max_right _ _) h3.le
    apply no_shell hn hc (p u) _ h2 (by linarith)
    simp only [p,Homeomorph.apply_symm_apply,cut]
    exact clip_le (by norm_num) _
  obtain ⟨s,hsc,hsg⟩ := Line.section_exists l m z hl hm hp.snd
    (fun _ => le_max_left _ _) hs (fun u => weights _) (by
      intro u v
      simp [l,m,z,p])
  let j : W → K := fun w => ⟨cut R w, mem_closedBall_zero_iff.mpr (norm_prod_le_iff.mpr
    ⟨(clip_le (by norm_num : (0:ℝ)<2) _).trans hR.le, clip_le hr _⟩)⟩
  refine ⟨s ∘ j,hsc.comp ((cut_cont R hr).subtype_mk _),?_⟩
  intro w
  have hc' : cut R (cut R w) = cut R w := by
    unfold cut
    simp only [clip_eq (by norm_num : (0:ℝ) < 2) (clip_le (by norm_num) w.1),
      clip_eq hr (clip_le hr w.2)]
  simpa only [p,l,m,z,j,one_smul,hc',Function.comp_apply] using hsg (j w)


lemma small_out {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {p : D} (hp : ‖p‖ ≤ 1) : ‖(H p).1‖ ≤ 2 := by
  have h := hc p (by linarith)
  have hb := norm_sub_norm_le (H p).1 (F p.1)
  rw [hn] at hb
  linarith [(norm_prod_le_iff.mp hp).1]

lemma zero_in {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {p : D} (hy : (H p).1 = 0) (hz : p.2 = 0) (hx : ‖p.1‖ ≤ 3) : ‖p‖ < 1 := by
  have h := hc p (by rw [Prod.norm_def,hz,norm_zero]; exact max_le (by linarith) (by norm_num))
  rw [hy,zero_sub,norm_neg,hn] at h
  rw [Prod.norm_def,hz,norm_zero]
  exact max_lt (by linarith) zero_lt_one

lemma line_zero {p : D} {v : Line.V}
    (hne : v ≠ 0) (hg : Line.good (leftWeight ‖p.1‖) (rightWeight ‖p.1‖) p.2 v)
    (hb : v.2 = 0) : p.2 = 0 ∧ ‖p.1‖ ≤ 3 := by
  have ha : v.1 ≠ 0 := fun h => hne (Prod.ext h hb)
  have h₁ := hg.1
  rw [hb,mul_zero] at h₁
  have h₂ : rightWeight ‖p.1‖ = 0 := Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hg.2).resolve_right ha)
  exact ⟨(mul_eq_zero.mp h₁.symm).resolve_right ha,
    sub_nonpos.mp (le_trans (le_max_right _ _) h₂.le)⟩

lemma at_zero {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {R : ℝ} (hR : 2 < R) (v : W → Line.V)
    (hv : ∀ w : W, let q := H.symm (cut R w)
                   v w ≠ 0 ∧ Line.good (leftWeight ‖q.1‖) (rightWeight ‖q.1‖) q.2 (v w))
    {z : Z} (hz : ‖z‖ ≤ R) (hb : (v (0,z)).2 = 0) : ‖H.symm (0,z)‖ < 1 := by
  have he : cut R (0,z) = (0,z) :=
    Prod.ext (clip_eq (by norm_num) (by simp)) (clip_eq (by linarith) hz)
  have hh := hv (0,z)
  rw [he] at hh
  obtain ⟨ht,hx⟩ := line_zero hh.1 hh.2 hb
  exact zero_in hn hc (by simp) ht hx

/-- Separating the inner zeros from the exterior ones. The second component
    becomes a unit multiple of the normal coordinate on the small disk, and
    is identically 1 on the far part of the zero slice. -/
theorem factor {F : X → Y} {H : D ≃ₜ W} (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H) :
    ∃ (R : ℝ) (a : D → ℂ) (b : W → ℂ), Continuous a ∧ Continuous b ∧
      (∀ p, ‖p‖ ≤ 1 → a p ≠ 0 ∧ b (H p) = p.2 * a p) ∧
      (∀ z : Z, b (0,z) = 0 → ‖H.symm (0,z)‖ < 1) ∧
      (∀ z : Z, R ≤ ‖z‖ → b (0,z) = 1) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : D) 1).exists_bound_of_continuousOn
    H.continuous.snd.continuousOn
  let R := max 3 (M+1)
  have hR : 2 < R := lt_max_of_lt_left (by norm_num)
  have hr : 0 < R := by linarith
  have bound (p : D) (hp : ‖p‖ ≤ 1) : ‖(H p).2‖ < R :=
    lt_max_of_lt_right (lt_of_le_of_lt (hM p (mem_closedBall_zero_iff.mpr hp)) (by linarith))
  obtain ⟨v,hv,hg⟩ := transport hn hc R hR
  have nz (z : Z) (h : ‖z‖ = R) : (v (0,z)).2 ≠ 0 := by
    intro hz
    have ha := at_zero hn hc hR v hg h.le hz
    have hb := bound (H.symm (0,z)) ha.le
    simp [h] at hb
  obtain ⟨B,hB,hBne,hBext⟩ := Exterior.fill R hr (fun z => (v (0,z)).2) (by fun_prop) nz
  let a : D → ℂ := fun p => (v (H p)).1 / B (H p).2
  let b : W → ℂ := fun w => (v (w.1,clip R w.2)).2 / B (clip R w.2)
  have hclip : Continuous (clip (E:=Z) R) := clip_cont hr
  have far (z : Z) (hz : R ≤ ‖z‖) : b (0,z) = 1 := by
    change (v (0,clip R z)).2 / B (clip R z) = 1
    rw [← hBext _ (clip_norm hr hz),div_self (hBne _)]
  refine ⟨R,a,b,(hv.fst.comp H.continuous).div (hB.comp H.continuous.snd) (fun _ => hBne _),
    ?_,?_,?_,far⟩
  · unfold b
    exact (hv.snd.comp (continuous_fst.prodMk (hclip.comp continuous_snd))).div
      (hB.comp (hclip.comp continuous_snd)) (fun _ => hBne _)
  · intro p hp
    have hy := small_out hn hc hp
    have hz := (bound p hp).le
    have he : cut R (H p) = H p :=
      Prod.ext (clip_eq (by norm_num) hy) (clip_eq hr hz)
    have hvp := hg (H p)
    rw [he,Homeomorph.symm_apply_apply] at hvp
    have h₁ := hvp.2.1
    rw [left_one _ (norm_prod_le_iff.mp hp).1, Complex.ofReal_one,one_mul] at h₁
    have h₂ : (v (H p)).1 ≠ 0 := by
      intro h
      exact hvp.1 (Prod.ext h (by rw [h₁,h,mul_zero]; rfl))
    refine ⟨div_ne_zero h₂ (hBne _),?_⟩
    unfold b a
    rw [clip_eq hr hz,Prod.mk.eta,h₁,mul_div_assoc]
  · intro z h
    rcases le_total R ‖z‖ with hz|hz
    · exact (one_ne_zero ((far z hz).symm.trans h)).elim
    · change (v (0,clip R z)).2 / B (clip R z) = 0 at h
      rw [clip_eq hr hz] at h
      apply at_zero hn hc hR v hg hz
      exact (div_eq_zero_iff.mp h).resolve_right (hBne _)

end Separation
end ReLU53Separation

end


-- Escape
noncomputable section
open Set Metric Topology
open scoped unitInterval ComplexConjugate
namespace ReLU53Separation

abbrev Out := Y × ℂ
abbrev Punct (E : Type) [Zero E] := {v : E // v ≠ 0}

/-- Homotopies in the complement of the origin, with endpoints written as
    functions to the vector space, to keep the algebra of the coordinates visible. -/
def Moves {A E : Type} [TopologicalSpace A] [TopologicalSpace E] [Zero E]
    (a b : A → E) : Prop :=
  ∃ f g : C(A,Punct E), (∀ x, (f x).val = a x) ∧ (∀ x, (g x).val = b x) ∧
    f.Homotopic g

namespace Moves
variable {A E : Type} [TopologicalSpace A] [TopologicalSpace E] [Zero E]
    {a b c : A → E}

lemma trans (h : Moves a b) (h' : Moves b c) : Moves a c := by
  obtain ⟨f,g,hf,hg,hfg⟩ := h
  obtain ⟨u,v,hu,hv,huv⟩ := h'
  have e : g = u := ContinuousMap.ext fun x => Subtype.ext ((hg x).trans (hu x).symm)
  subst u
  exact ⟨f,v,hf,hv,hfg.trans huv⟩

lemma of_path (H : I × A → E) (hH : Continuous H)
    (h0 : ∀ x, H (0,x) = a x) (h1 : ∀ x, H (1,x) = b x)
    (hne : ∀ s x, H (s,x) ≠ 0) : Moves a b := by
  let F : C(I × A,Punct E) := ⟨fun p => ⟨H p,hne p.1 p.2⟩,hH.subtype_mk _⟩
  let f (t : I) : C(A,Punct E) := ⟨fun x => F (t,x),by fun_prop⟩
  exact ⟨f 0, f 1, h0, h1, ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩⟩

lemma linear {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a b : A → U} (ha : Continuous a) (hb : Continuous b)
    (hne : ∀ s : I, ∀ x, a x + (s:ℝ) • (b x - a x) ≠ 0) : Moves a b := by
  exact of_path (fun p => a p.2 + (p.1 : ℝ) • (b p.2 - a p.2))
    (by fun_prop) (by simp) (by simp) hne

end Moves

def conePair (F : X → Y) (p : D) : Out := (F p.1,p.2)

def Essential (F : X → Y) : Prop :=
  ¬ ∃ c : Out, Moves (fun p : Punct D => conePair F p.val) (fun _ => c)

namespace Escape
abbrev S := sphere (0 : D) 1

lemma nn {F : X → Y} (hn : ∀ x, ‖F x‖ = ‖x‖) (p : D) (hp : p ≠ 0) :
    conePair F p ≠ 0 := by
  intro h
  have he : F p.1 = 0 := congrArg Prod.fst h
  have he' := hn p.1
  rw [he,norm_zero] at he'
  exact hp (Prod.ext (norm_eq_zero.mp he'.symm) (show p.2 = 0 from congrArg Prod.snd h))

lemma from_cone {A : Type} [TopologicalSpace A] {u : A → D} (hu : Continuous u)
    (hs : ∀ x, ‖u x‖ = 1)
    {F : X → Y} {H : D ≃ₜ W} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖) (hc : Close F H)
    {a : D → ℂ} {b : W → ℂ} (ha : Continuous a)
    (hi : ∀ p, ‖p‖ ≤ 1 → a p ≠ 0 ∧ b (H p) = p.2 * a p) :
    Moves (fun x => conePair F (u x)) (fun x => ((H (u x)).1, b (H (u x)) / a 0)) := by
  have ha0 := (hi 0 (by simp)).1
  let G : I × A → Out := fun p =>
    (F (u p.2).1 + (p.1 : ℝ) • ((H (u p.2)).1 - F (u p.2).1),
      (u p.2).2 * (a ((p.1 : ℝ) • u p.2) / a 0))
  refine Moves.of_path G (by unfold G; fun_prop) ?_ ?_ ?_
  · intro x
    simp [G,conePair,ha0]
  · intro x
    simp [G,(hi (u x) (hs x).le).2,mul_div_assoc]
  · intro t x he
    have hp : ‖(t:ℝ) • u x‖ ≤ 1 := by
      rw [norm_smul,hs,mul_one,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      exact t.property.2
    have hz : (u x).2 = 0 := (mul_eq_zero.mp
      (show (u x).2 * (a ((t:ℝ) • u x) / a 0) = 0 from congrArg Prod.snd he)).resolve_right
        (div_ne_zero (hi _ hp).1 ha0)
    have hn1 := hs x
    rw [Prod.norm_def,hz,norm_zero,max_eq_left (norm_nonneg _)] at hn1
    have h₁ : F (u x).1 + (t:ℝ) • ((H (u x)).1 - F (u x).1) = 0 := congrArg Prod.fst he
    have heq := congrArg norm (eq_neg_of_add_eq_zero_left h₁)
    rw [hn,hn1,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1] at heq
    have hh := hc (u x) (by rw [hs]; norm_num)
    nlinarith [t.property.1,t.property.2,norm_nonneg ((H (u x)).1 - F (u x).1)]

lemma outside {a : D → ℂ} {b : W → ℂ} {H : D ≃ₜ W} (ha0 : a 0 ≠ 0)
    (hi : ∀ z : Z, b (0,z) = 0 → ‖H.symm (0,z)‖ < 1)
    (p : D) (hp : 1 ≤ ‖p‖) : ((H p).1, b (H p) / a 0) ≠ (0 : Out) := by
  intro h
  have hy : (H p).1 = 0 := congrArg Prod.fst h
  have hb : b (H p) = 0 := (div_eq_zero_iff.mp
    (show b (H p) / a 0 = 0 from congrArg Prod.snd h)).resolve_right ha0
  have he : (0,(H p).2) = H p := Prod.ext hy.symm rfl
  have hh := hi (H p).2 (he.symm ▸ hb)
  rw [he,Homeomorph.symm_apply_apply] at hh
  exact not_lt.mpr hp hh

lemma outwards {A : Type} [TopologicalSpace A] {u : A → D} (hu : Continuous u)
    (hs : ∀ x, ‖u x‖ = 1) {a : D → ℂ} {b : W → ℂ} {H : D ≃ₜ W}
    (ha0 : a 0 ≠ 0) (hb : Continuous b) (hi : ∀ z : Z, b (0,z) = 0 → ‖H.symm (0,z)‖ < 1)
    (R : ℝ) (hfar : ∀ z : Z, R ≤ ‖z‖ → b (0,z) = 1) :
    Moves (fun x => ((H (u x)).1, b (H (u x)) / a 0))
      (fun _ => ((0 : Y), (1 : ℂ) / a 0)) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : W) R).exists_bound_of_continuousOn
    H.symm.continuous.continuousOn
  let T : ℝ := max 0 M
  have ht : 0 ≤ T := le_max_left _ _
  let p : I × A → D := fun q => (1 + (q.1 : ℝ)*T) • u q.2
  have hp : Continuous p := by unfold p; fun_prop
  have hp' (t : I) (x : A) : ‖p (t,x)‖ = 1 + (t:ℝ)*T := by
    dsimp [p]
    rw [norm_smul,hs,mul_one,Real.norm_eq_abs,abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg t.property.1 ht))]
  let w : A → W := fun x => H (p (1,x))
  have hw : Continuous w := by unfold w; fun_prop
  have hw' (x : A) (h : (w x).1 = 0) : b (w x) = 1 := by
    have hbound : R ≤ ‖w x‖ := by
      by_contra! hh
      have hM' := hM (w x) (mem_closedBall_zero_iff.mpr hh.le)
      simp only [w, Homeomorph.symm_apply_apply,hp',show ((1:I):ℝ)=1 from rfl,one_mul] at hM'
      linarith [show M ≤ T from le_max_right _ _]
    have he : w x = (0,(w x).2) := Prod.ext h rfl
    rw [Prod.norm_def,h,norm_zero,max_eq_right (norm_nonneg _)] at hbound
    exact (congrArg b he).trans (hfar _ hbound)
  have move1 : Moves (fun x => ((H (u x)).1, b (H (u x)) / a 0))
      (fun x => ((w x).1,b (w x) / a 0)) := by
    refine Moves.of_path (fun q => ((H (p q)).1,b (H (p q)) / a 0))
      (by fun_prop (disch := exact ha0)) (by simp [p]) (fun _ => rfl) ?_
    intro t x
    apply outside ha0 hi
    rw [hp']
    exact le_add_of_nonneg_right (mul_nonneg t.property.1 ht)
  have move2 : Moves (fun x => ((w x).1,b (w x) / a 0)) (fun x => ((w x).1, (1:ℂ)/a 0)) := by
    refine Moves.linear (by fun_prop (disch := exact ha0)) (by fun_prop (disch := exact ha0)) ?_
    intro s x e
    have he := congrArg Prod.fst e
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, sub_self, smul_zero, add_zero,
      Prod.fst_zero] at he
    have he' := congrArg Prod.snd e
    simp [hw' x he,ha0] at he'
  refine (move1.trans move2).trans (Moves.linear (by fun_prop (disch := exact ha0))
    continuous_const ?_)
  intro s x h
  have hh := congrArg Prod.snd h
  simp [ha0] at hh

/-- Radial change of scale in the punctured source. -/
lemma radial {F : X → Y} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖) :
    ∃ u : Punct D → D, Continuous u ∧ (∀ x, ‖u x‖ = 1) ∧
      Moves (fun x : Punct D => conePair F x.val) (fun x => conePair F (u x)) := by
  have hnz (x : Punct D) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  let u : Punct D → D := fun x => ‖x.val‖⁻¹ • x.val
  have hi : Continuous (fun x : Punct D => ‖x.val‖⁻¹) := continuous_subtype_val.norm.inv₀ hnz
  refine ⟨u,hi.smul continuous_subtype_val,?_,?_⟩
  · intro x; simp [u,norm_smul,hnz x]
  · let r : I × Punct D → ℝ := fun p => (1 - (p.1:ℝ)) + (p.1:ℝ) * ‖p.2.val‖⁻¹
    have hr : Continuous r := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hi.comp continuous_snd))
    refine Moves.of_path (fun p => conePair F (r p • p.2.val)) (by unfold conePair; fun_prop)
      (by simp [r]) (by simp [r,u]) ?_
    intro t x
    apply nn hn
    have hpos : 0 < r (t,x) := by
      unfold r
      dsimp
      rcases lt_or_eq_of_le t.property.2 with h|h
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h)
          (mul_nonneg t.property.1 (inv_nonneg.mpr (norm_nonneg _)))
      · rw [h,sub_self,zero_add,one_mul]
        exact inv_pos.mpr (norm_pos_iff.mpr x.property)
    exact smul_ne_zero hpos.ne' x.property

theorem obstruction {F : X → Y} (hf : Continuous F) (hn : ∀ x, ‖F x‖ = ‖x‖)
    (he : Essential F) (H : D ≃ₜ W) : ¬ Close F H := by
  intro hc
  obtain ⟨R,a,b,ha,hb,hi,hz,ho⟩ := Separation.factor hn hc
  obtain ⟨u,hu,hs,hr⟩ := radial hf hn
  exact he ⟨_,(hr.trans (from_cone hu hs hf hn hc ha hi)).trans
    (outwards hu hs (hi 0 (by simp)).1 hb hz R ho)⟩

end Escape
end ReLU53Separation

end


open ReLU53Separation

theorem OMA.solution : OMA.R_g_relu_minimal_width_5_3_R2.H2 := by
  intro F hf hn H hc
  by_contra h
  exact Escape.obstruction (F := F) hf hn h H hc
