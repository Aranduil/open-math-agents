import OMAStatements.S_mo_313323
import Mathlib

/-!
# Characters of the countable torus and asymmetric Fourier trees

The common enumeration is Pel.order. Pel.endpoint_dyadic controls the exact
finite projections at all dyadic exponents. Pel.basis_of_bound takes their
uniform bound at the requested p.
-/

noncomputable section
open MeasureTheory Filter Set Module OMA.S_mo_313323
open scoped ENNReal ComplexConjugate
namespace Pel
abbrev Freq := ℕ →₀ ℤ

def ch (k : Freq) : TorusOmega →* Circle where
  toFun x := k.prod fun j a => x j ^ a
  map_one' := by simp [Finsupp.prod]
  map_mul' x y := by simp [Finsupp.prod, mul_zpow, Finset.prod_mul_distrib]

lemma ch_cont (k : Freq) : Continuous (ch k) := by
  change Continuous (fun x : TorusOmega => ∏ j ∈ k.support, x j ^ k j)
  fun_prop

def X (k : Freq) : C(TorusOmega, ℂ) := ⟨fun x => ch k x, continuous_subtype_val.comp (ch_cont k)⟩

@[simp] lemma X_zero : X 0 = 1 := by ext1; simp [X, ch]
lemma X_add (k l : Freq) : X (k+l) = X k * X l := by
  ext1 x
  change (↑((k+l).prod fun j a => x j ^ a) : ℂ) = _
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => zpow_add _ _ _)]
  rfl

lemma X_neg (k : Freq) : X (-k) = star (X k) := by
  ext1 x
  have h : ch (-k) x = (ch k x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Circle.coe_injective
    rw [Circle.coe_mul]
    change (X (-k) * X k) x = _
    rw [← X_add, neg_add_cancel, X_zero]
    rfl
  exact (congrArg (fun z : Circle => (z : ℂ)) h).trans (Circle.coe_inv_eq_conj _)

@[simp] lemma X_single (i : ℕ) (x : TorusOmega) :
    X (Finsupp.single i 1) x = (x i : ℂ) := by
  simp [X, ch, Finsupp.prod_single_index]

lemma X_dense : (Submodule.span ℂ (range X)).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(TorusOmega, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range X)
      star_mem' := by
        change Algebra.adjoin ℂ (range X) ≤ star (Algebra.adjoin ℂ (range X))
        apply Algebra.adjoin_le
        rintro _ ⟨k,rfl⟩
        exact Algebra.subset_adjoin ⟨-k,X_neg k⟩ }
  have hs : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine ⟨_,⟨X (Finsupp.single i 1),Algebra.subset_adjoin ⟨_,rfl⟩,rfl⟩,?_⟩
    change X _ x ≠ X _ y
    rw [X_single, X_single]
    exact fun e => hi (Circle.coe_injective e)
  have ha : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range X) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0,X_zero⟩ ?_) Submodule.subset_span
    rintro _ _ _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
    exact ⟨k+l,X_add k l⟩
  rw [← ha]
  exact congrArg (fun B : StarSubalgebra ℂ C(TorusOmega, ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hs)

scoped instance : MeasurableSpace Circle := borel Circle
scoped instance : BorelSpace Circle := ⟨rfl⟩

def ν : Measure Circle := Measure.haarMeasure ⊤
  deriving Measure.IsHaarMeasure
instance : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩

section
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

def restrictHom (d : ℕ) : TorusOmega →* (Fin d → Circle) where
  toFun x j := x j
  map_one' := rfl
  map_mul' _ _ := rfl

lemma marginal (d : ℕ) : MeasurePreserving (restrictHom d) μ (Measure.pi fun _ => ν) := by
  have hc : Continuous (restrictHom d) := continuous_pi fun j => continuous_apply j.val
  have hs : Function.Surjective (restrictHom d) := by
    intro x
    refine ⟨fun i => if hi : i < d then x ⟨i,hi⟩ else 1, ?_⟩
    ext1 i
    simp [restrictHom]
  have := Measure.isHaarMeasure_map_of_isFiniteMeasure μ (restrictHom d) hc hs
  have := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable (μ := μ)
  exact ⟨hc.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

lemma orth (k : Freq) : ∫ x, X k x ∂μ = if k = 0 then 1 else 0 := by
  split
  · subst k; simp
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! hn
      exact h (Finsupp.ext hn)
    have : NeZero (k i) := ⟨hi⟩
    obtain ⟨z,hz⟩ := (Circle.isQuotientCoveringMap_zpow (k i)).surjective (Circle.exp Real.pi)
    let y : TorusOmega := Function.update 1 i z
    have hy : X k y ≠ 1 := by
      have e : ch k y = z ^ k i := by
        change k.prod (fun j a => y j ^ a) = _
        rw [Finsupp.prod_eq_single i (by intro b _ hb; simp [y,hb]) (by simp)]
        simp [y]
      change (ch k y : ℂ) ≠ 1
      change z ^ k i = Circle.exp Real.pi at hz
      rw [e,hz]
      exact fun a => Circle.exp_pi_ne_one (Circle.coe_injective a)
    have he : X k y * (∫ x, X k x ∂μ) = 1 * (∫ x, X k x ∂μ) := by
      rw [← integral_const_mul, one_mul, ← integral_mul_left_eq_self (μ := μ) (fun x => X k x) y]
      simp [X,map_mul]
    exact (mul_eq_mul_right_iff.mp he).resolve_left hy

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

abbrev wave (k : Freq) := ContinuousMap.toLp p μ ℂ (X k)

omit [μ.IsHaarMeasure] in
lemma wave_char (k : Freq) : IsCharacterElem (wave μ p k) :=
  ⟨ch k, ch_cont k, ContinuousMap.coeFn_toLp μ (X k)⟩

lemma wave_dense (hp : p ≠ ∞) :
    (Submodule.span ℂ (range (wave μ p))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← range_comp, Function.comp_def] using (ContinuousMap.toLp_denseRange ℂ μ ℂ hp).topologicalClosure_map_submodule X_dense

local instance : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩

def coeff (k : Freq) : Lp ℂ p μ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ p.conjExponent p (wave μ p.conjExponent (-k))

lemma coeff_wave (k l : Freq) :
    coeff μ p k (wave μ p l) = if k = l then 1 else 0 := by
  rw [coeff, ContinuousLinearMap.lpPairing_eq_integral]
  have h := orth μ (-k+l)
  simp only [X_add, neg_add_eq_zero] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ContinuousMap.coeFn_toLp (p := p.conjExponent) (𝕜 := ℂ) μ (X (-k)),
    ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ (X l)] with x hx hy
  exact congrArg₂ (· * ·) hx hy
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : ℕ → E) (c : ℕ → E →L[ℂ] ℂ)

def partialSum (n : ℕ) : E →L[ℂ] E :=
  ∑ i ∈ Finset.range n, (c i).smulRight (e i)

lemma partialSum_apply (n : ℕ) (x : E) :
    partialSum e c n x = ∑ i ∈ Finset.range n, c i x • e i := by
  simp [partialSum]

theorem basisCriterion
    (hb : ∀ i j, c i (e j) = if i = j then 1 else 0)
    (hd : (Submodule.span ℂ (range e)).topologicalClosure = ⊤)
    {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ n x, ‖partialSum e c n x‖ ≤ C * ‖x‖) : IsSchauderBasis e := by
  intro x
  refine ⟨fun i => c i x, ?_, ?_⟩
  · have fix (y) (hy : y ∈ Submodule.span ℂ (range e)) :
        ∀ᶠ n in atTop, partialSum e c n y = y := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        filter_upwards [eventually_gt_atTop j] with n hn
        simp [partialSum_apply, hb, ite_smul, hn]
      | zero => simp
      | add a b _ _ ha hb =>
        filter_upwards [ha,hb] with n hn hm
        rw [map_add,hn,hm]
      | smul t a _ ha =>
        filter_upwards [ha] with n hn
        rw [map_smul,hn]
    simp_rw [← partialSum_apply]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨y,hy,hxy⟩ := (Submodule.dense_iff_topologicalClosure_eq_top.mpr hd).exists_dist_lt
      x (show 0 < ε / (C+1) by positivity)
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hxy
    filter_upwards [fix y hy] with n hn
    calc
      _ ≤ dist (partialSum e c n x) y + dist y x := dist_triangle _ _ _
      _ = ‖partialSum e c n (x-y)‖ + ‖x-y‖ := by
        rw [dist_comm y, dist_eq_norm, dist_eq_norm, map_sub, hn]
      _ < ε := by linarith [hu n (x-y)]
  · intro b h
    funext j
    refine tendsto_nhds_unique (Filter.Tendsto.congr' ?_ tendsto_const_nhds) ((c j).continuous.tendsto x |>.comp h)
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [Function.comp, map_sum, hb, hn]
end

/- Width and preorder indices are zero based. Height h means h+1 decisions. -/
def width (d r : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => let w := width d r i; 2^(i+3) * d * w * (2*w+1)^d

lemma width_mono {d r : ℕ} (hd : 0 < d) : Monotone (width d r) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [width]
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_right _ (by positivity))

namespace Tree
variable (w : ℕ → ℕ)

/-- First unused preorder index after the subtree rooted at n. -/
def stop : ℕ → ℕ → ℕ
  | 0, n => n+1
  | h+1, n => (stop h)^[2*w n+1] (n+1)

def start (h n u : ℕ) := (stop w h)^[u] (n+1)

lemma start_zero (h n : ℕ) : start w h n 0 = n+1 := rfl

lemma start_succ (h n u : ℕ) :
    start w h n (u+1) = stop w h (start w h n u) := Function.iterate_succ_apply' _ _ _

lemma stop_gt (h n : ℕ) : n < stop w h n := by
  induction h generalizing n with
  | zero => exact Nat.lt_succ_self _
  | succ h ih =>
    have hm : StrictMono (start w h n) := strictMono_nat_of_lt_succ fun u => by
      rw [start_succ]; apply ih
    exact lt_of_lt_of_le (show n < start w h n 0 from Nat.lt_succ_self _) (hm.monotone (Nat.zero_le _))

lemma rises (h n : ℕ) : StrictMono (start w h n) :=
  strictMono_nat_of_lt_succ fun u => by rw [start_succ]; apply stop_gt

def slot (n : ℕ) (a : ℤ) := ((w n : ℤ) - a).toNat

lemma slot_bound {n : ℕ} {a : ℤ} (ha : a.natAbs ≤ w n) : slot w n a ≤ 2*w n := by
  unfold slot; omega

/-- Return the last decision index of a leaf. Reject at the first failed digit. -/
def walk : ℕ → ℕ → ℕ → Freq → Option ℕ
  | 0, n, j, k => if (k j).natAbs ≤ w n then some n else none
  | h+1, n, j, k => if (k j).natAbs ≤ w n then
      walk h (start w h n (slot w n (k j))) (j+1) k else none

variable {w} {h n j i m : ℕ} {k : Freq}

lemma bounds (hw : Monotone w) (e : walk w h n j k = some m) :
    n+h ≤ m ∧ m < stop w h n ∧ ∀ b, j ≤ b → b ≤ j+h → (k b).natAbs ≤ w m := by
  induction h generalizing n j with
  | zero =>
    rw [walk] at e
    split at e
    · rename_i ha
      cases e
      exact ⟨le_rfl,Nat.lt_succ_self _,fun b hb hb' => by simpa [show b = j by omega] using ha⟩
    · contradiction
  | succ h ih =>
    rw [walk] at e
    split at e
    · rename_i ha
      obtain ⟨hl,hr,hb⟩ := ih e
      have hs : n+1 ≤ start w h n (slot w n (k j)) :=
        (rises w h n).monotone (Nat.zero_le _)
      rw [← start_succ] at hr
      refine ⟨by omega, lt_of_lt_of_le hr ((rises w h n).monotone
        (Nat.succ_le_succ (slot_bound w ha))), fun b h₁ h₂ => ?_⟩
      rcases eq_or_lt_of_le h₁ with rfl | he
      · exact ha.trans (hw (by omega))
      · exact hb b he (by omega)
    · contradiction

lemma reject (hw : Monotone w) (e : walk w h n j k = none) :
    ∃ b, j ≤ b ∧ b ≤ j+h ∧ w n < (k b).natAbs := by
  induction h generalizing n j with
  | zero =>
    rw [walk] at e
    split at e
    · contradiction
    · exact ⟨j,le_rfl,le_rfl,by omega⟩
  | succ h ih =>
    rw [walk] at e
    split at e
    · obtain ⟨b,h₁,h₂,hb⟩ := ih e
      have hl : n+1 ≤ start w h n (slot w n (k j)) :=
        (rises w h n).monotone (Nat.zero_le _)
      exact ⟨b,by omega,by omega,lt_of_le_of_lt (hw (by omega)) hb⟩
    · exact ⟨j,le_rfl,by omega,by omega⟩

/-- A first-mismatch test. At a terminal node the pivot is one above the upper endpoint. -/
inductive Path : ℕ → ℕ → (Freq → Prop) → Prop
  | last (j h r : ℕ) : Path j h (fun k => (k j).natAbs ≤ r)
  | branch {j h : ℕ} {P : Freq → Prop} (r : ℕ) (a : ℤ) (ha : a.natAbs ≤ r)
      (hp : Path (j+1) h P) :
      Path j (h+1) (fun k => (k j).natAbs ≤ r ∧ (k j < a ∨ k j = a ∧ P k))

def Spec (w : ℕ → ℕ) (h n j i : ℕ) (P : Freq → Prop) : Prop :=
  Path j h P ∧
  (∀ k m, walk w h n j k = some m → (P k ↔ i ≤ m)) ∧
  (∀ k, walk w h n j k = none → P k →
    i+1 < stop w h n ∧ ∃ b, j ≤ b ∧ b ≤ j+h ∧ w (i+1) < (k b).natAbs)

lemma locate {f : ℕ → ℕ} {l : ℕ} (hl : f 0 ≤ i) (hr : i < f l) :
    ∃ u, u < l ∧ f u ≤ i ∧ i < f (u+1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases e : f l ≤ i
    · exact ⟨l,by omega,e,hr⟩
    · obtain ⟨u,hu,ha,hb⟩ := ih (by omega)
      exact ⟨u,by omega,ha,hb⟩

/-- Compare a path with all accepted words and locate the obstruction on false positives. -/
lemma paths (hw : Monotone w) (hl : n ≤ i) (hr : i < stop w h n) (j : ℕ) :
    ∃ P, Spec w h n j i P := by
  induction h generalizing n j with
  | zero =>
    rw [stop] at hr
    refine ⟨_, .last j 0 (w n), ?_, ?_⟩
    · intro k m e
      rw [walk] at e
      split at e
      · cases e; exact iff_of_true (by assumption) (by omega)
      · contradiction
    · intro k e hk
      rw [walk,if_pos hk] at e
      contradiction
  | succ h ih =>
    have up (a : ℤ) (ha : a.natAbs ≤ w n) :
        stop w h (start w h n (slot w n a)) ≤ stop w (h+1) n := by
      rw [← start_succ]
      exact (rises w h n).monotone (Nat.succ_le_succ (slot_bound w ha))
    rcases hl.eq_or_lt with heq | hn
    · subst i
      refine ⟨_, .last j (h+1) (w n), ?_, ?_⟩
      · intro k m e
        have he := (bounds hw e).1
        rw [walk] at e
        split at e
        · exact iff_of_true (by assumption) (by omega)
        · contradiction
      · intro k e hk
        rw [walk,if_pos hk] at e
        have hh : n+1 ≤ start w h n (slot w n (k j)) :=
          (rises w h n).monotone (Nat.zero_le _)
        obtain ⟨b,h₁,h₂,hb⟩ := reject hw e
        exact ⟨lt_of_lt_of_le (lt_of_le_of_lt hh (stop_gt w h _)) (up _ hk),
          b,by omega,by omega,lt_of_le_of_lt (hw hh) hb⟩
    obtain ⟨u,hu,hi,hi'⟩ := locate (f := start w h n) (l := 2*w n+1) hn hr
    rw [start_succ] at hi'
    obtain ⟨P,hP,h₁,h₂⟩ := ih hi hi' (j+1)
    let a : ℤ := (w n : ℤ) - u
    have ha : a.natAbs ≤ w n := by unfold a; omega
    have ea : slot w n a = u := by unfold slot a; omega
    have small (z : ℤ) (hz : z < a) : i+1 ≤ start w h n (slot w n z) := by
      rw [← start_succ] at hi'
      exact le_trans hi' ((rises w h n).monotone (by unfold slot; unfold a at hz; omega))
    refine ⟨_, .branch (w n) a ha hP, ?_, ?_⟩
    · intro k m e
      rw [walk] at e
      split at e
      · rename_i hk
        obtain ⟨hm,hm',_⟩ := bounds hw e
        simp only [hk, true_and]
        rcases lt_trichotomy (k j) a with hs | he | hg
        · have := small _ hs
          exact iff_of_true (.inl hs) (by omega)
        · rw [he,ea] at e
          rw [he, lt_self_iff_false, false_or, and_iff_right rfl]; exact h₁ k m e
        · rw [← start_succ] at hm'
          have hlt : slot w n (k j) + 1 ≤ u := by unfold slot; unfold a at hg; omega
          have := (rises w h n).monotone hlt
          exact iff_of_false (by rintro (hlt|⟨he,_⟩) <;> omega) (by omega)
      · contradiction
    · rintro k e ⟨hk,hk'⟩
      rw [walk,if_pos hk] at e
      rcases hk' with hs | ⟨he,hp⟩
      · have hh := small _ hs
        obtain ⟨b,hb,hb',hb''⟩ := reject hw e
        exact ⟨lt_of_lt_of_le (lt_of_le_of_lt hh (stop_gt w h _)) (up _ hk),
          b,by omega,by omega,lt_of_le_of_lt (hw hh) hb''⟩
      · rw [he,ea] at e
        obtain ⟨hi'',b,hb,hb',hb''⟩ := h₂ k e hp
        have hh := up _ ha
        rw [ea] at hh
        exact ⟨hi''.trans_le hh,b,by omega,by omega,hb''⟩
end Tree

/-- Interval data for (4). The test at j uses the half-open interval [l j,b j). -/
def Along (j a : ℕ) (l b : ℕ → ℤ) (k : Freq) :=
  ∃ i, j ≤ i ∧ i ≤ a ∧ (∀ u, j ≤ u → u < i → k u = b u) ∧ l i ≤ k i ∧ k i < b i

lemma Tree.Path.intervals {j h : ℕ} {P} (hp : Tree.Path j h P) :
    ∃ a, j ≤ a ∧ a ≤ j+h ∧ ∃ l b, ∀ k, P k ↔ Along j a l b k := by
  induction hp with
  | last j h r =>
    refine ⟨j,le_rfl,by omega,fun _ => -(r:ℤ),fun _ => (r:ℤ)+1,fun k => ?_⟩
    simp only [Along]
    constructor
    · exact fun hk => ⟨j,le_rfl,le_rfl,fun u h₁ h₂ => by omega,by omega,by omega⟩
    · rintro ⟨i,h₁,h₂,_,h₃,h₄⟩
      obtain rfl : i = j := by omega
      omega
  | @branch j h P r v hv hp ih =>
    obtain ⟨a,ha,ha',l,b,he⟩ := ih
    refine ⟨a,by omega,by omega,Function.update l j (-(r:ℤ)),Function.update b j v,fun k => ?_⟩
    simp only [he]
    constructor
    · rintro ⟨hk,hl | ⟨hk',i,hi,hi',ht,h₁,h₂⟩⟩
      · exact ⟨j,le_rfl,by omega,fun u h₁ h₂ => by omega,by simp; omega,by simpa using hl⟩
      · refine ⟨i,by omega,hi',?_,?_,?_⟩
        · intro u hu hu'
          rcases hu.eq_or_lt with rfl | e
          · simpa using hk'
          · simpa [e.ne'] using ht u e hu'
        · simpa [show i ≠ j by omega] using h₁
        · simpa [show i ≠ j by omega] using h₂
    · rintro ⟨i,hi,hi',ht,h₁,h₂⟩
      rcases hi.eq_or_lt with rfl | e
      · simp at h₁ h₂
        exact ⟨by omega,.inl h₂⟩
      · have h₃ := ht j le_rfl e
        simp at h₃
        refine ⟨by omega,.inr ⟨h₃,i,e,hi',?_,?_,?_⟩⟩
        · intro u hu hu'
          simpa [show u ≠ j by omega] using ht u (by omega) hu'
        · simpa [e.ne'] using h₁
        · simpa [e.ne'] using h₂

open scoped Classical

def Flat (d : ℕ) (k : Freq) := ∀ j, d ≤ j → k j = 0
def Fits (d r : ℕ) (k : Freq) := ∀ j, j < d → (k j).natAbs ≤ r

def pad {d : ℕ} (a : Fin d → ℤ) : Freq :=
  Finsupp.onFinset (Finset.range d) (fun j => if h : j < d then a ⟨j,h⟩ else 0)
    (by intro j h; simp only [Finset.mem_range]; split at h <;> simp_all)

def box (d r : ℕ) : Finset Freq :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) r).image pad

lemma mem_box {d r : ℕ} {k : Freq} : k ∈ box d r ↔ Flat d k ∧ Fits d r k := by
  rw [box,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simp [pad,not_lt.mpr hj]
    · have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha ⟨j,hj⟩)
      simp only [pad,Finsupp.onFinset_apply,dif_pos hj]
      omega
  · rintro ⟨hf,hk⟩
    refine ⟨fun j => k j, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_⟩
    · have := hk j j.isLt
      omega
    · ext j
      by_cases h : j < d
      · simp [pad,h]
      · simp [pad,h,hf j (by omega)]

lemma box_card (d r : ℕ) : (box d r).card ≤ (2*r+1)^d := by
  apply Finset.card_image_le.trans
  rw [Fintype.card_piFinset_const,Int.card_Icc,show ((r:ℤ)+1 - -(r:ℤ)).toNat = 2*r+1 by omega]

structure T where
  h : ℕ
  r : ℕ
  pos : 0 < r

namespace T
variable (t : T)
def d := t.h + 1
def w := width t.d t.r
def M := Tree.stop t.w t.h 0
def node := Tree.walk t.w t.h 0 0
lemma dpos : 0 < t.d := Nat.succ_pos _
lemma mpos : 0 < t.M := Tree.stop_gt _ _ _
lemma mono : Monotone t.w := width_mono t.dpos
lemma wpos (i : ℕ) : 0 < t.w i := lt_of_lt_of_le t.pos (t.mono (Nat.zero_le i))

def A := (box t.d (t.w t.M)).filter fun k => t.node k ≠ none

lemma node_bound {k m} (e : t.node k = some m) :
    t.d ≤ m+1 ∧ m < t.M ∧ Fits t.d (t.w m) k := by
  obtain ⟨hl,hr,hb⟩ := Tree.bounds t.mono e
  unfold d
  exact ⟨by omega,hr,fun j hj => hb _ (by omega) (by omega)⟩

lemma mem_A {k} : k ∈ t.A ↔ Flat t.d k ∧ t.node k ≠ none := by
  rw [A,Finset.mem_filter,mem_box]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun ⟨hf,hn⟩ => ⟨⟨hf,?_⟩,hn⟩⟩
  cases e : t.node k with
  | none => contradiction
  | some m =>
    obtain ⟨_,hm,hk⟩ := t.node_bound e
    exact fun j hj => (hk j hj).trans (t.mono hm.le)

lemma contains {k} (hf : Flat t.d k) (hk : Fits t.d t.r k) : k ∈ t.A := by
  refine t.mem_A.mpr ⟨hf,fun e => ?_⟩
  obtain ⟨b,_,hb,hb'⟩ := Tree.reject t.mono e
  exact (hk b (by unfold d; omega)).not_gt hb'

def B (i : ℕ) : Freq → Prop :=
  if hi : i < t.M then (Tree.paths t.mono (Nat.zero_le i) hi 0).choose else fun _ => False

lemma spec {i} (hi : i < t.M) : Tree.Spec t.w t.h 0 0 i (t.B i) := by
  rw [B,dif_pos hi]
  exact (Tree.paths t.mono (Nat.zero_le i) hi 0).choose_spec
end T

def tent (R a : ℕ) : ℝ := max 0 (1 - (a:ℝ)/R)

lemma tent_mem (R a : ℕ) : tent R a ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

lemma prod_loss {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have h₁ := Finset.prod_le_one (s := s) (f := f) (fun i _ => (h i).1) (fun i _ => (h i).2)
    nlinarith [(h a).2]

def fejer (d R : ℕ) (k : Freq) := ∏ j ∈ Finset.range d, tent R (k j).natAbs

lemma fejer_mem (d R : ℕ) (k : Freq) : fejer d R k ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (tent_mem _ _).1,
    Finset.prod_le_one (fun _ _ => (tent_mem _ _).1) (fun _ _ => (tent_mem _ _).2)⟩

lemma fejer_zero {d R j : ℕ} {k : Freq} (hr : 0 < R) (hj : j < d)
    (hk : R ≤ (k j).natAbs) : fejer d R k = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (by exact_mod_cast hr : (0:ℝ) < R)).mpr
    (by exact_mod_cast hk)))

lemma fejer_loss {d r : ℕ} {k : Freq} (R : ℕ) (hk : Fits d r k) :
    1 - fejer d R k ^ 2 ≤ 2 * d * (r:ℝ) / R := by
  have h : 1 - fejer d R k ≤ d * ((r:ℝ)/R) := by
    refine (prod_loss (s := Finset.range d) (fun j => tent_mem R (k j).natAbs)).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range d, (r:ℝ)/R := by
        refine Finset.sum_le_sum fun j hj => ?_
        have ha : ((k j).natAbs:ℝ) ≤ r := by exact_mod_cast hk j (Finset.mem_range.mp hj)
        have hb := div_le_div_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) R)
        unfold tent
        linarith [le_max_right (0:ℝ) (1-((k j).natAbs:ℝ)/R)]
      _ = _ := by simp
  rw [show 2 * (d:ℝ) * r / R = 2 * (d * ((r:ℝ)/R)) by ring]
  nlinarith [sq_nonneg (1 - fejer d R k)]

namespace T
variable (t : T)
def scale (i : ℕ) := if i = 0 then 1 else t.w i
def H (i : ℕ) (k : Freq) :=
  ∏ u ∈ Finset.Ico i t.M, fejer t.d (t.scale u) k ^ 2

/-- The real symbol of the proposed averaging operator, before removing the tail. -/
def mix (k : Freq) : ℝ := t.H 0 k + ∑ i ∈ Finset.range t.M,
    if t.B i k then t.H (i+1) k - t.H i k else 0

def blend (k : Freq) := if Flat t.d k then t.mix k else 0

lemma hit {k m} (e : t.node k = some m) : t.mix k = t.H (m+1) k := by
  have hm := (t.node_bound e).2.1
  unfold mix
  rw [← Finset.sum_filter]
  have eq : (Finset.range t.M).filter (fun i => t.B i k) = Finset.range (m+1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    by_cases hi : i < t.M
    · rw [(t.spec hi).2.1 k m e]; omega
    · omega
  rw [eq, Finset.sum_range_sub (fun i => t.H i k)]
  ring

lemma miss {k} (e : t.node k = none) : t.mix k = 0 := by
  have hz : t.H 0 k = 0 := by
    obtain ⟨b,_,hb,hb'⟩ := Tree.reject t.mono e
    apply Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl,t.mpos⟩)
    rw [scale,if_pos rfl, fejer_zero (k := k) (by decide : 0 < 1)
      (show b < t.d by unfold d; omega) (by omega),zero_pow (by decide : 2 ≠ 0)]
  unfold mix
  rw [hz,zero_add]
  refine Finset.sum_eq_zero fun i hi => ?_
  split
  · rename_i ha
    obtain ⟨hm,b,_,hb,hb'⟩ := (t.spec (Finset.mem_range.mp hi)).2.2 k e ha
    have hf : fejer t.d (t.scale (i+1)) k ^ 2 = 0 := by
      rw [scale,if_neg (by omega),fejer_zero (t.wpos _) (show b < t.d by unfold d; omega) hb'.le]
      norm_num
    have z (a : ℕ) (h : a ≤ i+1) : t.H a k = 0 :=
      Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨h,hm⟩) hf
    rw [z _ le_rfl,z _ (by omega),sub_zero]
  · rfl

def cost (i : ℕ) := 2 * (t.d:ℝ) * t.w (i-1) / t.w i
def charge (i : ℕ) (k : Freq) : ℝ :=
  if k ∈ box t.d (t.w (i-1)) then t.cost i else 0

lemma charge_pos (i k) : 0 ≤ t.charge i k := by
  unfold charge cost
  split <;> positivity

/-- A leaf pays only for scales strictly after its last decision. -/
lemma local_loss (k : Freq) :
    |(if k ∈ t.A then (1:ℝ) else 0) - t.blend k| ≤
      ∑ i ∈ Finset.Ico t.d t.M, t.charge i k := by
  have hp := Finset.sum_nonneg (s := Finset.Ico t.d t.M) (fun i _ => t.charge_pos i k)
  rw [blend]
  by_cases hf : Flat t.d k
  · rw [if_pos hf]
    cases e : t.node k with
    | none =>
      have hn : k ∉ t.A := fun h => (t.mem_A.mp h).2 e
      rw [if_neg hn,t.miss e,sub_zero,abs_zero]
      exact hp
    | some m =>
      have ha := t.mem_A.mpr ⟨hf,by rw [e]; simp⟩
      obtain ⟨hd,hm,hb⟩ := t.node_bound e
      have hs (i : ℕ) : fejer t.d (t.scale i) k ^ 2 ∈ Icc (0:ℝ) 1 := by
        obtain ⟨h₁,h₂⟩ := fejer_mem t.d (t.scale i) k
        exact ⟨sq_nonneg _,by nlinarith⟩
      have hh : t.H (m+1) k ≤ 1 :=
        Finset.prod_le_one (fun i _ => (hs i).1) (fun i _ => (hs i).2)
      rw [if_pos ha,t.hit e,abs_of_nonneg (sub_nonneg.mpr hh)]
      refine (prod_loss (s := Finset.Ico (m+1) t.M) hs).trans ?_
      refine le_trans (b := ∑ i ∈ Finset.Ico (m+1) t.M, t.charge i k) ?_
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_Ico.mpr ⟨hd.trans (Finset.mem_Ico.mp hi).1,
            (Finset.mem_Ico.mp hi).2⟩) (fun i _ _ => t.charge_pos i k))
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).1
      have hk : Fits t.d (t.w (i-1)) k :=
        fun j hj => (hb j hj).trans (t.mono (by omega))
      rw [charge,if_pos (mem_box.mpr ⟨hf,hk⟩),scale,if_neg (by omega)]
      exact fejer_loss _ hk
  · have hn : k ∉ t.A := fun h => hf (t.mem_A.mp h).1
    rw [if_neg hf,if_neg hn,sub_zero,abs_zero]
    exact hp

lemma step_eq (n : ℕ) :
    ((2*(t.w n:ℝ)+1)^t.d) * t.cost (n+1) = 1/2^(n+1:ℕ) - 1/2^(n+2:ℕ) := by
  have hw : t.w (n+1) = 2^(n+3) * t.d * t.w n * (2*t.w n+1)^t.d := by
    unfold w; rw [width]
  have ha := t.dpos
  have hb := t.wpos n
  rw [cost, Nat.add_sub_cancel,hw]
  push_cast
  rw [pow_add,pow_add,pow_add]
  field_simp
  ring

lemma charge_sum (s : Finset Freq) {i : ℕ} (hi : 0 < i) :
    ∑ k ∈ s, t.charge i k ≤ 1/(2:ℝ)^i - 1/2^(i+1) := by
  cases i with
  | zero => omega
  | succ n =>
    have hp : 0 ≤ t.cost (n+1) := by unfold cost; positivity
    unfold charge
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul, Nat.add_sub_cancel,
      ← t.step_eq n]
    apply mul_le_mul_of_nonneg_right _ hp
    have hc := Finset.card_le_card
      (show s.filter (fun k => k ∈ box t.d (t.w n)) ⊆ box t.d (t.w n) from
        fun _ hk => (Finset.mem_filter.mp hk).2)
    exact_mod_cast hc.trans (box_card _ _)

lemma d_le : t.d ≤ t.M := by
  have ha : (0:Freq) ∈ t.A := t.contains (by intro j _; simp) (by intro j _; simp)
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp (t.mem_A.mp ha).2
  exact (t.node_bound hm).1.trans (t.node_bound hm).2.1

def limit (d : ℕ) : ℝ := if d ≤ 1 then 0 else 1/2^d

theorem error (s : Finset Freq) :
    ∑ k ∈ s, |(if k ∈ t.A then (1:ℝ) else 0) - t.blend k| ≤ limit t.d := by
  refine (Finset.sum_le_sum (fun k _ => t.local_loss k)).trans ?_
  rw [Finset.sum_comm]
  by_cases hd : t.d ≤ 1
  · have hh : t.h = 0 := by unfold d at hd; omega
    simp [M,hh,Tree.stop,d,limit]
  · rw [limit,if_neg hd]
    refine (Finset.sum_le_sum fun i hi => t.charge_sum s
      (lt_of_lt_of_le t.dpos (Finset.mem_Ico.mp hi).1)).trans ?_
    rw [Finset.sum_sub_distrib, ← neg_sub, ← Finset.sum_sub_distrib,
      Finset.sum_Ico_sub (fun i => 1/(2:ℝ)^i) t.d_le]
    linarith [show (0:ℝ) ≤ 1/2^t.M by positivity]
end T

def rad (k : Freq) := k.support.sup fun j => (k j).natAbs

lemma le_rad (k : Freq) (j : ℕ) : (k j).natAbs ≤ rad k := by
  by_cases hj : k j = 0
  · simp [hj]
  · exact Finset.le_sup (f := fun l => (k l).natAbs) (Finsupp.mem_support_iff.mpr hj)

def grow (n : ℕ) (s : Finset Freq) : T :=
  ⟨n,max (n+1) (s.sup rad), by omega⟩

def stage : ℕ → Finset Freq
  | 0 => ∅
  | n+1 => (grow n (stage n)).A

def grove (n : ℕ) := grow n (stage n)

lemma stage_succ (n) : stage (n+1) = (grove n).A := by rw [stage]; rfl

lemma stage_flat {k n} (h : k ∈ stage n) : Flat n k := by
  cases n with
  | zero => simp [stage] at h
  | succ n =>
    rw [stage_succ] at h
    exact ((grove n).mem_A.mp h).1

lemma in_next {n k} (hf : Flat (n+1) k)
    (hr : rad k ≤ max (n+1) ((stage n).sup rad)) : k ∈ stage (n+1) := by
  rw [stage_succ]
  exact (grove n).contains hf (fun j _ => (le_rad k j).trans hr)

lemma grows : StrictMono stage := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hs : stage n ⊆ stage (n+1) := by
    intro k hk
    exact in_next (fun j hj => stage_flat hk _ (by omega))
      ((Finset.le_sup (f := rad) hk).trans (le_max_right _ _))
  apply (Finset.ssubset_iff_of_subset hs).mpr
  refine ⟨Finsupp.single n 1, in_next ?_ ?_, ?_⟩
  · intro j hj
    exact Finsupp.single_eq_of_ne (by omega)
  · simp [rad]
  · intro hk
    simpa using stage_flat hk n le_rfl

lemma exhaust (k : Freq) : ∃ n, k ∈ stage n := by
  let n := max (k.support.sup id) (rad k)
  refine ⟨n+1,in_next ?_ (by unfold n; omega)⟩
  intro j hj
  by_contra h
  have hh : j ≤ k.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
  unfold n at hj
  omega

def first (k : Freq) := Nat.find (exhaust k)

lemma stage_iff {k n} : k ∈ stage n ↔ first k ≤ n :=
  ⟨Nat.find_min' (exhaust k), fun h => grows.monotone h (Nat.find_spec (exhaust k))⟩

lemma first_pos (k : Freq) : 0 < first k := by
  by_contra! h
  have := stage_iff.mpr h
  simp [stage] at this

def key (k : Freq) : ℕ ×ₗ Lex Freq := toLex (first k,toLex k)

lemma key_inj : Function.Injective key := by
  intro k l h
  exact congrArg (fun a : ℕ ×ₗ Lex Freq => ofLex (ofLex a).2) h

lemma key_le {k l} : key k ≤ key l ↔
    first k < first l ∨ first k = first l ∧ toLex k ≤ toLex l :=
  Prod.Lex.le_iff

lemma first_mono {k l} (h : key k ≤ key l) : first k ≤ first l := by
  rcases key_le.mp h with ha | ⟨ha,_⟩ <;> omega

def before (k : Freq) := (stage (first k)).filter fun l => key l < key k

lemma mem_before {k l} : k ∈ before l ↔ key k < key l := by
  rw [before,Finset.mem_filter,stage_iff]
  exact ⟨And.right,fun h => ⟨first_mono h.le,h⟩⟩

def rank (k : Freq) := (before k).card

lemma rank_lt {k l} (h : key k < key l) : rank k < rank l := by
  apply Finset.card_lt_card
  exact ⟨fun _ ha => mem_before.mpr ((mem_before.mp ha).trans h),
    fun he => lt_irrefl _ (mem_before.mp (he (mem_before.mpr h)))⟩

lemma rank_le {k l} : rank k ≤ rank l ↔ key k ≤ key l := by
  refine ⟨fun h => le_of_not_gt fun he => h.not_gt (rank_lt he), fun h => ?_⟩
  rcases h.eq_or_lt with he | he
  · rw [key_inj he]
  · exact (rank_lt he).le

lemma rank_inj : Function.Injective rank := by
  intro k l h
  exact key_inj (le_antisymm (rank_le.mp h.le) (rank_le.mp h.ge))

lemma rank_image (n) : (stage n).image rank = Finset.range (stage n).card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_range.mpr
    apply Finset.card_lt_card
    exact ⟨fun l hl => stage_iff.mpr ((first_mono (mem_before.mp hl).le).trans
        (stage_iff.mp hk)),fun he => lt_irrefl _ (mem_before.mp (he hk))⟩
  · rw [Finset.card_range,Finset.card_image_of_injective _ rank_inj]

lemma rank_surj : Function.Surjective rank := by
  intro n
  have h : StrictMono fun m => (stage m).card := fun _ _ h => Finset.card_lt_card (grows h)
  have hn : n ∈ Finset.range (stage (n+1)).card := Finset.mem_range.mpr (h.id_le (n+1))
  rw [← rank_image] at hn
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hn
  exact ⟨k,hk⟩

/-- Sort by first eligible dimension, then by increasing lexicographic order. -/
def order : ℕ ≃ Freq := (Equiv.ofBijective rank ⟨rank_inj,rank_surj⟩).symm

def initial (n : ℕ) := (Finset.range n).image order

lemma mem_initial {k n} : k ∈ initial n ↔ rank k < n := by
  rw [initial,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [show rank (order i) = i from order.symm_apply_apply i]
    exact Finset.mem_range.mp hi
  · exact fun h => ⟨rank k, Finset.mem_range.mpr h, order.apply_symm_apply k⟩

lemma boundary (n : ℕ) : initial (stage n).card = stage n := by
  ext k
  rw [mem_initial, ← Finset.mem_range, ← rank_image,Finset.mem_image]
  exact ⟨fun ⟨l,hl,he⟩ => rank_inj he ▸ hl, fun h => ⟨k,h,rfl⟩⟩

theorem cut {n d : ℕ} (hd : first (order n) = d+1) (k : Freq) :
    k ∈ initial (n+1) ↔
      if toLex k ≤ toLex (order n) then k ∈ stage (d+1) else k ∈ stage d := by
  have he : rank (order n) = n := order.symm_apply_apply n
  conv_lhs => rw [mem_initial,Nat.lt_succ_iff,← he,rank_le,key_le,hd]
  split <;> simp [*,stage_iff]
  omega

def mask (s : Finset Freq) (k : Freq) : ℝ := if k ∈ s then 1 else 0

def approxStage : ℕ → Freq → ℝ
  | 0 => fun _ => 0
  | n+1 => (grove n).blend

lemma stage_loss (d : ℕ) (s : Finset Freq) :
    ∑ k ∈ s, |mask (stage d) k - approxStage d k| ≤ T.limit d := by
  cases d with
  | zero => simp [stage,mask,approxStage,T.limit]
  | succ d =>
    rw [stage_succ]
    exact (grove d).error s

lemma budget_pair (d : ℕ) : T.limit (d+1) + T.limit d ≤ 3/8 := by
  unfold T.limit
  by_cases h : d ≤ 1
  · interval_cases d <;> norm_num
  rw [if_neg (by omega),if_neg h]
  have a : (2:ℝ)^2 ≤ 2^d := pow_le_pow_right₀ (by norm_num) (by omega)
  have b : (2:ℝ)^3 ≤ 2^(d+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_trans (add_le_add (one_div_le_one_div_of_le (by norm_num) b)
    (one_div_le_one_div_of_le (by norm_num) a)) (by norm_num)

def approxPrefix : ℕ → Freq → ℝ
  | 0 => fun _ => 0
  | n+1 => fun k =>
      let d := first (order n)
      if toLex k ≤ toLex (order n) then approxStage d k else approxStage (d-1) k

theorem prefix_loss (n : ℕ) (s : Finset Freq) :
    ∑ k ∈ s, |mask (initial n) k - approxPrefix n k| ≤ 3/8 := by
  cases n with
  | zero => norm_num [initial,mask,approxPrefix]
  | succ n =>
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (first_pos (order n)).ne'
    refine le_trans ?_ ((add_le_add (stage_loss (d+1) s) (stage_loss d s)).trans (budget_pair d))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : toLex k ≤ toLex (order n)
    · simp only [mask,cut hd,approxPrefix,hd,h,if_true]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · simp only [mask,cut hd,approxPrefix,hd,h,if_false]
      exact le_add_of_nonneg_left (abs_nonneg _)

theorem absolute {f : Freq → ℝ} {C : ℝ}
    (h : ∀ s : Finset Freq, ∑ k ∈ s, |f k| ≤ C) :
    Summable (fun k => |f k|) ∧ ∑' k, |f k| ≤ C := by
  have hs := summable_of_sum_le (f := fun k => |f k|) (fun _ => abs_nonneg _) h
  exact ⟨hs,hs.tsum_le_of_sum_le h⟩

theorem tree_error (t : T) :
    Summable (fun k => |mask t.A k - t.blend k|) ∧
    ∑' k, |mask t.A k - t.blend k| ≤ 1 / 2^t.d := by
  apply absolute
  intro s
  refine (t.error s).trans ?_
  unfold T.limit
  split <;> first | positivity | exact le_rfl

theorem prefix_error (n : ℕ) :
    Summable (fun k => |mask (initial n) k - approxPrefix n k|) ∧
    ∑' k, |mask (initial n) k - approxPrefix n k| ≤ 3/8 :=
  absolute (prefix_loss n)

section Analysis
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [μ.IsHaarMeasure] in
lemma wave_norm (k : Freq) : ‖wave μ p k‖ = 1 := by
  have h : ∀ᵐ x ∂μ, ‖wave μ p k x‖ = ‖(1:ℂ)‖ := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ (X k)] with x hx
    exact (congrArg norm hx).trans ((Circle.norm_coe _).trans (norm_one.symm))
  have hp := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.norm_def,eLpNorm_congr_norm_ae (g := fun _ => (1:ℂ)) h,
    eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero μ)]
  simp

omit [μ.IsHaarMeasure] in
lemma coeff_integral (k : Freq) (f : Lp ℂ p μ) :
    coeff μ p k f = ∫ x, X (-k) x * f x ∂μ := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  rw [coeff,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := p.conjExponent) (𝕜 := ℂ) μ (X (-k))] with x hx
  exact congrArg (· * f x) hx

omit [μ.IsHaarMeasure] in
lemma coeff_le (k : Freq) (f : Lp ℂ p μ) : ‖coeff μ p k f‖ ≤ ‖f‖ := by
  rw [coeff_integral,← enorm_le_iff_norm_le,Lp.enorm_def]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p)
    (Lp.aestronglyMeasurable f))
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_mono fun x => enorm_le_iff_norm_le.mpr
    (by rw [norm_mul,show ‖X (-k) x‖ = 1 from Circle.norm_coe _,one_mul])

def poly (s : Finset Freq) (a : Freq → ℂ) := ∑ k ∈ s, a k • wave μ p k

def mult (s : Finset Freq) (a : Freq → ℂ) (m : Freq → ℝ) :=
  poly μ p s (fun k => (m k : ℂ) * a k)

lemma coeff_poly (s : Finset Freq) (a : Freq → ℂ) (k : Freq) :
    coeff μ p k (poly μ p s a) = if k ∈ s then a k else 0 := by
  simp [poly,map_sum,coeff_wave]

lemma repair (s : Finset Freq) (a : Freq → ℂ) (m m' : Freq → ℝ) :
    ‖mult μ p s a m - mult μ p s a m'‖ ≤
      (∑ k ∈ s, |m k - m' k|) * ‖poly μ p s a‖ := by
  unfold mult
  unfold poly
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hc := coeff_le μ p k (poly μ p s a)
  rw [coeff_poly,if_pos hk] at hc
  rw [← sub_smul, ← sub_mul,← Complex.ofReal_sub,norm_smul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,wave_norm,mul_one]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

def proj (s : Finset Freq) (f : Lp ℂ p μ) := poly μ p s fun k => coeff μ p k f

lemma proj_poly (s u : Finset Freq) (a : Freq → ℂ) :
    proj μ p u (poly μ p s a) = mult μ p s a (mask u) := by
  simp only [proj, coeff_poly]
  simp only [mult, poly, mask, ite_smul, zero_smul, apply_ite
    (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext k
  simp [and_comm]

omit [μ.IsHaarMeasure] in
lemma partial_eq (n : ℕ) (f : Lp ℂ p μ) :
    partialSum (wave μ p ∘ order) (coeff μ p ∘ order) n f = proj μ p (initial n) f := by
  rw [partialSum_apply,proj,poly,initial,Finset.sum_image order.injective.injOn]
  rfl

omit [μ.IsHaarMeasure] in
theorem proj_cut {n d : ℕ} (hd : first (order n) = d+1) (f : Lp ℂ p μ) :
    proj μ p (initial (n+1)) f =
      proj μ p ((stage (d+1)).filter fun k => toLex k ≤ toLex (order n)) f +
      proj μ p ((stage d).filter fun k => ¬ toLex k ≤ toLex (order n)) f := by
  let L := fun k : Freq => toLex k ≤ toLex (order n)
  have he : initial (n+1) = ((stage (d+1)).filter L) ∪ ((stage d).filter fun k => ¬ L k) := by
    ext k
    by_cases h : toLex k ≤ toLex (order n) <;> simp [L,cut hd,h]
    exact fun _ => lt_of_not_ge h
  have hd' : Disjoint ((stage (d+1)).filter L) ((stage d).filter fun k => ¬ L k) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  unfold proj poly
  rw [he, Finset.sum_union hd']

def e (n : ℕ) := ch (order n)

include μ in
lemma e_injective : Function.Injective e := by
  intro i j hij
  have hx : X (order i) = X (order j) := by
    ext1 x
    exact congrArg (fun u : TorusOmega →* Circle => (u x : ℂ)) hij
  have hw : wave μ 2 (order i) = wave μ 2 (order j) :=
    congrArg (ContinuousMap.toLp 2 μ ℂ) hx
  have hh := congrArg (coeff μ 2 (order i)) hw
  by_contra hn
  simp [coeff_wave,hn] at hh

open scoped InnerProductSpace in
include μ in
theorem all_chars (χ : TorusOmega →* Circle) (hc : Continuous χ) :
    ∃! n, e n = χ := by
  suffices ∃ n, e n = χ by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,hn,fun m hm => e_injective μ (hm.trans hn.symm)⟩
  by_contra! hn
  let g : C(TorusOmega,ℂ) := ⟨fun x => χ x,continuous_subtype_val.comp hc⟩
  let f := ContinuousMap.toLp 2 μ ℂ g
  have hzero : f = 0 := by
    refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (wave_dense μ 2 (by simp))).eq_zero_of_inner_left ℂ ?_
    intro v hv
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul _ _ _ ha => rw [inner_smul_right,ha,mul_zero]
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      have hne : ch k ≠ χ := by simpa [e] using hn (order.symm k)
      obtain ⟨x,hx⟩ : ∃ x, ch k x ≠ χ x := by
        by_contra! h; exact hne (MonoidHom.ext h)
      let u := ch k / χ
      have hu : (u x : ℂ) ≠ 1 := fun h => hx
        (div_eq_one.mp (show ch k x / χ x = 1 from Circle.coe_injective h))
      have h : (u x : ℂ) * (∫ y, (u y : ℂ) ∂μ) = 1 * (∫ y, (u y : ℂ) ∂μ) := by
        rw [← integral_const_mul,one_mul,
          ← integral_mul_left_eq_self (μ := μ) (fun y => (u y : ℂ)) x]
        simp [map_mul]
      change ⟪ContinuousMap.toLp 2 μ ℂ g, ContinuousMap.toLp 2 μ ℂ (X k)⟫_ℂ = 0
      rw [ContinuousMap.inner_toLp]
      refine Eq.trans (integral_congr_ae ?_) ((mul_eq_mul_right_iff.mp h).resolve_left hu)
      filter_upwards with y
      change (ch k y : ℂ) * conj (χ y : ℂ) = (↑(ch k y / χ y) : ℂ)
      rw [div_eq_mul_inv, Circle.coe_mul,Circle.coe_inv_eq_conj]
  have h : ⟪f,f⟫_ℂ = 1 := by
    unfold f
    rw [ContinuousMap.inner_toLp]
    have he (x) : g x * conj (g x) = 1 := by
      change (χ x : ℂ) * conj (χ x : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel]
      rfl
    simp [he]
  simp [hzero] at h

def Bounded (m : ℕ → Freq → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : Finset Freq) (a : Freq → ℂ),
    ‖mult μ p s a (m n)‖ ≤ C * ‖poly μ p s a‖

theorem exact_of_approx (ha : Bounded μ p approxPrefix) : Bounded μ p (mask ∘ initial) := by
  obtain ⟨C,hc,h⟩ := ha
  refine ⟨3/8+C,by positivity,fun n s a => ?_⟩
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (mult μ p s a (approxPrefix n))).trans
    (add_le_add ((repair μ p s a _ _).trans
      (mul_le_mul_of_nonneg_right (prefix_loss n s) (norm_nonneg _))) (h n s a))

theorem basis_of_bound (hp : p ≠ ∞) (hu : Bounded μ p (mask ∘ initial)) :
    IsSchauderBasis (wave μ p ∘ order) ∧ ∀ n, IsCharacterElem ((wave μ p ∘ order) n) := by
  obtain ⟨C,hc,h⟩ := hu
  have hd := wave_dense μ p hp
  refine ⟨basisCriterion _ (coeff μ p ∘ order) ?_ ?_ hc ?_, fun n => wave_char μ p _⟩
  · intro i j
    simp [coeff_wave]
  · rw [range_comp,order.surjective.range_eq,image_univ]
    exact hd
  · intro n x
    have hx := Submodule.dense_iff_topologicalClosure_eq_top.mpr hd x
    refine le_on_closure (f := fun y => ‖partialSum (wave μ p ∘ order) (coeff μ p ∘ order) n y‖)
      (g := fun y => C * ‖y‖) ?_ (by fun_prop) (by fun_prop) hx
    intro y hy
    obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    change ‖partialSum (wave μ p ∘ order) (coeff μ p ∘ order) n (poly μ p a.support a)‖ ≤ C * ‖poly μ p a.support a‖
    rw [partial_eq,proj_poly]
    exact h n a.support a

lemma orthonormal : Orthonormal ℂ (wave μ 2) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [← coeff_wave μ 2,coeff_integral]
  unfold wave
  rw [ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (X l)] with x hx
  rw [hx,X_neg,mul_comm]
  rfl

lemma parseval (s : Finset Freq) (a : Freq → ℂ) :
    ‖poly μ 2 s a‖ ^ 2 = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have h := (orthonormal μ).inner_sum a a s
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  unfold poly
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  change conj (a k) * a k = _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem endpoint_two : Bounded μ 2 (mask ∘ initial) := by
  refine ⟨1,zero_le_one,fun n s a => ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mult,parseval,parseval]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k ∈ initial n <;> simp [mask,hk]

/-- The two analytic estimates needed at each dyadic exponent. -/
def TreeBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T) s a,
    ‖mult μ p s a t.blend‖ ≤ C * ‖poly μ p s a‖

def lower (b k : Freq) : ℝ := if toLex k ≤ toLex b then 1 else 0

def LexBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b s a,
    ‖mult μ p s a (lower b)‖ ≤ C * ‖poly μ p s a‖

omit [μ.IsHaarMeasure] in
lemma mult_sum (s : Finset Freq) (a : Freq → ℂ) (m m' : Freq → ℝ) :
    mult μ p s a (m+m') = mult μ p s a m + mult μ p s a m' := by
  simp [mult,poly,add_mul,add_smul,Finset.sum_add_distrib]

omit [μ.IsHaarMeasure] in
lemma mult_sub (s : Finset Freq) (a : Freq → ℂ) (m m' : Freq → ℝ) :
    mult μ p s a (m-m') = mult μ p s a m - mult μ p s a m' := by
  simp [mult,poly,sub_mul,sub_smul,Finset.sum_sub_distrib]

omit [μ.IsHaarMeasure] in
theorem blend_estimate (ht : TreeBound μ p) (hl : LexBound μ p) :
    Bounded μ p approxPrefix := by
  obtain ⟨C,hc,hC⟩ := ht
  obtain ⟨L,hl,hL⟩ := hl
  have stage_le (d : ℕ) (s : Finset Freq) (a : Freq → ℂ) :
      ‖mult μ p s a (approxStage d)‖ ≤ C * ‖poly μ p s a‖ := by
    cases d with
    | zero =>
      simp [mult,poly,approxStage]
      positivity
    | succ d => exact hC (grove d) s a
  refine ⟨C + L * (C+C),by positivity,fun n s a => ?_⟩
  cases n with
  | zero =>
    simp [approxPrefix,mult,poly]
    positivity
  | succ n =>
    let d := first (order n)
    let u := approxStage (d-1)
    let v := approxStage d
    let b := order n
    have he : approxPrefix (n+1) = u + lower b * (v-u) := by
      funext k
      by_cases hk : toLex k ≤ toLex (order n) <;> simp [approxPrefix,lower,b,u,v,d,hk]
    have hcomp : mult μ p s a (lower b * (v-u)) =
        mult μ p s (fun k => (((v-u) k : ℝ) : ℂ) * a k) (lower b) := by
      simp [mult, mul_assoc]
    rw [he, mult_sum,hcomp, add_mul, mul_assoc,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (stage_le _ _ _) ((hL b s _).trans
      (mul_le_mul_of_nonneg_left ?_ hl)))
    change ‖mult μ p s a (v-u)‖ ≤ _
    rw [mult_sub]
    exact (norm_sub_le _ _).trans (add_le_add (stage_le _ _ _) (stage_le _ _ _))

theorem endpoint (ht : TreeBound μ p) (hl : LexBound μ p) : Bounded μ p (mask ∘ initial) :=
  exact_of_approx μ p (blend_estimate μ p ht hl)

end Analysis
end Pel
end

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_313323
open scoped ENNReal ComplexConjugate Classical
namespace Pel

/- Dimension-free moment estimates. x and y are consecutive squared lengths, a the
squared length of the increment. The linear term has conditional mean zero. -/
namespace Mom
variable {x y a : ℝ}

def slope (r : ℕ) (x : ℝ) := (r:ℝ)*x^(r-1)
def D (r : ℕ) (x y a : ℝ) := y^r-x^r-slope r x * (y-x-a)

lemma tangent (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℕ) :
    x^r + slope r x * (y-x) ≤ y^r := by
  induction r with
  | zero => simp [slope]
  | succ r ih =>
    have h : 0 ≤ (y-x) * (y^r-x^r) := by
      rcases le_total x y with e|e
      · exact mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (pow_le_pow_left₀ hx e _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e)
          (sub_nonpos.mpr (pow_le_pow_left₀ hy e _))
    have he : slope (r+1) x = x^r + x * slope r x := by
      cases r with
      | zero => simp [slope]
      | succ n => simp only [slope,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]; ring
    rw [he,pow_succ,pow_succ]
    linarith only [h, mul_le_mul_of_nonneg_left ih hx]

lemma drift_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (r : ℕ) : 0 ≤ D r x y a := by
  have h : 0 ≤ slope r x := by unfold slope; positivity
  unfold D
  linarith only [tangent hx hy r,mul_nonneg h ha]

lemma lower (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (h : a ≤ 2*(x+y)) (r : ℕ) :
    a^(r+1) ≤ 4^(r+1) * D (r+1) x y a := by
  let b := (x+y)/2-a/4
  have hb : 0 ≤ b := by unfold b; linarith
  have hh : 2*((x+y)/2)^(r+1) ≤ x^(r+1)+y^(r+1) := by
    rw [div_pow,pow_succ (2:ℝ) r]
    field_simp
    simpa using add_pow_le hx hy (r+1)
  have hp := pow_add_pow_le hb (show 0 ≤ a/4 by positivity) (Nat.succ_ne_zero r)
  rw [show b+a/4 = (x+y)/2 by unfold b; ring] at hp
  have ht := tangent hx hb (r+1)
  unfold b at ht hp
  simp only [Nat.succ_eq_add_one] at hp
  have hc : (a/4)^(r+1) ≤ D (r+1) x y a := by
    unfold D
    linarith only [hh,hp,ht,mul_nonneg (show 0 ≤ slope (r+1) x by unfold slope; positivity) ha,show 0 ≤ (a/4)^(r+1) by positivity]
  rw [div_pow,div_le_iff₀ (by positivity)] at hc
  rwa [mul_comm]

lemma diffpow (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℕ) :
    (y-x)*(y^(r+1)-x^(r+1)) ≤ (r+1:ℝ)*(y+x)^r*(y-x)^2 := by
  induction r with
  | zero => simp; nlinarith
  | succ r ih =>
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hy (le_add_of_nonneg_right hx) (r+1)) (sq_nonneg (y-x))
    have hq := mul_le_mul_of_nonneg_right (show x ≤ y+x by linarith)
      (show 0 ≤ (r+1:ℝ)*(y+x)^r*(y-x)^2 by positivity)
    rw [pow_succ y (r+1),pow_succ x (r+1),Nat.cast_succ]
    rw [pow_succ (y+x) r] at hp ⊢
    linarith only [hp,hq,mul_le_mul_of_nonneg_left ih hx]

def K (r : ℕ) : ℝ := ((r:ℝ)+1) * (2*r+1) * 3^r * 2^(r-1)
lemma Kpos (r : ℕ) : 0 < K r := by unfold K; positivity

lemma upper (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : (y-x)^2 ≤ 2*a*(y+x)) (r : ℕ) :
    D (r+1) x y a ≤ K r * (y^r*a + a^(r+1)) := by
  have hb : y+x ≤ 3*(y+a) := by
    by_contra! he
    have he' : y+2*a < x-y-a := by linarith
    nlinarith [pow_lt_pow_left₀ he' (by positivity) (by decide : 2 ≠ 0)]
  have hp : (y+x)^r ≤ (3:ℝ)^r * (2^(r-1)*(y^r + a^r)) := by
    refine (pow_le_pow_left₀ (by positivity) hb r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (add_pow_le hy ha r) (by positivity)
  have hd : (y-x)*(y^r-x^r) ≤ 2*r*(y+x)^r*a := by
    cases r with
    | zero => simp
    | succ r =>
      refine (diffpow hx hy r).trans ?_
      rw [Nat.cast_succ,pow_succ (y+x) r]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (r+1:ℝ)*(y+x)^r by positivity)]
  have ht := tangent hy hx (r+1)
  simp only [slope,Nat.add_sub_cancel,Nat.cast_succ] at ht
  calc
    D (r+1) x y a ≤ ((r:ℝ)+1) * (2*r+1) * (y+x)^r * a := by
      simp only [D,slope,Nat.add_sub_cancel,Nat.cast_succ]
      have hu := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx (le_add_of_nonneg_left hy) r) ha
      linarith only [ht, mul_le_mul_of_nonneg_left hd (show 0 ≤ (r:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_left hu (show 0 ≤ (r:ℝ)+1 by positivity)]
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
        (show 0 ≤ ((r:ℝ)+1)*(2*r+1) by positivity)) ha) ?_
      unfold K
      rw [pow_succ a r]
      exact le_of_eq (by ring)

def L (r : ℕ) := ((r:ℝ)+1) * 2^(r-1)
lemma Lpos (r : ℕ) : 0 < L r := by unfold L; positivity

lemma inc (hx : 0 ≤ x) (ha : 0 ≤ a) (r : ℕ) :
    (x+a)^(r+1)-x^(r+1) ≤ L r * (x^r*a + a^(r+1)) := by
  have ht := tangent (add_nonneg hx ha) hx (r+1)
  simp only [slope,Nat.add_sub_cancel,Nat.cast_succ] at ht
  have hu := mul_le_mul_of_nonneg_right (add_pow_le hx ha r)
    (show 0 ≤ ((r:ℝ)+1)*a by positivity)
  unfold L
  rw [pow_succ a r]
  linarith only [ht,hu]

lemma absorb {c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℕ) :
    c * (x^r * y) ≤ x^(r+1)/2 + (2*c)^(r+1) * y^(r+1) := by
  rcases le_total (2*c*y) x with h|h
  · rw [pow_succ x r]
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx r),
      show 0 ≤ (2*c)^(r+1)*y^(r+1) by positivity]
  · rw [← mul_pow,pow_succ (2*c*y) r]
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h r) (show 0 ≤ c*y by positivity)
    linarith only [hp,show 0 ≤ (2*c*y)^r * (c*y) by positivity,pow_nonneg hx (r+1)]
end Mom

section Expect
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def av : C(Ω,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  map_smul' _ _ := integral_const_mul _ _

lemma av_eq (f : C(Ω,ℝ)) : av μ f = ∫ x, f x ∂μ := rfl

lemma av_le {f g : C(Ω,ℝ)} (h : ∀ x, f x ≤ g x) : av μ f ≤ av μ g :=
  integral_mono (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h

lemma av_nn {f : C(Ω,ℝ)} (h : 0 ≤ f) : 0 ≤ av μ f := integral_nonneg (fun x => h x)

namespace Mom
variable {μ} {x y a v : C(Ω,ℝ)} {r : ℕ}

def sl (r : ℕ) (x : C(Ω,ℝ)) := (r:ℝ) • x^(r-1)

def dr (r : ℕ) (x y a : C(Ω,ℝ)) := y^r-x^r-sl r x*(y-x-a)

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma dr_apply (r : ℕ) (x y a : C(Ω,ℝ)) (z : Ω) :
    dr r x y a z = D r (x z) (y z) (a z) := by simp [dr,sl,D,slope,smul_eq_mul,mul_assoc]

structure Step (μ : Measure Ω) [IsFiniteMeasure μ] (x y a v : C(Ω,ℝ)) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  ha : 0 ≤ a
  hv : 0 ≤ v
  h₁ : ∀ z, a z ≤ 2*(x z + y z)
  h₂ : ∀ z, (y z - x z)^2 ≤ 2*a z*(y z+x z)
  h₃ : ∀ r, av μ (sl r x * (y-x-a)) = 0
  h₄ : ∀ r, av μ (v * sl r x * (y-x-a)) = 0
  h₅ : ∀ r, av μ (v^r * (y-x-a)) = 0

lemma Step.drift (h : Step μ x y a v) (k) :
    av μ (dr k x y a) = av μ (y^k) - av μ (x^k) := by
  rw [dr,map_sub,h.h₃,sub_zero,map_sub]

lemma Step.fwd (h : Step μ x y a v) (r : ℕ) :
    av μ (y^(r+1)) - av μ (x^(r+1)) ≤ K r *
      (av μ (y^r * (v+a)) - av μ (x^r * v) + (av μ ((v+a)^(r+1))-av μ (v^(r+1)))) := by
  have hu : av μ (dr (r+1) x y a) ≤ av μ (K r • (y^r*a + a^(r+1))) := by
    refine av_le μ fun z => ?_
    simpa only [dr_apply, ContinuousMap.smul_apply, smul_eq_mul,ContinuousMap.add_apply,
      ContinuousMap.pow_apply,ContinuousMap.mul_apply] using
      upper (show 0 ≤ x z from h.hx z) (show 0 ≤ y z from h.hy z) (show 0 ≤ a z from h.ha z) (h.h₂ z) r
  rw [h.drift,map_smul,smul_eq_mul,map_add] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Kpos r).le)
  · have hm : av μ (v * sl r x * (y-x-a)) ≤ av μ (y^r*v-x^r*v) := by
      apply av_le
      intro z
      have hp := mul_nonneg (show 0 ≤ v z from h.hv z)
        (drift_nonneg (show 0 ≤ x z from h.hx z) (show 0 ≤ y z from h.hy z) (show 0 ≤ a z from h.ha z) r)
      simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply,
        sl,ContinuousMap.smul_apply,smul_eq_mul]
      unfold D slope at hp
      linarith only [hp]
    rw [h.h₄,map_sub] at hm
    rw [mul_add,map_add]
    linarith
  · rw [← map_sub]
    refine av_le μ fun z => ?_
    simp only [ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply]
    exact le_sub_iff_add_le'.mpr (pow_add_pow_le (h.hv z) (h.ha z) (Nat.succ_ne_zero r))

lemma Step.rev (h : Step μ x y a v) (r : ℕ) :
    av μ ((v+a)^(r+1))-av μ (v^(r+1)) ≤ L r *
      (av μ ((v+a)^r*y) - av μ (v^r*x) + 4^(r+1) * (av μ (y^(r+1))-av μ (x^(r+1)))) := by
  have hu : av μ ((v+a)^(r+1)-v^(r+1)) ≤ av μ (L r • (v^r*a+a^(r+1))) := by
    apply av_le
    intro z
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    exact inc (h.hv z) (h.ha z) r
  rw [map_sub,map_smul,smul_eq_mul,map_add] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Lpos r).le)
  · have hm : av μ (v^r*y) ≤ av μ ((v+a)^r*y) := by
      apply av_le
      intro z
      simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.add_apply]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h.hv z) (le_add_of_nonneg_right (h.ha z)) r) (h.hy z)
    have he := h.h₅ r
    simp only [mul_sub,map_sub] at he
    linarith
  · rw [← h.drift,← smul_eq_mul,← map_smul]
    apply av_le
    intro z
    rw [ContinuousMap.smul_apply,smul_eq_mul,dr_apply,ContinuousMap.pow_apply]
    exact lower (h.hx z) (show 0 ≤ y z from h.hy z) (show 0 ≤ a z from h.ha z) (h.h₁ z) r

def out (c b : ℝ) (r : ℕ) : ℝ := 2 * ((2*c)^(r+1) + c*b)

lemma out_pos {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (r : ℕ) : 0 ≤ out c b r := by
  unfold out; positivity

lemma close {c b : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : av μ (x^(r+1)) ≤ c*(av μ (x^r*y) + b*av μ (y^(r+1)))) :
    av μ (x^(r+1)) ≤ out c b r * av μ (y^(r+1)) := by
  have hu : av μ (c • (x^r*y)) ≤ av μ (((1/2:ℝ) • (x^(r+1))) +
      ((2*c)^(r+1) • (y^(r+1)))) := by
    apply av_le
    intro z
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      ContinuousMap.smul_apply,smul_eq_mul]
    linarith only [absorb hc (show 0 ≤ x z from hx z) (show 0 ≤ y z from hy z) r]
  simp only [map_add,map_smul,smul_eq_mul] at hu
  unfold out
  linarith only [h,hu]

def cost (r : ℕ) := out (K r) 1 r
def revCost (r : ℕ) := out (L r) (4^(r+1)) r

lemma cost_pos (r : ℕ) : 0 ≤ cost r := out_pos (Kpos r).le zero_le_one r
lemma revCost_pos (r : ℕ) : 0 ≤ revCost r := out_pos (Lpos r).le (by positivity) r

lemma telescope {n : ℕ} {c b : ℝ} {u v : ℕ → C(Ω,ℝ)}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hz : u n = 0)
    (h : ∀ i < n, av μ (u i^(r+1)) - av μ (u (i+1)^(r+1)) ≤ c *
      (av μ (u i^r*v i) - av μ (u (i+1)^r*v (i+1)) +
        b*(av μ (v i^(r+1)) - av μ (v (i+1)^(r+1))))) :
    av μ (u 0^(r+1)) ≤ out c b r * av μ (v 0^(r+1)) := by
  let f (i : ℕ) := av μ (u i^(r+1)) - c*(av μ (u i^r*v i)+b*av μ (v i^(r+1)))
  have hle : ∀ i ≤ n, f 0 ≤ f i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine (ih (by omega)).trans ?_
      unfold f
      linarith only [h i hi]
  have ht : f n ≤ 0 := by
    have ht₁ := av_nn μ (mul_nonneg (pow_nonneg (hu n) r) (hv n))
    have ht₂ := av_nn μ (pow_nonneg (hv n) (r+1))
    unfold f
    rw [hz,zero_pow (by omega : r+1 ≠ 0),map_zero]
    rw [hz] at ht₁
    exact sub_nonpos.mpr (mul_nonneg hc (add_nonneg ht₁ (mul_nonneg hb ht₂)))
  exact close hc (hu _) (hv _) (sub_nonpos.mp ((hle n le_rfl).trans ht))

variable {n : ℕ} {u v a b : ℕ → C(Ω,ℝ)}

def tailSq (n : ℕ) (a : ℕ → C(Ω,ℝ)) (i : ℕ) := ∑ j ∈ Finset.Ico i n, a j

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma tail_nonneg (ha : ∀ i, 0 ≤ a i) (i) : 0 ≤ tailSq n a i :=
  Finset.sum_nonneg fun j _ => ha j

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
lemma tail_step {i : ℕ} (hi : i < n) (a : ℕ → C(Ω,ℝ)) :
    tailSq n a i = tailSq n a (i+1) + a i := by
  rw [tailSq,Finset.sum_eq_sum_Ico_succ_bot hi,add_comm]
  rfl

lemma forward (r : ℕ) (hu : ∀ i, 0 ≤ u i) (ha : ∀ i, 0 ≤ a i) (hz : u n = 0)
    (h : ∀ i < n, Step μ (u (i+1)) (u i) (a i) (tailSq n a (i+1))) :
    av μ (u 0^(r+1)) ≤ cost r * av μ (tailSq n a 0^(r+1)) := by
  refine telescope (Kpos r).le zero_le_one hu (tail_nonneg ha) hz ?_
  intro i hi
  rw [tail_step hi,one_mul]
  exact (h i hi).fwd r

lemma reverse (r : ℕ) (hu : ∀ i, 0 ≤ u i) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i < n, Step μ (u (i+1)) (u i) (a i) (tailSq n a (i+1))) :
    av μ (tailSq n a 0^(r+1)) ≤ revCost r * av μ (u 0^(r+1)) := by
  refine telescope (n := n) (Lpos r).le (by positivity) (tail_nonneg ha) hu
    (by simp [tailSq]) ?_
  intro i hi
  rw [tail_step hi]
  exact (h i hi).rev r

/-- Compare two square functions using only a predictable second moment
    comparison and a global estimate on each difference. -/
lemma compareSq {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i < n, av μ (tailSq n a (i+1)^r*a i) ≤ av μ (tailSq n a (i+1)^r*b i))
    (ht : ∀ i < n, av μ (a i^(r+1)) ≤ B*av μ (b i^(r+1))) :
    av μ (tailSq n a 0^(r+1)) ≤ out (L r) B r * av μ (tailSq n b 0^(r+1)) := by
  refine telescope (n := n) (Lpos r).le hB (tail_nonneg ha) (tail_nonneg hb)
    (by simp [tailSq]) ?_
  intro i hi
  rw [tail_step hi,tail_step hi]
  let u := tailSq n a (i+1)
  let v := tailSq n b (i+1)
  have hu : 0 ≤ u := tail_nonneg ha _
  have hv : 0 ≤ v := tail_nonneg hb _
  have hx : av μ ((u+a i)^(r+1)-u^(r+1)) ≤ av μ (L r • (u^r*a i + a i^(r+1))) := by
    apply av_le
    intro z
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    exact inc (hu z) (ha i z) r
  rw [map_sub,map_smul,smul_eq_mul,map_add] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((h i hi).trans ?_) ((ht i hi).trans (mul_le_mul_of_nonneg_left ?_ hB))) (Lpos r).le)
  · rw [le_sub_iff_add_le,← map_add,← mul_add,add_comm (b i)]
    apply av_le
    intro z
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu z)
      (le_add_of_nonneg_right (ha i z)) _) (add_nonneg (hv z) (hb i z))
  · rw [← map_sub]
    apply av_le
    intro z
    simp only [ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply]
    exact le_sub_iff_add_le'.mpr (pow_add_pow_le (hv z) (hb i z) (Nat.succ_ne_zero r))

end Mom
end Expect

section Vectors

variable {Ω : Type} [TopologicalSpace Ω] {I : Type} [Fintype I]

def sq (f : C(Ω,ℂ)) : C(Ω,ℝ) := ⟨fun x => ‖f x‖^2, by fun_prop⟩
def energy (u : I → C(Ω,ℂ)) : C(Ω,ℝ) := ∑ i, sq (u i)
def ev (u : I → C(Ω,ℂ)) (z : Ω) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => u i z)

lemma sq_at (f : C(Ω,ℂ)) (z) : sq f z = ‖f z‖^2 := rfl
lemma eng_at (u : I → C(Ω,ℂ)) (z) : energy u z = ∑ i, ‖u i z‖^2 := by
  simp [energy,ContinuousMap.sum_apply,sq_at]
lemma eng_norm (u : I → C(Ω,ℂ)) (z) : energy u z = ‖ev u z‖^2 := by
  rw [eng_at,EuclideanSpace.norm_sq_eq]
  rfl
omit [Fintype I] in
lemma ev_sub (u v : I → C(Ω,ℂ)) (z) : ev (u-v) z = ev u z - ev v z := rfl
lemma eng_nn (u : I → C(Ω,ℂ)) : 0 ≤ energy u := by
  intro z
  change 0 ≤ energy u z
  rw [eng_norm]; positivity
@[simp] lemma eng_zero : energy (0 : I → C(Ω,ℂ)) = 0 := by
  ext z; simp [eng_at]

lemma eng_diff (u v : I → C(Ω,ℂ)) (z) :
    energy (u-v) z ≤ 2*(energy v z + energy u z) := by
  simp only [eng_norm,ev_sub]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ev u z) (ev v z)) 2
  nlinarith [sq_nonneg (‖ev u z‖-‖ev v z‖)]

lemma eng_quad (u v : I → C(Ω,ℂ)) (z) :
    (energy u z - energy v z)^2 ≤ 2 * energy (u-v) z * (energy u z + energy v z) := by
  simp only [eng_norm,ev_sub]
  rw [sq_sub_sq, mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (ev u z) (ev v z)) 2
  rw [sq_abs] at h
  have e : (‖ev u z‖ + ‖ev v z‖)^2 ≤ 2*(‖ev u z‖^2+‖ev v z‖^2) := by
    nlinarith [sq_nonneg (‖ev u z‖-‖ev v z‖)]
  linarith only [mul_le_mul h e (sq_nonneg _) (sq_nonneg _)]

def outer (u v : I → C(Ω,ℂ)) (i : I × I) := u i.1 * v i.2
lemma outer_energy (u v : I → C(Ω,ℂ)) : energy (outer u v) = energy u * energy v := by
  ext z
  simp [eng_at,outer,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,mul_pow]
  exact Finset.sum_comm

lemma outer_bound (u v : I → C(Ω,ℂ)) (z) :
    energy (outer u u-outer v v) z ≤ 6 * (energy u z + energy (u-v) z)*energy (u-v) z := by
  let w := u-v
  have he : outer u u-outer v v = outer u w - outer (-w) v := by
    funext i
    simp only [outer,w,Pi.sub_apply,Pi.neg_apply]
    ring
  have en : energy (-w) = energy w := by ext; simp [eng_at]
  have hv := eng_diff u w z
  rw [show u-w=v by unfold w; abel] at hv
  rw [he]
  refine (eng_diff _ _ _).trans ?_
  rw [outer_energy,outer_energy,en,ContinuousMap.mul_apply,ContinuousMap.mul_apply]
  change 2 * (energy w z * energy v z + energy u z * energy w z) ≤
    6 * (energy u z + energy w z) * energy w z
  have hw : 0 ≤ energy w z := eng_nn w z
  nlinarith [mul_le_mul_of_nonneg_right hv hw]

variable [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω)
  [IsFiniteMeasure μ]

def Riesz (r : ℕ) (c : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (A B : C(Ω,ℂ) → Prop),
    (∀ f g, A f → A g → A (f*g)) → (∀ f g, B f → B g → B (f*g)) →
    (∀ f g, A f → B g → av μ (sq f) ≤ av μ (sq (f-g))) →
    ∀ u v : I → C(Ω,ℂ), (∀ i, A (u i)) → (∀ i, B (v i)) →
      av μ (energy u ^ r) ≤ c * av μ (energy (u-v)^r)

def rcost : ℕ → ℝ
  | 0 => 1
  | n+1 => Mom.out (rcost n * (6^(2^n:ℕ) * 2^((2^n:ℕ)-1))) 1 1

lemma rcost_nn (n) : 0 ≤ rcost n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => rw [rcost]; exact Mom.out_pos (by positivity) zero_le_one _

/-- Doubling the exponent by squaring with a tensor product. Both frequency
cones are closed under addition, so the two tensor squares stay separated. -/
lemma riesz (n : ℕ) : Riesz μ (2^n) (rcost n) := by
  induction n with
  | zero =>
    intro J _ A B _ _ h u v hu hv
    simp only [pow_zero,pow_one,rcost,one_mul,energy,map_sum,Pi.sub_apply]
    exact Finset.sum_le_sum fun i _ => h _ _ (hu i) (hv i)
  | succ n ih =>
    intro J _ A B ha hb h u v hu hv
    have ht := ih (J × J) A B ha hb h (outer u u) (outer v v)
      (fun _ => ha _ _ (hu _) (hu _)) (fun _ => hb _ _ (hv _) (hv _))
    let r := 2^n
    let c := (6:ℝ)^r * 2^(r-1)
    let X := energy u ^ r
    let Y := energy (u-v) ^ r
    have hx : 0 ≤ X := pow_nonneg (eng_nn _) _
    have hy : 0 ≤ Y := pow_nonneg (eng_nn _) _
    have hh : av μ (energy (outer u u - outer v v) ^ r) ≤
        av μ (c • (X*Y + Y^2)) := by
      apply av_le
      intro z
      simp only [X,Y,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply,
        ContinuousMap.add_apply, ContinuousMap.mul_apply]
      refine (pow_le_pow_left₀ (show 0 ≤ energy (outer u u - outer v v) z from eng_nn _ z)
        (outer_bound u v z) r).trans ?_
      rw [mul_pow,mul_pow]
      have hq := add_pow_le (show 0 ≤ energy u z from eng_nn u z)
        (show 0 ≤ energy (u-v) z from eng_nn _ z) r
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq
        (show 0 ≤ (6:ℝ)^r by positivity)) (pow_nonneg (eng_nn (u-v) z) r)) ?_
      unfold c
      exact le_of_eq (by ring)
    rw [map_smul,smul_eq_mul,map_add] at hh
    rw [outer_energy,mul_pow] at ht
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,rcost]
    have hc := mul_nonneg (rcost_nn n) (show 0 ≤ c by unfold c; positivity)
    apply Mom.close (r := 1) hc hx hy
    rw [pow_one,one_mul,pow_two X]
    exact ht.trans ((mul_le_mul_of_nonneg_left hh (rcost_nn n)).trans_eq (mul_assoc _ _ _).symm)

lemma eng_pow_sub (u v : I → C(Ω,ℂ)) (r : ℕ) :
    av μ (energy (u-v)^r) ≤ (2^r*2^(r-1)) * (av μ (energy u^r)+av μ (energy v^r)) := by
  rw [← map_add,← smul_eq_mul,← map_smul]
  apply av_le
  intro z
  simp only [ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine (pow_le_pow_left₀ (eng_nn (u-v) z) (eng_diff u v z) r).trans ?_
  rw [mul_pow,add_comm (energy v z),mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_pow_le (eng_nn u z) (eng_nn v z) r) (by positivity)

end Vectors

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def ac : C(Ω,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  map_smul' _ _ := integral_const_mul _ _

def cw (w : C(Ω,ℝ)) : C(Ω,ℂ) := ⟨fun z => w z, by fun_prop⟩

lemma cross (w : C(Ω,ℝ)) (f g : C(Ω,ℂ))
    (h : ac μ (cw w * star f * g) = 0) :
    av μ (w * (sq (f+g) - sq f - sq g)) = 0 := by
  let F := cw w * star f * g
  have hi := F.continuous.integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hh : ∫ z, (F z).re ∂μ = 0 := by
    exact (integral_re hi).trans (congrArg Complex.re h)
  rw [av_eq,← mul_zero (2:ℝ),← hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change w z * (‖f z+g z‖^2 - ‖f z‖^2 - ‖g z‖^2) =
    2 * ((w z:ℂ) * conj (f z) * g z).re
  rw [@norm_add_sq ℂ, RCLike.inner_apply]
  change w z * (‖f z‖^2 + 2 * (g z * conj (f z)).re + ‖g z‖^2 - ‖f z‖^2 - ‖g z‖^2) = _
  rw [mul_assoc (w z:ℂ),mul_comm (g z),Complex.mul_re (↑(w z)),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

lemma cross_energy {I : Type} [Fintype I] (w : C(Ω,ℝ)) (u v : I → C(Ω,ℂ))
    (h : ∀ i, ac μ (cw w * star (u i) * v i) = 0) :
    av μ (w * (energy (u+v) - energy u - energy v)) = 0 := by
  simp only [energy,Pi.add_apply,← Finset.sum_sub_distrib,Finset.mul_sum,map_sum]
  exact Finset.sum_eq_zero fun i _ => cross μ w _ _ (h i)

lemma make_step {I : Type} [Fintype I] (u v : I → C(Ω,ℂ)) (V : C(Ω,ℝ)) (hV : 0 ≤ V)
    (h : ∀ W : C(Ω,ℝ), (∀ z z', energy u z = energy u z' → V z = V z' → W z = W z') →
      ∀ i, ac μ (cw W * star (u i) * (v i - u i)) = 0) :
    Mom.Step μ (energy u) (energy v) (energy (v-u)) V := by
  have e (W : C(Ω,ℝ)) (hw : ∀ z z', energy u z = energy u z' → V z = V z' → W z = W z') :
      av μ (W * (energy v - energy u - energy (v-u))) = 0 := by
    simpa only [show u+(v-u) = v by abel] using cross_energy μ W u (v-u) (h W hw)
  refine ⟨eng_nn _,eng_nn _,eng_nn _,hV,eng_diff v u,eng_quad v u,?_,?_,?_⟩
  all_goals
    intro r
    apply e
    intro z z' h₁ h₂
    simp [Mom.sl,h₁,h₂]

end Pel
end

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_313323
open scoped ENNReal ComplexConjugate Classical
namespace Pel

section Polynomials
abbrev Ct := C(TorusOmega,ℂ)
abbrev Coeff := Freq → ℂ

def tr (s : Finset Freq) (a : Coeff) : Ct := ∑ k ∈ s, a k • X k
def keep (a : Coeff) (A : Freq → Prop) : Coeff := fun k => if A k then a k else 0

lemma tr_sub (s : Finset Freq) (a b : Coeff) :
    tr s (a-b) = tr s a - tr s b := by simp [tr,sub_smul,Finset.sum_sub_distrib]

def Pack (A : Freq → Prop) (f : Ct) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (k : J → Freq),
    f = ∑ i, a i • X (k i) ∧ ∀ i, a i ≠ 0 → A (k i)

lemma pack_mul {A : Freq → Prop} (ha : ∀ k l, A k → A l → A (k+l)) :
    ∀ f g, Pack A f → Pack A g → Pack A (f*g) := by
  rintro _ _ ⟨I,hI,a,k,rfl,hk⟩ ⟨J,hJ,b,l,rfl,hl⟩
  refine ⟨I × J, inferInstance, fun p => a p.1 * b p.2,fun p => k p.1 + l p.2,?_,?_⟩
  · rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,X_add,mul_comm (b _) (a _)]
  · intro p hp
    exact ha _ _ (hk _ (left_ne_zero_of_mul hp)) (hl _ (right_ne_zero_of_mul hp))

lemma pack_shift (s : Finset Freq) (a : Coeff) (b : Freq) {A : Freq → Prop}
    (h : ∀ k, a k ≠ 0 → A (k-b)) : Pack A (tr s a * X (-b)) := by
  refine ⟨↥s, inferInstance,fun i => a i, fun i => i.val-b,?_,fun i => h _⟩
  rw [tr,Finset.sum_mul]
  simp only [smul_mul_assoc,sub_eq_add_neg,X_add]
  exact (s.sum_coe_sort (fun k => a k • (X k * X (-b)))).symm

section
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [μ.IsHaarMeasure] in
lemma separated {I J : Type} (s : Finset I) (t : Finset J)
    (a : I → ℂ) (b : J → ℂ) (k : I → Freq) (l : J → Freq) (w : C(TorusOmega,ℝ))
    (h : ∀ i j, a i ≠ 0 → b j ≠ 0 → ac μ (cw w * star (X (k i)) * X (l j)) = 0) :
    ac μ (cw w * star (∑ i ∈ s, a i • X (k i)) * (∑ j ∈ t, b j • X (l j))) = 0 := by
  rw [star_sum, Finset.mul_sum s, Finset.sum_mul,map_sum]
  simp only [Finset.mul_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  by_cases hj : b j = 0
  · simp [hj]
  simp only [star_smul,mul_smul_comm,smul_mul_assoc,map_smul,h i j hi hj,smul_zero]

lemma pack_le (A : Freq → Prop) :
    ∀ f g, Pack A f → Pack (fun k => ¬ A k) g → av μ (sq f) ≤ av μ (sq (f-g)) := by
  intro f g hf hg
  have hz : ac μ (cw 1 * star f * g) = 0 := by
    obtain ⟨I,hI,a,k,rfl,hk⟩ := hf
    obtain ⟨J,hJ,b,l,rfl,hl⟩ := hg
    apply separated μ Finset.univ Finset.univ a b k l 1
    intro i j hi hj
    have hn : -k i + l j ≠ 0 := fun h => hl j hj ((neg_add_eq_zero.mp h) ▸ hk i hi)
    rw [show cw 1 = 1 by ext; simp [cw],one_mul,← X_neg,← X_add]
    exact (orth μ _).trans (if_neg hn)
  have hh := cross μ 1 f (-g) (by rw [mul_neg,map_neg,hz,neg_zero])
  rw [one_mul,map_sub,map_sub,← sub_eq_add_neg] at hh
  have hn : 0 ≤ av μ (sq (-g)) := av_nn μ fun x => sq_nonneg _
  linarith

variable {I : Type} [Fintype I]

omit [MeasurableSpace TorusOmega] [BorelSpace TorusOmega] in
lemma energy_shift (u : I → Ct) (b : I → Freq) :
    energy (fun i => u i * X (-b i)) = energy u := by
  ext z
  rw [eng_at,eng_at]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousMap.mul_apply,norm_mul,show ‖X (-b i) z‖ = 1 from Circle.norm_coe _,mul_one]

lemma cone (n : ℕ) (s : Finset Freq) (a : I → Coeff) (b : I → Freq)
    (A : Freq → Prop)
    (ha : ∀ k l, A k → A l → A (k+l)) (hb : ∀ k l, ¬ A k → ¬ A l → ¬ A (k+l)) :
    av μ (energy (fun i => tr s (keep (a i) fun k => A (k-b i))) ^ (2^n:ℕ)) ≤
      rcost n * av μ (energy (fun i => tr s (a i)) ^ (2^n:ℕ)) := by
  let p := fun i => keep (a i) (fun k => A (k-b i))
  let u := fun i => tr s (p i) * X (-b i)
  let v := fun i => tr s (p i-a i) * X (-b i)
  have he : u-v = fun i => tr s (a i) * X (-b i) := by
    funext i
    simp only [u,v,Pi.sub_apply,tr_sub]
    ring
  have h := riesz μ n I (Pack A) (Pack fun k => ¬ A k) (pack_mul ha)
    (pack_mul hb) (pack_le μ A) u v
    (fun i => pack_shift _ _ _ (by intro k hk; by_contra hn; simp [p,keep,hn] at hk))
    (fun i => pack_shift _ _ _ (by intro k hk hp; simp [p,keep,hp] at hk))
  rw [he,energy_shift (fun i => tr s (a i)) b] at h
  unfold u at h
  rw [energy_shift (fun i => tr s (p i)) b] at h
  exact h

def select (A : I → Freq → Prop) (a : I → Coeff) := fun i => keep (a i) (A i)
def profile (s : Finset Freq) (a : I → Coeff) := energy (fun i => tr s (a i))
def icost (n : ℕ) : ℝ := (2^(2^n:ℕ)*2^((2^n:ℕ)-1))*(rcost n + rcost n)
omit [MeasurableSpace TorusOmega] [BorelSpace TorusOmega] in
lemma icost_nn (n) : 0 ≤ icost n := by have := rcost_nn n; unfold icost; positivity

lemma intervals (n : ℕ) (s : Finset Freq) (a : I → Coeff) (j : ℕ) (l b : I → ℤ)
    (hl : ∀ i, l i ≤ b i) :
    av μ (profile s (select (fun i k => l i ≤ k j ∧ k j < b i) a) ^ (2^n:ℕ)) ≤
      icost n * av μ (profile s a ^ (2^n:ℕ)) := by
  let u := fun (f : I → ℤ) i => tr s (keep (a i) (fun k => f i ≤ k j))
  have h (f : I → ℤ) : av μ (energy (u f) ^ (2^n:ℕ)) ≤
      rcost n * av μ (profile s a ^ (2^n:ℕ)) := by
    have hh := cone μ n s a (fun i => Finsupp.single j (f i)) (fun k => 0 ≤ k j)
      (by intro k m; rw [Finsupp.add_apply]; omega)
      (by intro k m; rw [Finsupp.add_apply]; omega)
    simpa only [Finsupp.sub_apply,Finsupp.single_eq_same,sub_nonneg,u,profile] using hh
  have e : (fun i => tr s (select (fun i k => l i ≤ k j ∧ k j < b i) a i)) =
      u l - u b := by
    funext i
    unfold u
    rw [Pi.sub_apply,← tr_sub]
    congr 1
    funext k
    simp only [select,keep,Pi.sub_apply]
    have := hl i
    split_ifs <;> first | omega | simp
  unfold profile
  rw [e]
  exact (eng_pow_sub μ _ _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add (h l) (h b))
    (by positivity)).trans_eq (by unfold icost profile; ring))
end
end Polynomials

section Digits

def rot (j : ℕ) (z : Circle) : TorusOmega := Function.update 1 j z

lemma ch_rot (k : Freq) (j : ℕ) (z : Circle) : ch k (rot j z) = z ^ k j := by
  change k.prod (fun i a => rot j z i ^ a) = _
  rw [Finsupp.prod_eq_single j (by intro b _ hb; simp [rot,hb]) (by simp)]
  simp [rot]

lemma spin (k : Freq) (x y : TorusOmega) :
    X k (y*x) = X k y * X k x := by simp [X,map_mul]

def Invar (j : ℕ) (w : C(TorusOmega,ℝ)) :=
  ∀ (x : TorusOmega) (z : Circle), w (rot j z * x) = w x

lemma rot_norm (s : Finset Freq) (a : Coeff) (j : ℕ) (b : ℤ)
    (h : ∀ k, a k ≠ 0 → k j = b) (x) (z : Circle) :
    ‖tr s a (rot j z*x)‖ = ‖tr s a x‖ := by
  have e : tr s a (rot j z*x) = (↑(z^b) : ℂ)*tr s a x := by
    simp only [tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum,spin]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases ha : a k = 0
    · simp [ha]
    rw [show X k (rot j z) = (↑(z^b) : ℂ) by change (↑(ch k _) : ℂ) = _; rw [ch_rot,h k ha]]
    ring
  rw [e,norm_mul,Circle.norm_coe,one_mul]

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma rot_orth {j : ℕ} {w : C(TorusOmega,ℝ)} (hw : Invar j w)
    (s : Finset Freq) (a b : Coeff)
    (h : ∀ k l, a k ≠ 0 → b l ≠ 0 → k j ≠ l j) :
    ac μ (cw w * star (tr s a) * tr s b) = 0 := by
  apply separated μ s s a b id id w
  intro k l hk hl
  let m := -k+l
  have hm : m j ≠ 0 := by simpa [m,neg_add_eq_zero] using h k l hk hl
  have : NeZero (m j) := ⟨hm⟩
  obtain ⟨z,hz⟩ := (Circle.isQuotientCoveringMap_zpow (m j)).surjective (Circle.exp Real.pi)
  have hy : X m (rot j z) ≠ 1 := by
    change (ch m _ : ℂ) ≠ 1
    change z ^ m j = Circle.exp Real.pi at hz
    rw [ch_rot,hz]
    exact fun a => Circle.exp_pi_ne_one (Circle.coe_injective a)
  rw [mul_assoc, id_eq,id_eq,← X_neg,← X_add]
  let f := cw w * X m
  have he : X m (rot j z) * (∫ x, f x ∂μ) = 1 * (∫ x, f x ∂μ) := by
    rw [← integral_const_mul,one_mul,← integral_mul_left_eq_self (μ := μ) (fun x => f x) (rot j z)]
    apply integral_congr_ae
    filter_upwards with x
    change X m _ * ((w x:ℂ) * X m x) = (w (rot j z * x):ℂ) * X m (rot j z*x)
    rw [hw,spin,mul_left_comm]
  exact (mul_eq_mul_right_iff.mp he).resolve_left hy
end Digits

/- At digit j we retain the frequencies agreeing with the row's first j pivots.
The increment consists of first mismatches at j. Earlier squares in reverse time
are invariant under the rotation at j, which permits a weighted comparison. -/
section Paths
variable {I : Type} [Fintype I]

def agrees (b : ℕ → ℤ) (j : ℕ) (k : Freq) := ∀ u < j, k u = b u
def res (b : I → ℕ → ℤ) (a : I → Coeff) (j : ℕ) :=
  fun i => keep (a i) (agrees (b i) j)
def gap (b : I → ℕ → ℤ) (a : I → Coeff) (j : ℕ) := res b a j - res b a (j+1)

variable (b : I → ℕ → ℤ) (a : I → Coeff) (s : Finset Freq)
omit [Fintype I] in
lemma gap_ne (j : ℕ) (i : I) (k : Freq) (h : gap b a j i k ≠ 0) :
    agrees (b i) j k ∧ k j ≠ b i j := by
  have e : agrees (b i) (j+1) k ↔ agrees (b i) j k ∧ k j = b i j := by
    constructor
    · exact fun h => ⟨fun u hu => h u (by omega),h j (by omega)⟩
    · rintro ⟨h,h'⟩ u hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with e|rfl
      · exact h u e
      · exact h'
  by_cases he : agrees (b i) j k <;> by_cases hn : k j = b i j <;>
    simp_all [gap,res,keep]

lemma res_invar {j l : ℕ} (h : j < l) : Invar j (profile s (res b a l)) := by
  intro x z
  simp only [profile,eng_at]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (rot_norm s _ j (b i j) ?_ x z)
  intro k hk
  by_contra hn
  exact hk (if_neg fun he : agrees (b i) l k => hn (he j h))

lemma past_invar (d j : ℕ) :
    Invar j (Mom.tailSq d (fun l => profile s (gap b a l)) (j+1)) := by
  intro x z
  simp only [Mom.tailSq,ContinuousMap.sum_apply,profile,eng_at]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (· ^ 2) (rot_norm s _ j (b i j) (fun k hk =>
    (gap_ne b a l i k hk).1 j (Finset.mem_Ico.mp hl).1) x z)

lemma res_zero : profile s (res b a 0) = profile s a := by
  have e : res b a 0 = a := by funext i k; simp [res,agrees,keep]
  rw [e]

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma res_step (d j : ℕ) :
    Mom.Step μ (profile s (res b a (j+1))) (profile s (res b a j))
      (profile s (gap b a j)) (Mom.tailSq d (fun l => profile s (gap b a l)) (j+1)) := by
  let u := fun l i => tr s (res b a l i)
  have he : (fun i => tr s (gap b a j i)) = u j - u (j+1) := by
    funext i
    exact tr_sub _ _ _
  unfold profile
  rw [he]
  refine make_step μ _ _ _ (Mom.tail_nonneg (fun _ => eng_nn _) _) ?_
  intro W hw i
  have hi : Invar j W :=
    fun x z => hw _ _ (res_invar b a s (Nat.lt_succ_self j) x z) (past_invar b a s d j x z)
  rw [← tr_sub]
  apply rot_orth μ hi
  intro k l hk hl
  have ha : agrees (b i) (j+1) k := by
    by_contra hn
    exact hk (if_neg hn)
  rw [ha j (Nat.lt_succ_self _)]
  exact (gap_ne b a j i l hl).2.symm

lemma weighted (p : I → ℤ → Prop) (j : ℕ) (w : C(TorusOmega,ℝ))
    (hw : Invar j w) (hn : 0 ≤ w) :
    av μ (w * profile s (select (fun i k => p i (k j)) a)) ≤ av μ (w * profile s a) := by
  let c := select (fun i k => p i (k j)) a
  let u := fun i => tr s (c i)
  let v := fun i => tr s (a i)
  have h := cross_energy μ w u (v-u) (by
    intro i
    dsimp only [u,v,Pi.sub_apply]
    rw [← tr_sub]
    apply rot_orth μ hw
    intro k l hk hl he
    by_cases h : p i (l j)
    · simp [c,select,keep,h] at hl
    · simp [c,select,keep,he,h] at hk)
  rw [show u+(v-u) = v by abel,mul_sub,mul_sub,map_sub,map_sub] at h
  change av μ (w*energy u) ≤ av μ (w*energy v)
  exact sub_nonneg.mp (le_of_le_of_eq (av_nn μ (mul_nonneg hn (eng_nn (v-u))))
    (sub_eq_zero.mp h).symm)

omit [MeasurableSpace TorusOmega] [BorelSpace TorusOmega] [Fintype I] in
lemma gap_select (P : I → Freq → Prop) (t : I → ℕ) (l : I → ℕ → ℤ)
    (hp : ∀ i k, P i k ↔ Along 0 (t i) (l i) (b i) k) (j : ℕ) :
    gap b (select P a) j = select
      (fun i k => (if j ≤ t i then min (l i j) (b i j) else b i j) ≤ k j ∧ k j < b i j)
      (gap b a j) := by
  funext i k
  have he : agrees (b i) (j+1) k ↔ agrees (b i) j k ∧ k j = b i j := by
    constructor
    · exact fun h => ⟨fun u hu => h u (by omega),h j (by omega)⟩
    · rintro ⟨h,h'⟩ u hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with e|rfl
      · exact h u e
      · exact h'
  by_cases ha : agrees (b i) j k
  · by_cases hb : k j = b i j
    · simp [gap,res,keep,select,he,ha,hb]
    have e : P i k ↔
        (if j ≤ t i then min (l i j) (b i j) else b i j) ≤ k j ∧ k j < b i j := by
      rw [hp]
      constructor
      · rintro ⟨u,_,hu,hk,hl,hb'⟩
        have eq : u = j := by
          rcases lt_trichotomy u j with h|h|h
          · exact False.elim (hb'.ne (ha u h))
          · exact h
          · exact False.elim (hb (hk j (Nat.zero_le _) h))
        subst u
        rw [if_pos hu]
        exact ⟨(min_le_left _ _).trans hl,hb'⟩
      · rintro ⟨h,h'⟩
        exact ⟨j,Nat.zero_le _,by split at h <;> omega,fun u _ => ha u,by split at h <;> omega,h'⟩
    simp only [gap,res,Pi.sub_apply,select,keep,he,ha,hb,e]
    simp
  · simp [gap,res,keep,select,he,ha]

omit [MeasurableSpace TorusOmega] [BorelSpace TorusOmega] in
lemma terminal (P : I → Freq → Prop) (t : I → ℕ) (l : I → ℕ → ℤ)
    (hp : ∀ i k, P i k ↔ Along 0 (t i) (l i) (b i) k)
    {d : ℕ} (ht : ∀ i, t i < d) :
    profile s (res b (select P a) d) = 0 := by
  have e : res b (select P a) d = 0 := by
    funext i k
    by_cases h : agrees (b i) d k
    · have hn : ¬ P i k := by
        rw [hp]
        rintro ⟨j,_,hj,_,_,hb⟩
        exact hb.ne (h j (hj.trans_lt (ht i)))
      simp [res,select,keep,hn]
    · simp [res,keep,h]
  rw [e]
  ext z; simp [profile,tr,eng_at]

def pcost (n r : ℕ) := Mom.cost r * (Mom.out (Mom.L r) (icost n) r * Mom.revCost r)
omit [MeasurableSpace TorusOmega] [BorelSpace TorusOmega] in
lemma pcost_nn (n r : ℕ) : 0 ≤ pcost n r :=
  mul_nonneg (Mom.cost_pos _) (mul_nonneg (Mom.out_pos (Mom.Lpos _).le
    (icost_nn _) _) (Mom.revCost_pos _))

lemma paths {n r : ℕ} (hr : 2^n = r+1) (P : I → Freq → Prop) (h : ℕ)
    (hP : ∀ i, Tree.Path 0 h (P i)) :
    av μ (profile s (select P a) ^ (r+1)) ≤ pcost n r * av μ (profile s a ^ (r+1)) := by
  have h' (i : I) : ∃ t, t < h+1 ∧ ∃ l b, ∀ k, P i k ↔ Along 0 t l b k := by
    obtain ⟨t,_,ht,l,b,hb⟩ := (hP i).intervals
    exact ⟨t,by omega,l,b,hb⟩
  choose t ht l b hp using h'
  let c := select P a
  let U := fun (v : I → Coeff) j => profile s (res b v j)
  let D := fun (v : I → Coeff) j => profile s (gap b v j)
  have hu (v j) : 0 ≤ U v j := eng_nn _
  have hd (v j) : 0 ≤ D v j := eng_nn _
  have f := Mom.forward r (hu c) (hd c) (terminal b a s P t l hp ht)
    (fun j _ => res_step b c s μ _ j)
  have g := Mom.reverse (n := h+1) r (hu a) (hd a) (fun j _ => res_step b a s μ _ j)
  have q : av μ (Mom.tailSq (h+1) (D c) 0 ^ (r+1)) ≤
      Mom.out (Mom.L r) (icost n) r * av μ (Mom.tailSq (h+1) (D a) 0 ^ (r+1)) := by
    apply Mom.compareSq (icost_nn _) (hd c) (hd a)
    · intro j _
      let w := Mom.tailSq (h+1) (D c) (j+1) ^ r
      have hw : Invar j w := by
        intro x z
        simp only [w,ContinuousMap.pow_apply]
        exact congrArg (· ^ r) (past_invar b c s (h+1) j x z)
      change av μ (w * profile s (gap b (select P a) j)) ≤ _
      rw [gap_select b a P t l hp]
      exact weighted (gap b a j) s μ
        (fun i v => (if j ≤ t i then min (l i j) (b i j) else b i j) ≤ v ∧ v < b i j)
        j w hw (pow_nonneg (Mom.tail_nonneg (hd c) _) _)
    · intro j _
      change av μ (profile s (gap b (select P a) j) ^ (r+1)) ≤ _
      rw [gap_select b a P t l hp,← hr]
      exact intervals μ n s (gap b a j) j
        (fun i => if j ≤ t i then min (l i j) (b i j) else b i j) (fun i => b i j)
        (fun i => by split <;> simp)
  unfold U at f g
  rw [res_zero] at f g
  rw [pcost,mul_assoc,mul_assoc]
  exact f.trans (mul_le_mul_of_nonneg_left (q.trans
    (mul_le_mul_of_nonneg_left g (Mom.out_pos (Mom.Lpos _).le (icost_nn _) _))) (Mom.cost_pos _))
end Paths

section Dyadic
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℕ}

omit [μ.IsHaarMeasure] in
lemma moment_eq (hp : p.toReal = ↑(2*(r+1):ℕ)) (s : Finset Freq) (a : Coeff) :
    ‖poly μ p s a‖^(2*(r+1)) = av μ (sq (tr s a)^(r+1)) := by
  have he : poly μ p s a = ContinuousMap.toLp p μ ℂ (tr s a) := by
    simp [poly,wave,tr,map_sum]
  have ht : p ≠ ∞ := by rintro rfl; simp at hp; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hn := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hm : MemLp (tr s a) p μ :=
    (Lp.memLp _).ae_eq (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ (tr s a))
  rw [he,Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ _),
    hm.eLpNorm_eq_integral_rpow_norm hn ht,hp]
  simp only [Real.rpow_natCast]
  have ha : 0 ≤ ∫ x, ‖tr s a x‖ ^ (2*(r+1)) ∂μ := integral_nonneg fun x => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _),Real.rpow_inv_natCast_pow ha (by omega),av_eq]
  simp only [ContinuousMap.pow_apply,sq_at,pow_mul]

omit [μ.IsHaarMeasure] in
lemma moment_le (hp : p.toReal = ↑(2*(r+1):ℕ)) (s : Finset Freq) (a b : Coeff) (c : ℝ)
    (h : av μ (sq (tr s b)^(r+1)) ≤ c * av μ (sq (tr s a)^(r+1))) :
    ‖poly μ p s b‖ ≤ max 1 c * ‖poly μ p s a‖ := by
  rw [← moment_eq μ p hp,← moment_eq μ p hp] at h
  apply le_of_pow_le_pow_left₀ (n := 2*(r+1)) (by omega) (by positivity)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right (1:ℝ) c).trans
    (le_self_pow₀ (le_max_left _ _) (by omega))) (by positivity))

lemma lex_bound {n : ℕ} (hp : p.toReal = ↑(2*(r+1):ℕ)) (hr : 2^n = r+1) : LexBound μ p := by
  refine ⟨max 1 (rcost n),by positivity,fun b s a => ?_⟩
  apply moment_le μ p hp
  have h := cone μ n s (fun _ : Unit => a) (fun _ => b) (fun k => toLex k ≤ 0)
    (by intro k l hk hl; exact add_nonpos hk hl)
    (by intro k l hk hl; exact not_le.mpr (add_pos (lt_of_not_ge hk) (lt_of_not_ge hl)))
  have e : keep a (fun k => toLex (k-b) ≤ 0) = fun k => (lower b k : ℂ) * a k := by
    funext k
    by_cases hk : toLex k ≤ toLex b <;> simp [keep,lower,hk]
  simpa only [e,energy,Fintype.sum_unique,hr] using h
end Dyadic

/- The probability density is the square of the finite geometric sum divided by
its length. Counting the equal exponents gives its entire Fourier transform. -/
namespace Kernel
def Z (m : ℤ) : C(Circle,ℂ) := ⟨fun z => ↑(z^m : Circle), continuous_subtype_val.comp (by fun_prop : Continuous (fun z : Circle => z^m))⟩
lemma Z_add (m n : ℤ) : Z (m+n) = Z m * Z n := by
  ext1 z
  simp [Z,zpow_add]
lemma Z_neg (m : ℤ) : Z (-m) = star (Z m) := by
  ext1 z
  change (↑(z^(-m):Circle):ℂ) = conj (↑(z^m : Circle) : ℂ)
  rw [zpow_neg,Circle.coe_inv_eq_conj]
lemma Z_orth (m : ℤ) : ac ν (Z m) = if m = 0 then 1 else 0 := by
  split
  · subst m
    change ∫ z, Z 0 z ∂ν = 1
    simp [Z]
  next hm =>
    have : NeZero m := ⟨hm⟩
    obtain ⟨y,hy⟩ := (Circle.isQuotientCoveringMap_zpow m).surjective (Circle.exp Real.pi)
    have hn : Z m y ≠ 1 := by
      change y^m = Circle.exp Real.pi at hy
      change (↑(y^m) : ℂ) ≠ 1
      rw [hy]
      exact fun a => Circle.exp_pi_ne_one (Circle.coe_injective a)
    have he : Z m y * (∫ x, Z m x ∂ν) = 1 * (∫ x, Z m x ∂ν) := by
      rw [← integral_const_mul,one_mul,← integral_mul_left_eq_self (μ := ν) (fun x => Z m x) y]
      simp [Z,mul_zpow]
    exact (mul_eq_mul_right_iff.mp he).resolve_left hn

def S (R : ℕ) : C(Circle,ℂ) := ∑ i ∈ Finset.range R, Z i
def wt (R : ℕ) (z : Circle) := ENNReal.ofReal (‖S R z‖^2 / R)
def law (R : ℕ) := ν.withDensity (wt R)

lemma count (R a : ℕ) :
    ac ν (S R * star (S R) * Z a) = ↑(R-a:ℕ) := by
  unfold S
  rw [star_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
  simp only [Finset.mul_sum,Finset.sum_mul,map_sum,← Z_neg,← Z_add,Z_orth]
  have h (i j : ℕ) : (i:ℤ) + -j + a = 0 ↔ i+a = j := by omega
  simp only [h,Finset.sum_ite_eq,Finset.mem_range]
  rw [← Finset.sum_filter]
  have he : (Finset.range R).filter (fun i => i+a < R) = Finset.range (R-a) := by
    ext i; simp; omega
  rw [he]
  simp

lemma nat_law {R : ℕ} (hR : 0 < R) (a : ℕ) :
    ∫ z, Z a z ∂law R = (tent R a : ℂ) := by
  have hm : Measurable (wt R) := by unfold wt; fun_prop
  rw [law,integral_withDensity_eq_integral_toReal_smul hm (by
    filter_upwards with z; exact ENNReal.ofReal_lt_top)]
  have he : (fun z => (wt R z).toReal • Z a z) =
      fun z => (S R * star (S R) * Z a) z / (R:ℂ) := by
    funext z
    simp only [wt,ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖S R z‖^2/(R:ℝ)),
      Complex.real_smul,ContinuousMap.mul_apply,ContinuousMap.star_apply,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  rw [he,integral_div,show ∫ z, (S R * star (S R) * Z a) z ∂ν = _ from count R a]
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have t : tent R a = (↑(R-a:ℕ) : ℝ) / R := by
    unfold tent
    rcases le_total a R with h|h
    · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr (by exact_mod_cast h))),
        Nat.cast_sub h,sub_div,div_self hr.ne']
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr (by exact_mod_cast h))),
        Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
  simp [t]

lemma law_prob {R : ℕ} (hR : 0 < R) : IsProbabilityMeasure (law R) := by
  have h := nat_law hR 0
  have e : ((law R) Set.univ).toReal = 1 := by
    apply Complex.ofReal_injective
    simpa [Z,tent,Measure.real,Complex.real_smul] using h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

lemma law_int {R : ℕ} (hR : 0 < R) (m : ℤ) :
    ∫ z, Z m z ∂law R = (tent R m.natAbs : ℂ) := by
  rcases le_total 0 m with h|h
  · simpa only [Int.natCast_natAbs,abs_of_nonneg h] using nat_law hR m.natAbs
  have e : m = -(m.natAbs:ℤ) := by omega
  conv_lhs => rw [e,Z_neg]
  change ∫ z, conj (Z m.natAbs z) ∂law R = _
  rw [integral_conj,nat_law hR,Complex.conj_ofReal]
end Kernel

def embed {d : ℕ} (y : Fin d → Circle) : TorusOmega := ∏ i : Fin d, rot i (y i)

lemma embed_cont (d : ℕ) : Continuous (embed (d := d)) := by
  unfold embed
  apply continuous_finsetProd
  intro i _
  apply continuous_pi
  intro j
  by_cases h : j = i.val
  · subst j; simpa [rot] using (continuous_apply i : Continuous (fun y : Fin d → Circle => y i))
  · simp [rot,h,continuous_const]

section
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]

def batch (d R : ℕ) : Measure TorusOmega :=
  (Measure.pi (fun _ : Fin d => Kernel.law R)).map embed

lemma batch_prob (d : ℕ) {R} (hR : 0 < R) : IsProbabilityMeasure (batch d R) := by
  have :=  Kernel.law_prob hR
  exact Measure.isProbabilityMeasure_map (embed_cont d).measurable.aemeasurable

lemma batch_int (d : ℕ) {R} (hR : 0 < R) (k : Freq) :
    ∫ x, X k x ∂batch d R = (fejer d R k : ℂ) := by
  have :=  Kernel.law_prob hR
  rw [batch,integral_map (embed_cont d).measurable.aemeasurable
    (X k).continuous.aestronglyMeasurable]
  have h (y : Fin d → Circle) : X k (embed y) = ∏ i : Fin d, Kernel.Z (k i) (y i) := by
    change Circle.coeHom (ch k (embed y)) = _
    rw [embed,map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [ch_rot]
    rfl
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun i : Fin d => fun z => Kernel.Z (k i) z)]
  simp only [Kernel.law_int hR,fejer,Complex.ofReal_prod]
  exact Fin.prod_univ_eq_prod_range (fun i => (tent R (k i).natAbs : ℂ)) d
end

end Pel
end

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_313323
open scoped ENNReal ComplexConjugate Classical
namespace Pel

section Average
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma ci {E : Type} [NormedAddCommGroup E] {f : Ω → E} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma jensen {f : Ω → ℂ} (hf : Continuous f) (q : ℕ) :
    ‖∫ z, f z ∂μ‖ ^ q ≤ ∫ z, ‖f z‖ ^ q ∂μ := by
  let x := ∫ z, ‖f z‖ ∂μ
  have hx : 0 ≤ x := integral_nonneg (fun _ => norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) q).trans ?_
  have hw : Integrable (fun z => ‖f z‖ - x) μ := (ci hf.norm).sub (integrable_const x)
  have h := integral_mono (μ := μ) ((integrable_const (x^q)).add
    (hw.const_mul (Mom.slope q x))) (ci (hf.norm.pow q))
    (fun z => Mom.tangent hx (norm_nonneg (f z)) q)
  change (∫ z, x^q + Mom.slope q x * (‖f z‖ - x) ∂μ) ≤ _ at h
  rw [integral_add (integrable_const _) (hw.const_mul _),integral_const_mul,
    integral_sub (ci hf.norm) (integrable_const _)] at h
  simpa [x] using h

lemma scalar_step (u v : C(Ω,ℂ)) (V : C(Ω,ℝ)) (hv : 0 ≤ V)
    (h : ∀ W : C(Ω,ℝ), (∀ z z', sq u z = sq u z' → V z = V z' → W z = W z') →
      ac μ (cw W * star u * (v-u)) = 0) :
    Mom.Step μ (sq u) (sq v) (sq (v-u)) V := by
  have ht := make_step μ (fun _ : Unit => u) (fun _ => v) V hv (by
    intro W hw i
    apply h W
    simpa only [energy,Fintype.sum_unique] using hw)
  simpa only [energy,Fintype.sum_unique,Pi.sub_apply] using ht

end Average

section PiZero
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]

lemma fresh_zero {M : ℕ} (ρ : Fin M → Measure TorusOmega) [∀ i, IsProbabilityMeasure (ρ i)]
    (i : Fin M) (f : (Fin M → TorusOmega) → ℂ) (hf : Continuous f)
    (h : ∀ y, ∫ z, f (Function.update y i z) ∂ρ i = 0) :
    ∫ y, f y ∂Measure.pi ρ = 0 := by
  cases M with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hp := (measurePreserving_piFinSuccAbove ρ i).symm
    rw [← hp.integral_comp']
    refine (integral_prod_symm _ (hp.integrable_comp_of_integrable (ci hf))).trans ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards with y
    simpa only [Function.comp_apply,Pi.zero_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
      Fin.update_insertNth] using h (i.insertNth (α := fun _ => TorusOmega) (1:TorusOmega) y)
end PiZero

namespace T
variable (t : T)
abbrev Noise := Fin t.M → TorusOmega
abbrev Space := TorusOmega × t.Noise

def mass (i : ℕ) (k : Freq) : ℂ := fejer t.d (t.scale i) k
def shift (y : t.Noise) : TorusOmega := ∏ i, y i
def factor (l : ℕ) (k : Freq) (i : Fin t.M) (z : TorusOmega) : ℂ :=
  if i.val < l then X k z else t.mass i k
def phase (l : ℕ) (k : Freq) (y : t.Noise) : ℂ := ∏ i, t.factor l k i (y i)

lemma phase_cont (l : ℕ) (k : Freq) : Continuous (t.phase l k) := by
  apply continuous_finsetProd
  intro i _
  unfold factor
  split <;> fun_prop

lemma X_shift (k : Freq) (y : t.Noise) : X k (t.shift y) = ∏ i, X k (y i) := by
  change Circle.coeHom (ch k (∏ i, y i)) = _
  rw [map_prod,map_prod]
  rfl

lemma phase_end (k : Freq) (y : t.Noise) : t.phase t.M k y = X k (t.shift y) := by
  rw [X_shift]
  simp [phase,factor]

lemma phase_past (l : ℕ) (k : Freq) (y : t.Noise) (i : Fin t.M) (z : TorusOmega)
    (h : l ≤ i.val) : t.phase l k (Function.update y i z) = t.phase l k y := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases e : j = i
  · subst j; simp [factor,not_lt.mpr h]
  · simp [e]

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
def draw (i : Fin t.M) := batch t.d (t.scale i)

instance prob (i : Fin t.M) : IsProbabilityMeasure (t.draw i) :=
  batch_prob _ (by unfold scale; split; exact Nat.one_pos; exact t.wpos _)

lemma draw_mean (i : Fin t.M) (k : Freq) : ∫ z, X k z ∂t.draw i = t.mass i k :=
  batch_int _ (by unfold scale; split; exact Nat.one_pos; exact t.wpos _) _

lemma phase_mean (i : Fin t.M) (k : Freq) (y : t.Noise) :
    ∫ z, t.phase (i.val+1) k (Function.update y i z) ∂t.draw i = t.phase i.val k y := by
  let a := ∏ j ∈ Finset.univ.erase i, t.factor i.val k j (y j)
  have he (z : TorusOmega) :
      t.phase (i.val+1) k (Function.update y i z) = X k z * a := by
    rw [phase,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [factor]
    apply Finset.prod_congr rfl
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    have h : j.val ≠ i.val := fun e => hn (Fin.ext e)
    simp [factor,show j.val < i.val+1 ↔ j.val < i.val by omega,hn]
  simp_rw [he]
  rw [integral_mul_const,draw_mean,phase,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [factor,a]

abbrev aux := Measure.pi t.draw

lemma restore_phase (l : ℕ) (k : Freq) :
    ∫ y, t.phase l k y * X k (t.shift y)⁻¹ ∂t.aux = (t.H l k : ℂ) := by
  let f := fun i : Fin t.M => fun z => t.factor l k i z * conj (X k z)
  have he (y : t.Noise) : t.phase l k y * X k (t.shift y)⁻¹ = ∏ i, f i (y i) := by
    have hz : X k (t.shift y)⁻¹ = conj (X k (t.shift y)) := by
      change (↑(ch k _) : ℂ) = _
      rw [map_inv,Circle.coe_inv_eq_conj]
      rfl
    rw [hz,X_shift,map_prod,phase,← Finset.prod_mul_distrib]
  have hf (i : Fin t.M) : ∫ z, f i z ∂t.draw i =
      if l ≤ i.val then t.mass i k ^ 2 else 1 := by
    by_cases h : l ≤ i.val
    · simp only [f,factor,not_lt.mpr h,if_false,h,if_true,integral_const_mul,
        integral_conj,draw_mean,mass,Complex.conj_ofReal,pow_two]
    · have hx (z : TorusOmega) : X k z * conj (X k z) = 1 := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖X k z‖ = 1 from Circle.norm_coe _]
        norm_num
      simp [f,factor,h,lt_of_not_ge h,hx]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f]
  simp_rw [hf]
  rw [Fin.prod_univ_eq_prod_range (fun j => if l ≤ j then t.mass j k ^ 2 else 1),
    ← Finset.prod_filter]
  have e : (Finset.range t.M).filter (fun j => l ≤ j) = Finset.Ico l t.M := by
    ext j; simp [and_comm]
  simp [e,H,mass,Complex.ofReal_prod]

end T

namespace T
variable (t : T) (s : Finset Freq) (a : Coeff)
def lift (l : ℕ) : C(t.Space,ℂ) :=
  ⟨fun p => tr s (fun k => t.phase l k p.2 * a k) p.1, by
    simp only [tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply continuous_finsetSum
    intro k _
    exact (((t.phase_cont l k).comp continuous_snd).mul continuous_const).mul
      ((X k).continuous.comp continuous_fst)⟩

def delta (l : ℕ) := t.lift s a (l+1) - t.lift s a l

/-- At reverse time j there are M-j revealed shifts. The extra step from
M+1 to M introduces the initial mean. The input uses A i = a for every i,
while the projected sequence restricts A i to the path B i. -/
def seq (A : ℕ → Coeff) (j : ℕ) : C(t.Space,ℂ) :=
  if j ≤ t.M then t.lift s a 0 + ∑ l ∈ Finset.range (t.M-j), t.delta s (A l) l else 0

lemma lift_at (l : ℕ) (x : TorusOmega) (y : t.Noise) :
    t.lift s a l (x,y) = ∑ k ∈ s, t.phase l k y * a k * X k x := by
  simp only [lift,ContinuousMap.coe_mk,tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul]

lemma seq_jump (A : ℕ → Coeff) {j : ℕ} (hj : j < t.M) :
    t.seq s a A j - t.seq s a A (j+1) = t.delta s (A (t.M-(j+1))) (t.M-(j+1)) := by
  rw [seq,seq,if_pos hj.le,if_pos (show j+1 ≤ t.M from hj),show t.M-j = t.M-(j+1)+1 by omega,
    Finset.sum_range_succ]
  abel

lemma seq_past (A : ℕ → Coeff) (i : Fin t.M) {j : ℕ} (h : t.M-j ≤ i.val)
    (x : TorusOmega) (y : t.Noise) (z : TorusOmega) :
    t.seq s a A j (x,Function.update y i z) = t.seq s a A j (x,y) := by
  have e (l : ℕ) (b : Coeff) (hl : l ≤ i.val) :
      t.lift s b l (x,Function.update y i z) = t.lift s b l (x,y) := by
    simp only [lift_at,phase_past _ _ _ _ _ _ hl]
  unfold seq
  split
  · rw [ContinuousMap.add_apply,ContinuousMap.add_apply,e _ _ (Nat.zero_le _),
      ContinuousMap.sum_apply,ContinuousMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hn := (Finset.mem_range.mp hl).trans_le h
    rw [delta,ContinuousMap.sub_apply,ContinuousMap.sub_apply,e _ _ hn,e _ _ hn.le]
  · rfl

lemma seq_full : t.seq s a (fun _ => a) 0 = t.lift s a t.M := by
  simp only [seq,zero_le,if_true,Nat.sub_zero,delta,Finset.sum_range_sub]
  abel

lemma initial_jump (A : ℕ → Coeff) :
    t.seq s a A t.M - t.seq s a A (t.M+1) = t.lift s a 0 := by simp [seq]

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]

lemma lift_mean (i : Fin t.M) (x : TorusOmega) (y : t.Noise) :
    ∫ z, t.lift s a (i.val+1) (x,Function.update y i z) ∂t.draw i =
      t.lift s a i.val (x,y) := by
  simp_rw [lift_at]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => by rw [integral_mul_const,integral_mul_const,phase_mean]
  intro k _
  apply ci
  exact (((t.phase_cont _ _).comp (by fun_prop :
    Continuous fun z => Function.update y i z)).mul continuous_const).mul continuous_const

lemma delta_zero (i : Fin t.M) (x : TorusOmega) (y : t.Noise) :
    ∫ z, t.delta s a i.val (x,Function.update y i z) ∂t.draw i = 0 := by
  have e (z : TorusOmega) : t.lift s a i.val (x,Function.update y i z) = t.lift s a i.val (x,y) := by
    simp only [lift_at,phase_past _ _ _ _ _ _ le_rfl]
  simp_rw [delta,ContinuousMap.sub_apply,e]
  rw [integral_sub (ci (by fun_prop)) (integrable_const _),lift_mean]
  simp
end T

namespace T
variable (t : T) (s : Finset Freq) (a : Coeff) (A : ℕ → Coeff)

def jump (j : ℕ) := t.seq s a A j - t.seq s a A (j+1)
def jumpsq (j : ℕ) := sq (t.jump s a A j)
def past (j : ℕ) := Mom.tailSq (t.M+1) (t.jumpsq s a A) j

lemma past_nn (j : ℕ) : 0 ≤ t.past s a A j :=
  Mom.tail_nonneg (fun _ _ => sq_nonneg _) _

lemma tail_past (i : Fin t.M) {j : ℕ} (h : t.M-j ≤ i.val)
    (x : TorusOmega) (y : t.Noise) (z : TorusOmega) :
    t.past s a A j (x,Function.update y i z) = t.past s a A j (x,y) := by
  rw [past,Mom.tailSq,ContinuousMap.sum_apply,ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := (Finset.mem_Ico.mp hl).1
  simp only [jumpsq,sq_at,jump,ContinuousMap.sub_apply,
    seq_past _ _ _ _ i (show t.M-l ≤ i.val by omega),
    seq_past _ _ _ _ i (show t.M-(l+1) ≤ i.val by omega)]

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ]
abbrev joint := μ.prod t.aux

lemma seq_step (j : ℕ) (hj : j < t.M+1) :
    Mom.Step (t.joint μ) (sq (t.seq s a A (j+1))) (sq (t.seq s a A j))
      (t.jumpsq s a A j) (t.past s a A (j+1)) := by
  refine scalar_step _ _ _ (t.past_nn s a A _) ?_
  intro W hw
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|h
  · subst j; simp [seq]
  let i : Fin t.M := ⟨t.M-(j+1),by omega⟩
  let f := cw W * star (t.seq s a A (j+1)) * t.jump s a A j
  change ∫ p, f p ∂t.joint μ = 0
  rw [integral_prod _ (ci f.continuous)]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  apply fresh_zero t.draw i _ (by fun_prop)
  intro y
  have he (z : TorusOmega) :
      f (x,Function.update y i z) =
      (W (x,y) : ℂ) * conj (t.seq s a A (j+1) (x,y)) *
        t.delta s (A i.val) i.val (x,Function.update y i z) := by
    have hs := t.seq_past s a A i (j := j+1) le_rfl x y z
    have hw' := hw _ _ (by simp only [sq_at,hs] : sq (t.seq s a A (j+1)) (x,Function.update y i z)
      = sq (t.seq s a A (j+1)) (x,y)) (t.tail_past s a A i le_rfl x y z)
    simp only [f,ContinuousMap.mul_apply,cw,ContinuousMap.coe_mk,hw',
      ContinuousMap.star_apply,Complex.star_def,hs,jump,seq_jump _ _ _ _ h]
    rfl
  simp_rw [he]
  rw [integral_const_mul,delta_zero,mul_zero]

lemma seq_fwd (r : ℕ) :
    av (t.joint μ) (sq (t.seq s a A 0)^(r+1)) ≤
      Mom.cost r * av (t.joint μ) (t.past s a A 0^(r+1)) := by
  apply Mom.forward (u := fun j => sq (t.seq s a A j)) (a := t.jumpsq s a A)
    r (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) _ (t.seq_step s a A μ)
  ext z
  simp [sq_at,seq]

lemma seq_rev (r : ℕ) :
    av (t.joint μ) (t.past s a A 0^(r+1)) ≤
      Mom.revCost r * av (t.joint μ) (sq (t.seq s a A 0)^(r+1)) :=
  Mom.reverse (u := fun j => sq (t.seq s a A j)) (a := t.jumpsq s a A)
    r (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (t.seq_step s a A μ)
end T

namespace T
variable (t : T) (s : Finset Freq) (a : Coeff)
/-- The extra row agrees with the identity on the finite frequency support,
so the initial mean participates in the same square function estimate. -/
def row (j : Fin (t.M+1)) (k : Freq) :=
  if j.val < t.M then t.B (t.M-(j.val+1)) k else (k 0).natAbs ≤ s.sup (fun l => (l 0).natAbs)

lemma row_path (j : Fin (t.M+1)) : Tree.Path 0 t.h (t.row s j) := by
  by_cases h : j.val < t.M
  · rw [show t.row s j = t.B (t.M-(j.val+1)) by funext k; simp [row,h]]
    exact (t.spec (by omega)).1
  · rw [show t.row s j = fun k => (k 0).natAbs ≤ s.sup (fun l => (l 0).natAbs) by
      funext k; simp [row,h]]
    exact Tree.Path.last 0 t.h _

def mode (y : t.Noise) (j : Fin (t.M+1)) (k : Freq) :=
  if j.val < t.M then (t.phase (t.M-(j.val+1)+1) k y - t.phase (t.M-(j.val+1)) k y) * a k
  else t.phase 0 k y * a k

def projected (i : ℕ) := keep a (t.B i)

lemma jump_at (x : TorusOmega) (y : t.Noise) (j : Fin (t.M+1)) :
    t.jump s a (fun _ => a) j.val (x,y) = tr s (t.mode a y j) x ∧
    t.jump s a (t.projected a) j.val (x,y) =
      tr s (keep (t.mode a y j) (t.row s j)) x := by
  by_cases h : j.val < t.M
  · simp only [jump,seq_jump _ _ _ _ h,delta,ContinuousMap.sub_apply,lift_at,mode,
      if_pos h,projected,keep,row,tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,← Finset.sum_sub_distrib]
    constructor <;> apply Finset.sum_congr rfl <;> intro k _
    · ring
    · split <;> ring
  · have e : j.val = t.M := by omega
    simp only [jump,e,initial_jump,lift_at,tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,keep,row,mode,if_neg (lt_irrefl t.M)]
    exact ⟨True.intro,Finset.sum_congr rfl (fun k hk => by
      rw [if_pos (Finset.le_sup (f := fun l : Freq => (l 0).natAbs) hk)])⟩

lemma past_at (x : TorusOmega) (y : t.Noise) :
    t.past s a (fun _ => a) 0 (x,y) = profile s (t.mode a y) x ∧
    t.past s a (t.projected a) 0 (x,y) =
      profile s (select (t.row s) (t.mode a y)) x := by
  have e : Finset.Ico 0 (t.M+1) = Finset.range (t.M+1) := by ext; simp
  simp only [past,Mom.tailSq,e,ContinuousMap.sum_apply,← Fin.sum_univ_eq_sum_range,
    jumpsq,sq_at,profile,eng_at,select]
  exact ⟨Finset.sum_congr rfl fun j _ => by rw [(t.jump_at s a x y j).1],
    Finset.sum_congr rfl fun j _ => by rw [(t.jump_at s a x y j).2]⟩

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma compare (n r : ℕ) (hr : 2^n = r+1) :
    av (t.joint μ) (t.past s a (t.projected a) 0 ^ (r+1)) ≤
      pcost n r * av (t.joint μ) (t.past s a (fun _ => a) 0 ^ (r+1)) := by
  let U := t.past s a (t.projected a) 0 ^ (r+1)
  let V := t.past s a (fun _ => a) 0 ^ (r+1)
  have hu := ci (μ := t.joint μ) U.continuous
  have hv := ci (μ := t.joint μ) V.continuous
  change (∫ z, U z ∂μ.prod t.aux) ≤ pcost n r * ∫ z, V z ∂μ.prod t.aux
  rw [integral_prod_symm _ hu,integral_prod_symm _ hv,← integral_const_mul]
  apply integral_mono hu.integral_prod_right (hv.integral_prod_right.const_mul _)
  intro y
  have e := paths (t.mode a y) s μ hr (t.row s) t.h (t.row_path s)
  simp only [av_eq,ContinuousMap.pow_apply] at e
  simp only [U,V,ContinuousMap.pow_apply]
  simp_rw [fun x => (t.past_at s a x y).1,fun x => (t.past_at s a x y).2]
  exact e

lemma lift_norm (q : ℕ) :
    av (t.joint μ) (sq (t.lift s a t.M)^q) = av μ (sq (tr s a)^q) := by
  rw [av_eq,integral_prod_symm _ (ci (by fun_prop))]
  have he (y : t.Noise) : ∫ x, (sq (t.lift s a t.M)^q) (x,y) ∂μ = av μ (sq (tr s a)^q) := by
    rw [av_eq,← integral_mul_left_eq_self (μ := μ) (fun x => (sq (tr s a)^q) x) (t.shift y)]
    apply integral_congr_ae
    filter_upwards with x
    have e : t.lift s a t.M (x,y) = tr s a (t.shift y*x) := by
      rw [lift_at]
      simp only [phase_end,tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,spin]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [ContinuousMap.pow_apply,sq_at,e]
  simp_rw [he]
  simp

def mcost (n r : ℕ) := Mom.cost r * (pcost n r * Mom.revCost r)
omit [MeasurableSpace TorusOmega] [BorelSpace TorusOmega] in
lemma mcost_nn (n r : ℕ) : 0 ≤ mcost n r :=
  mul_nonneg (Mom.cost_pos _) (mul_nonneg (pcost_nn _ _) (Mom.revCost_pos _))

lemma seq_bound (n r : ℕ) (hr : 2^n = r+1) :
    av (t.joint μ) (sq (t.seq s a (t.projected a) 0)^(r+1)) ≤
      mcost n r * av μ (sq (tr s a)^(r+1)) := by
  have g := t.seq_rev s a (fun _ => a) μ r
  rw [seq_full,lift_norm] at g
  rw [mcost,mul_assoc,mul_assoc]
  exact (t.seq_fwd s a _ μ r).trans (mul_le_mul_of_nonneg_left
    ((t.compare s a μ n r hr).trans (mul_le_mul_of_nonneg_left g (pcost_nn _ _))) (Mom.cost_pos _))
end T

section Contract
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma contract {Ω : Type} [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (f : C(TorusOmega × Ω,ℂ)) (g : Ct)
    (b : Ω → TorusOmega) (hb : Continuous b)
    (hg : ∀ x, ∫ y, f (b y * x,y) ∂ρ = g x) (q : ℕ) :
    av μ (sq g ^ q) ≤ av (μ.prod ρ) (sq f ^ q) := by
  let v := sq f ^ q
  let w := fun p : TorusOmega × Ω => v (b p.2 * p.1,p.2)
  have hw : Integrable w (μ.prod ρ) := ci (by unfold w; fun_prop)
  have hv := ci (μ := μ.prod ρ) v.continuous
  have he : ∫ p, w p ∂μ.prod ρ = av (μ.prod ρ) v := by
    rw [av_eq,integral_prod_symm _ hw,integral_prod_symm _ hv]
    exact integral_congr_ae (ae_of_all _ fun y =>
      integral_mul_left_eq_self (μ := μ) (fun x => v (x,y)) (b y))
  change _ ≤ av (μ.prod ρ) v
  rw [← he,integral_prod _ hw,av_eq]
  refine integral_mono (ci (by fun_prop)) hw.integral_prod_left ?_
  intro x
  have h := jensen (μ := ρ) (f := fun y => f (b y*x,y)) (by fun_prop) (2*q)
  rw [hg] at h
  simpa only [w,v,ContinuousMap.pow_apply,sq_at,pow_mul] using h

def tail (d : ℕ) (z : TorusOmega) : TorusOmega := fun j => if d ≤ j then z j else 1

lemma tail_char (d : ℕ) (k : Freq) :
    ∫ z, X k (tail d z) ∂μ = if Flat d k then 1 else 0 := by
  have e (z : TorusOmega) : X k (tail d z) = X (k.filter (d ≤ ·)) z := by
    change (↑(k.prod (fun j m => tail d z j ^ m)) : ℂ) =
      ↑((k.filter (d ≤ ·)).prod (fun j m => z j ^ m))
    rw [Finsupp.prod_filter_index,Finsupp.support_filter,Finsupp.prod,Finset.prod_filter]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : d ≤ j <;> simp [tail,h] <;> rfl
  simp_rw [e]
  rw [orth]
  have he : k.filter (d ≤ ·) = 0 ↔ Flat d k := Finsupp.filter_eq_zero_iff _ _
  by_cases hf : Flat d k
  · rw [if_pos (he.mpr hf),if_pos hf]
  · rw [if_neg (mt he.mp hf),if_neg hf]

lemma flat_le (d : ℕ) (s : Finset Freq) (a : Coeff) (q : ℕ) :
    av μ (sq (tr s (keep a (Flat d))) ^ q) ≤ av μ (sq (tr s a) ^ q) := by
  let f : C(TorusOmega × TorusOmega,ℂ) := ⟨fun p => tr s a p.1, by fun_prop⟩
  have ht : Continuous (tail d) := by
    apply continuous_pi
    intro j
    unfold tail
    split <;> fun_prop
  have h (x : TorusOmega) : ∫ y, f (tail d y*x,y) ∂μ = tr s (keep a (Flat d)) x := by
    simp only [f,ContinuousMap.coe_mk,tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [spin]
      rw [integral_const_mul,integral_mul_const,tail_char]
      by_cases h : Flat d k <;> simp [keep,h]
    · intro k _
      apply ci
      fun_prop
  refine (contract μ μ f _ _ ht h q).trans_eq ?_
  rw [av_eq,integral_prod _ (ci (by fun_prop)),av_eq]
  simp [sq_at,f]
end Contract

namespace T
variable (t : T) (s : Finset Freq) (a : Coeff)
lemma shift_cont : Continuous t.shift := by unfold shift; fun_prop

def back (x : TorusOmega) (y : t.Noise) : t.Space := ((t.shift y)⁻¹*x,y)

lemma back_cont (x : TorusOmega) : Continuous (t.back x) :=
  (t.shift_cont.inv.mul continuous_const).prodMk continuous_id

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]

lemma restore_lift (l : ℕ) (x : TorusOmega) :
    ∫ y, t.lift s a l (t.back x y) ∂t.aux =
      ∑ k ∈ s, (t.H l k : ℂ) * a k * X k x := by
  simp_rw [back,lift_at]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e (y : t.Noise) : t.phase l k y * a k * X k ((t.shift y)⁻¹*x) =
        (t.phase l k y * X k (t.shift y)⁻¹) * a k * X k x := by rw [spin]; ring
    simp_rw [e]
    rw [integral_mul_const,integral_mul_const,restore_phase]
  intro k _
  apply ci
  exact ((t.phase_cont l k).mul continuous_const).mul
    ((X k).continuous.comp (t.shift_cont.inv.mul continuous_const))

/-- Undoing the full translation and averaging recovers the blended multiplier
before the final averaging in the unused coordinates. -/
lemma restore (x : TorusOmega) :
    ∫ y, t.seq s a (t.projected a) 0 (t.back x y) ∂t.aux =
      tr s (fun k => (t.mix k : ℂ) * a k) x := by
  have hu (b : Coeff) (l : ℕ) : Integrable (fun y => t.lift s b l (t.back x y)) t.aux :=
    ci ((t.lift s b l).continuous.comp (t.back_cont x))
  have hv (l : ℕ) : Integrable (fun y => t.delta s (t.projected a l) l (t.back x y)) t.aux :=
    ci ((t.delta s (t.projected a l) l).continuous.comp (t.back_cont x))
  simp only [seq,zero_le,if_true,Nat.sub_zero,ContinuousMap.add_apply,ContinuousMap.sum_apply]
  rw [integral_add (hu _ _) (integrable_finsetSum _ (fun i _ => hv i)),integral_finsetSum _
    (fun i _ => hv i)]
  simp only [delta,ContinuousMap.sub_apply,integral_sub (hu _ _) (hu _ _),restore_lift]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.range t.M),← Finset.sum_add_distrib]
  simp only [tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mix,Complex.ofReal_add,Complex.ofReal_sum,add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t.B i k <;> simp [h,projected,keep]
  ring
end T

section ExactDyadic
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma mix_bound (t : T) (s : Finset Freq) (a : Coeff)
    (n r : ℕ) (hr : 2^n = r+1) :
    av μ (sq (tr s (fun k => (t.mix k : ℂ)*a k))^(r+1)) ≤
      T.mcost n r * av μ (sq (tr s a)^(r+1)) := by
  exact (contract μ t.aux (t.seq s a (t.projected a) 0) _ (fun y => (t.shift y)⁻¹)
    t.shift_cont.inv (t.restore s a) _).trans (t.seq_bound s a μ n r hr)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
lemma tree_bound {n r : ℕ} (hp : p.toReal = ↑(2*(r+1):ℕ)) (hr : 2^n = r+1) :
    TreeBound μ p := by
  refine ⟨max 1 (T.mcost n r),by positivity,fun t s a => ?_⟩
  apply moment_le μ p hp
  have he : (fun k => (t.blend k : ℂ)*a k) =
      keep (fun k => (t.mix k : ℂ)*a k) (Flat t.d) := by
    funext k
    by_cases h : Flat t.d k <;> simp [T.blend,keep,h]
  rw [he]
  exact (flat_le μ _ _ _ _).trans (mix_bound μ t s a n r hr)

/-- Uniform exact prefix bounds on all dyadic lines. -/
theorem endpoint_dyadic (n : ℕ) (hp : p = (2:ℝ≥0∞)^(n+1)) :
    Bounded μ p (mask ∘ initial) := by
  let r := 2^n-1
  have hr : 2^n = r+1 := (Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ (2:ℕ)^n)).symm
  have he : p.toReal = ↑(2*(r+1):ℕ) := by
    rw [hp,← hr,ENNReal.toReal_pow,pow_succ']
    simp
  exact endpoint μ p (tree_bound μ p he hr) (lex_bound μ p he hr)

theorem basis_dyadic (n : ℕ) (hp : p = (2:ℝ≥0∞)^(n+1)) :
    IsSchauderBasis (wave μ p ∘ order) ∧ ∀ j, IsCharacterElem ((wave μ p ∘ order) j) :=
  basis_of_bound μ p (by rw [hp]; finiteness) (endpoint_dyadic μ p n hp)
end ExactDyadic

end Pel
end

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_313323
open scoped ENNReal ComplexConjugate Classical
namespace Pel

/-!
## Interpolation of exact finite projections

The bilinear form pairs a prefix projection with an unprojected function.
Its second Fourier index is negated. Conjugating both inputs and exchanging
them therefore preserves its norm even for asymmetric prefixes.
-/
namespace Interp

abbrev Raw := TorusOmega → ℂ

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ]

abbrev SF := SimpleFunc TorusOmega ℂ

def ft (f : Raw) (k : Freq) := ∫ x, X (-k) x * f x ∂μ
def pair (s : Finset Freq) (f g : Raw) := ∑ k ∈ s, ft μ f k * ft μ g (-k)
def power (p : ℝ) (f : Raw) := ∫ x, ‖f x‖ ^ p ∂μ
def size (p : ℝ) (f : Raw) := power μ p f ^ p⁻¹
def Good (p q c : ℝ) := ∀ (n : ℕ) (f g : SF),
  ‖pair μ (initial n) f g‖ ≤ c * (size μ p f * size μ q g)

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma power_nn (p : ℝ) (f : Raw) : 0 ≤ power μ p f :=
  integral_nonneg fun _ => by positivity

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma size_nn (p : ℝ) (f : Raw) : 0 ≤ size μ p f :=
  Real.rpow_nonneg (power_nn μ p f) _

omit [IsProbabilityMeasure μ] in
lemma ft_int {g : Raw} (hg : Integrable g μ) (k : Freq) :
    Integrable (fun x => X k x * g x) μ := by
  apply hg.norm.mono' ((X k).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,show ‖X k x‖ = 1 from Circle.norm_coe _,one_mul]

omit [IsProbabilityMeasure μ] in
lemma pairing (s : Finset Freq) (f g : Raw) (hg : Integrable g μ) :
    pair μ s f g = ∫ x, tr s (ft μ f) x * g x ∂μ := by
  simp only [tr,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.sum_mul,
    mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (ft_int μ hg k).const_mul _)]
  simp only [pair,ft,neg_neg,integral_const_mul]

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma ft_conj (f : Raw) (k : Freq) :
    ft μ (fun x => conj (f x)) k = conj (ft μ f (-k)) := by
  rw [ft,ft,neg_neg,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [X_neg,map_mul]
  rfl

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma flip {p q c : ℝ} (h : Good μ p q c) : Good μ q p c := by
  intro n f g
  have e : pair μ (initial n) (g.map conj) (f.map conj) =
      conj (pair μ (initial n) f g) := by
    simp only [pair,SimpleFunc.coe_map,Function.comp_def,ft_conj,neg_neg,map_sum,map_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have eq (u : SF) (r : ℝ) : size μ r (u.map conj) = size μ r u := by
    simp [size,power]
  have ht := h n (g.map conj) (f.map conj)
  rw [e,RCLike.norm_conj,eq,eq,mul_comm (size μ p g)] at ht
  exact ht

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma size_lp {f : Raw} (hf : MemLp f p μ) (ht : p ≠ ∞) :
    ‖hf.toLp f‖ = size μ p.toReal f := by
  have hp := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm hp ht]
  exact ENNReal.toReal_ofReal (size_nn μ _ _)

lemma ft_lp {f : Raw} (hf : MemLp f p μ) (k : Freq) :
    coeff μ p k (hf.toLp f) = ft μ f k := by
  rw [coeff_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

lemma cont_lp (u : Ct) : MemLp u p μ :=
  (Lp.memLp _).ae_eq (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ u)

lemma size_tr (ht : p ≠ ∞) (s : Finset Freq) (a : Coeff) :
    size μ p.toReal (tr s a) = ‖poly μ p s a‖ := by
  rw [← size_lp μ p (cont_lp μ p _) ht]
  congr 1
  have e : poly μ p s a = ContinuousMap.toLp p μ ℂ (tr s a) := by
    simp [poly,tr,wave,map_sum]
  rw [e]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans (ContinuousMap.coeFn_toLp μ _).symm)

variable [μ.IsHaarMeasure]

lemma proj_bound (ht : p ≠ ∞) (hb : Bounded μ p (mask ∘ initial)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n (f : Lp ℂ p μ), ‖proj μ p (initial n) f‖ ≤ c * ‖f‖ := by
  obtain ⟨c,hc,h⟩ := hb
  refine ⟨c,hc,fun n f => ?_⟩
  have hx := Submodule.dense_iff_topologicalClosure_eq_top.mpr (wave_dense μ p ht) f
  rw [← partial_eq]
  refine le_on_closure
    (f := fun y => ‖partialSum (wave μ p ∘ order) (coeff μ p ∘ order) n y‖)
    (g := fun y => c * ‖y‖) ?_ (by fun_prop) (by fun_prop) hx
  intro y hy
  obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  change ‖partialSum (wave μ p ∘ order) (coeff μ p ∘ order) n (poly μ p a.support a)‖ ≤ _
  rw [partial_eq,proj_poly]
  exact h n _ _

lemma good_of_bound (ht : p ≠ ∞) {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hb : Bounded μ p (mask ∘ initial)) :
    ∃ c : ℝ, 0 ≤ c ∧ Good μ p.toReal q c := by
  obtain ⟨c,hc,h⟩ := proj_bound μ p ht hb
  refine ⟨c,hc,fun n f g => ?_⟩
  let u := tr (initial n) (ft μ f)
  have hf := f.memLp_of_isFiniteMeasure p μ
  have hg := g.memLp_of_isFiniteMeasure (ENNReal.ofReal q) μ
  have hu : size μ p.toReal u ≤ c * size μ p.toReal f := by
    rw [← size_lp μ p hf ht,size_tr μ p ht]
    have H := h n (hf.toLp f)
    simp only [proj,ft_lp] at H
    exact H
  rw [pairing μ _ _ _ (memLp_one_iff_integrable.mp (g.memLp_of_isFiniteMeasure 1 μ)),← mul_assoc]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  have hu' : MemLp u (ENNReal.ofReal p.toReal) μ := by
    rw [ENNReal.ofReal_toReal ht]
    exact cont_lp μ p _
  have hh := integral_mul_norm_le_Lp_mul_Lq hpq hu' hg
  rw [one_div,one_div] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hu (size_nn μ q g))

end Interp

namespace Interp
open Complex.HadamardThreeLines

def FlatStrip (F : ℂ → ℂ) := Differentiable ℂ F ∧
  ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M

lemma flat_const (a : ℂ) : FlatStrip (fun _ => a) :=
  ⟨differentiable_const _,‖a‖,fun _ _ => le_rfl⟩

lemma FlatStrip.mul {F G : ℂ → ℂ} (hf : FlatStrip F) (hg : FlatStrip G) :
    FlatStrip (fun z => F z * G z) := by
  obtain ⟨df,A,hA⟩ := hf
  obtain ⟨dg,B,hB⟩ := hg
  refine ⟨df.mul dg,A*B,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz))

lemma flat_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, FlatStrip (f i)) : FlatStrip (fun z => ∑ i ∈ s, f i z) := by
  choose A hA using fun i => (h i).2
  refine ⟨?_,∑ i ∈ s, A i,fun z hz => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => hA i z hz)⟩
  exact Differentiable.fun_sum fun i _ => (h i).1

def line (s t : ℝ) := (1-t)*2⁻¹+t*s

/-- On nonzero values this keeps the phase at real parameters and varies
the modulus by a complex power. The leading factor also handles zero. -/
def twist (r s : ℝ) (z x : ℂ) :=
  x * Complex.exp ((Real.log ‖x‖ : ℂ) * (((1-z)*(2:ℂ)⁻¹+z*(s:ℂ))*(r:ℂ)-1))

lemma twist_norm (r s : ℝ) (z x : ℂ) :
    ‖twist r s z x‖ = ‖x‖ * Real.exp (Real.log ‖x‖ * (line s z.re*r-1)) := by
  rw [twist,norm_mul,Complex.norm_exp]
  simp [line,Complex.mul_re,Complex.mul_im]

lemma twist_flat (r s : ℝ) (x : ℂ) : FlatStrip (fun z => twist r s z x) := by
  have h : Differentiable ℂ (fun z => twist r s z x) := by unfold twist; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    (h.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  refine ⟨h,M,fun z hz => ?_⟩
  have ht := hM (mem_image_of_mem _ (show z.re ∈ Icc (0:ℝ) 1 from hz))
  simpa only [Function.comp_apply,twist_norm,Complex.ofReal_re] using ht

lemma twist_at {r s t : ℝ} (hr : 0 < r) (h : line s t = r⁻¹) (x : ℂ) :
    twist r s t x = x := by
  have he : (1-(t:ℂ))*(2:ℂ)⁻¹+(t:ℂ)*s = (↑(r⁻¹) : ℂ) := by
    rw [← h]
    simp [line]
  simp [twist,he,hr.ne']

lemma twist_pow {r s u : ℝ} (hr : 0 < r) (hu : 0 < u) (z x : ℂ)
    (h : line s z.re = u⁻¹) :
    ‖twist r s z x‖ ^ u = ‖x‖ ^ r := by
  by_cases hx : x = 0
  · simp [hx,twist,Real.zero_rpow hr.ne',Real.zero_rpow hu.ne']
  have hn := norm_pos_iff.mpr hx
  rw [twist_norm,h,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos hn,
    Real.log_mul hn.ne' (Real.exp_pos _).ne',Real.log_exp]
  congr 1
  field_simp
  ring

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ]

def turn (f : SF) (p s : ℝ) (z : ℂ) : SF := f.map (twist p s z)

lemma ft_flat (f : SF) (p s : ℝ) (k : Freq) :
    FlatStrip (fun z => ft μ (turn f p s z) k) := by
  let e (c : ℂ) := (f ⁻¹' {c}).indicator (fun x => X (-k) x)
  have hi (c : ℂ) : Integrable (e c) μ :=
    (ci (X (-k)).continuous).indicator (f.measurableSet_fiber c)
  have he : (fun z => ft μ (turn f p s z) k) =
      (fun z => ∑ c ∈ f.range, (∫ x, e c x ∂μ) * twist p s z c) := by
    funext z
    have eq (x : TorusOmega) :
        X (-k) x * turn f p s z x = ∑ c ∈ f.range, e c x * twist p s z c := by
      rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
      · simp [e,turn]
      · intro c _ hc
        simp [e,hc.symm]
    rw [ft]
    simp_rw [eq]
    rw [integral_finsetSum _ (fun c _ => (hi c).mul_const _)]
    simp only [integral_mul_const]
  rw [he]
  exact flat_sum f.range (fun c z => (∫ x, e c x ∂μ) * twist p s z c)
    (fun c => (flat_const _).mul (twist_flat _ _ _))

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma turn_size {r s u : ℝ} (hr : 0 < r) (hu : 0 < u) (f : SF) (z : ℂ)
    (h : line s z.re = u⁻¹) :
    size μ u (turn f r s z) = power μ r f ^ u⁻¹ := by
  simp only [size,power,turn,SimpleFunc.map_apply,fun x => twist_pow hr hu z x h]

omit [BorelSpace TorusOmega] in
lemma turn_at {r s t : ℝ} (hr : 0 < r) (h : line s t = r⁻¹) (f : SF) :
    turn f r s t = f := by
  ext x
  exact twist_at hr h _

end Interp

namespace Interp
open Complex.HadamardThreeLines

lemma power_line {A s t : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ s) (ht : t ∈ Icc (0:ℝ) 1) :
    (A ^ (2:ℝ)⁻¹) ^ (1-t) * (A ^ s) ^ t = A ^ line s t := by
  have h₁ := ht.1
  have h₂ := sub_nonneg.mpr ht.2
  rw [line,Real.rpow_add_of_nonneg ha (by positivity) (by positivity),mul_comm (1-t),
    mul_comm t,Real.rpow_mul ha,Real.rpow_mul ha]

lemma product_line {A B c d r s t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t ∈ Icc (0:ℝ) 1) :
    (c * (A ^ (2:ℝ)⁻¹ * B ^ (2:ℝ)⁻¹)) ^ (1-t) * (d * (A ^ r * B ^ s)) ^ t =
    (c ^ (1-t) * d ^ t) * (A ^ line r t * B ^ line s t) := by
  rw [← power_line ha hr ht,← power_line hb hs ht,
    Real.mul_rpow hc (by positivity),Real.mul_rpow hd (by positivity),
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)]
  ring

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ]

/-- Three lines for a pair of simple functions. Only finite sums depend
on the strip variable, with one term per value in the finite ranges. -/
lemma interpolate {p q u v c d t : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : t ∈ Icc (0:ℝ) 1)
    (hp' : line u⁻¹ t = p⁻¹) (hq' : line v⁻¹ t = q⁻¹)
    (h₀ : Good μ 2 2 c) (h₁ : Good μ u v d) :
    Good μ p q (c ^ (1-t) * d ^ t) := by
  intro n f g
  let F := fun z => turn f p u⁻¹ z
  let G := fun z => turn g q v⁻¹ z
  let H := fun z => pair μ (initial n) (F z) (G z)
  have hh : FlatStrip H :=
    flat_sum (initial n) (fun k z => ft μ (F z) k * ft μ (G z) (-k))
      (fun k => (ft_flat μ f p u⁻¹ k).mul (ft_flat μ g q v⁻¹ (-k)))
  let A := power μ p f
  let B := power μ q g
  have hl (z : ℂ) (hz : z.re = 0) :
      ‖H z‖ ≤ c * (A ^ (2:ℝ)⁻¹ * B ^ (2:ℝ)⁻¹) := by
    have h := h₀ n (F z) (G z)
    unfold F G at h
    rw [turn_size μ (s := u⁻¹) hp zero_lt_two f z (by simp [line,hz]),
      turn_size μ (s := v⁻¹) hq zero_lt_two g z (by simp [line,hz])] at h
    exact h
  have hr (z : ℂ) (hz : z.re = 1) :
      ‖H z‖ ≤ d * (A ^ u⁻¹ * B ^ v⁻¹) := by
    have h := h₁ n (F z) (G z)
    unfold F G at h
    rw [turn_size μ (s := u⁻¹) hp hu f z (by simp [line,hz]),
      turn_size μ (s := v⁻¹) hq hv g z (by simp [line,hz])] at h
    exact h
  have hb : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 1) := by
    obtain ⟨M,hM⟩ := hh.2
    refine ⟨M,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hM z hz
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' H (z := (t:ℂ)) ht
    hh.1.diffContOnCl hb hl hr
  rw [Complex.ofReal_re,product_line (power_nn μ p f) (power_nn μ q g) hc hd
    (inv_nonneg.mpr hu.le) (inv_nonneg.mpr hv.le) ht,hp',hq'] at h
  unfold H F G at h
  rw [turn_at hp hp',turn_at hq hq'] at h
  exact h
end Interp

namespace Interp
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma upper_good {p q : ℝ} (h : p.HolderConjugate q) (hp : 2 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ Good μ p q c := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt p (by norm_num : (1:ℝ) < 2)
  let u : ℝ := 2^(n+1)
  let v := Real.conjExponent u
  have hu : p < u := by unfold u; rw [pow_succ]; linarith
  have hu' := hp.trans_lt hu
  have hv : u.HolderConjugate v := Real.HolderConjugate.conjExponent (by linarith)
  let P : ℝ≥0∞ := 2^(n+1)
  have huP : P.toReal = u := by simp [P,u,ENNReal.toReal_pow]
  have htP : P ≠ ∞ := by unfold P; finiteness
  have : Fact (1 ≤ P) := ⟨one_le_pow₀ (by norm_num : (1:ℝ≥0∞) ≤ 2)⟩
  obtain ⟨d,hd,h₁⟩ := good_of_bound μ P htP (q := v) (by rw [huP]; exact hv)
    (endpoint_dyadic μ P n rfl)
  rw [huP] at h₁
  obtain ⟨c,hc,h₀⟩ := good_of_bound μ 2 (by norm_num) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) (endpoint_two μ)
  norm_num at h₀
  have ht₁ := inv_anti₀ (by norm_num : (0:ℝ) < 2) hp
  have ht₂ := inv_strictAnti₀ h.pos hu
  let t := ((2:ℝ)⁻¹-p⁻¹)/((2:ℝ)⁻¹-u⁻¹)
  have hx : 0 < (2:ℝ)⁻¹-u⁻¹ := sub_pos.mpr (ht₂.trans_le ht₁)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht₁) hx.le,(div_le_one hx).mpr (by linarith)⟩
  have hr : line u⁻¹ t = p⁻¹ := by
    unfold line
    have e : t * ((2:ℝ)⁻¹ - u⁻¹) = (2:ℝ)⁻¹ - p⁻¹ := div_mul_cancel₀ _ hx.ne'
    linarith
  have hs : line v⁻¹ t = q⁻¹ := by
    unfold line at hr ⊢
    rw [← hv.one_sub_inv,← h.one_sub_inv]
    linarith
  exact ⟨_,mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hd _),
    interpolate μ h.pos h.symm.pos hv.pos hv.symm.pos hc hd ht hr hs h₀ h₁⟩

lemma all_good {p q : ℝ} (h : p.HolderConjugate q) :
    ∃ c : ℝ, 0 ≤ c ∧ Good μ p q c := by
  rcases le_total 2 p with hp|hp
  · exact upper_good μ h hp
  have hq : 2 ≤ q := by
    by_contra! hl
    linarith [h.inv_add_inv_eq_one,inv_anti₀ h.pos hp,inv_strictAnti₀ h.symm.pos hl]
  obtain ⟨c,hc,h'⟩ := upper_good μ h.symm hq
  exact ⟨c,hc,flip μ h'⟩
end Interp

end Pel
end

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_313323
open scoped ENNReal ComplexConjugate Classical
namespace Pel

namespace Interp
section
variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

lemma simple_coeff (f : Lp.simpleFunc ℂ p μ) (k : Freq) :
    coeff μ p k f = ft μ (Lp.simpleFunc.toSimpleFunc f) k := by
  rw [coeff_integral]
  apply integral_congr_ae
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f] with x hx
  exact congrArg (X (-k) x * ·) hx.symm

omit [BorelSpace TorusOmega] [IsProbabilityMeasure μ] in
lemma simple_size (ht : p ≠ ∞) (f : Lp.simpleFunc ℂ p μ) :
    ‖(f : Lp ℂ p μ)‖ = size μ p.toReal (Lp.simpleFunc.toSimpleFunc f) := by
  rw [← size_lp μ p (Lp.simpleFunc.memLp f) ht]
  congr 1
  exact Lp.ext ((Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm.trans (MemLp.coeFn_toLp _).symm)

lemma extend_pair (hp : p ≠ ∞) (hq : q ≠ ∞) {c : ℝ} (hc : Good μ p.toReal q.toReal c)
    (n : ℕ) (f : Lp ℂ p μ) (g : Lp ℂ q μ) :
    ‖∑ k ∈ initial n, coeff μ p k f * coeff μ q (-k) g‖ ≤ c * (‖f‖ * ‖g‖) := by
  refine le_on_closure
    (f := fun x => ‖∑ k ∈ initial n, coeff μ p k x * coeff μ q (-k) g‖)
    (g := fun x => c * (‖x‖ * ‖g‖)) ?_ (by fun_prop) (by fun_prop)
    (Lp.simpleFunc.denseRange hp f)
  rintro _ ⟨u,rfl⟩
  refine le_on_closure
    (f := fun y => ‖∑ k ∈ initial n, coeff μ p k u * coeff μ q (-k) y‖)
    (g := fun y => c * (‖(u : Lp ℂ p μ)‖ * ‖y‖)) ?_ (by fun_prop) (by fun_prop)
    (Lp.simpleFunc.denseRange hq g)
  rintro _ ⟨v,rfl⟩
  simp only [simple_coeff,simple_size μ p hp,simple_size μ q hq]
  exact hc n _ _

lemma extend_raw (hp : p ≠ ∞) (hq : q ≠ ∞) {c : ℝ} (hc : Good μ p.toReal q.toReal c)
    (n : ℕ) {f g : Raw} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ‖pair μ (initial n) f g‖ ≤ c * (size μ p.toReal f * size μ q.toReal g) := by
  have h := extend_pair μ p q hp hq hc n (hf.toLp f) (hg.toLp g)
  simp only [ft_lp,size_lp μ p hf hp,size_lp μ q hg hq] at h
  exact h
end

def dual (r : ℝ) (x : ℂ) := conj x * (↑(‖x‖ ^ (r-2)) : ℂ)

lemma dual_norm {r : ℝ} (hr : 1 < r) (x : ℂ) : ‖dual r x‖ = ‖x‖ ^ (r-1) := by
  by_cases h : x = 0
  · simp [h,dual,Real.zero_rpow (sub_ne_zero.mpr hr.ne')]
  rw [dual,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),show r-1 = 1+(r-2) by ring,
    Real.rpow_add (norm_pos_iff.mpr h),Real.rpow_one]

lemma dual_mul {r : ℝ} (hr : 1 < r) (x : ℂ) :
    x * dual r x = (↑(‖x‖ ^ r) : ℂ) := by
  by_cases h : x = 0
  · simp [h,Real.zero_rpow (by linarith : r ≠ 0)]
  rw [dual,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_two,← Real.rpow_add (norm_pos_iff.mpr h)]
  ring_nf

variable [MeasurableSpace TorusOmega] [BorelSpace TorusOmega]
  (μ : Measure TorusOmega) [IsProbabilityMeasure μ]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

lemma dual_mem {r : ℝ} (hr : 1 < r) (f : Ct) : MemLp (fun x => dual r (f x)) q μ := by
  let g : Ct := ⟨fun x => (↑(‖f x‖ ^ (r-1)) : ℂ),Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const (sub_nonneg.mpr hr.le)).comp f.continuous.norm)⟩
  apply (cont_lp μ q g).congr_norm
  · apply Measurable.aestronglyMeasurable
    unfold dual
    fun_prop
  filter_upwards with x
  rw [dual_norm hr]
  change ‖(↑(‖f x‖ ^ (r-1)) : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Test against the norming function of the output polynomial to
recover a strong projection bound from the bilinear estimate. -/
lemma from_good (hp : p ≠ ∞) (hq : q ≠ ∞) (h : p.toReal.HolderConjugate q.toReal)
    {c : ℝ} (hc : 0 ≤ c) (ht : Good μ p.toReal q.toReal c) (n : ℕ)
    (f : Ct) :
    size μ p.toReal (tr (initial n) (ft μ f)) ≤ c * size μ p.toReal f := by
  let u := tr (initial n) (ft μ f)
  let g := fun x => dual p.toReal (u x)
  have hg : MemLp g q μ := dual_mem μ q h.lt u
  let A := power μ p.toReal u
  have ha : 0 ≤ A := power_nn μ _ _
  have e : pair μ (initial n) f g = (A:ℂ) := by
    rw [pairing μ _ _ _ (hg.integrable (Fact.out : 1 ≤ q))]
    change ∫ x, u x * dual p.toReal (u x) ∂μ = _
    simp_rw [dual_mul h.lt]
    exact integral_complex_ofReal
  have B : size μ q.toReal g = A ^ q.toReal⁻¹ := by
    unfold size power g A
    simp only [power,dual_norm h.lt,← Real.rpow_mul (norm_nonneg _),h.sub_one_mul_conj]
  have hh := extend_raw μ p q hp hq ht n (cont_lp μ p f) hg
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,B,← mul_assoc] at hh
  change A ^ p.toReal⁻¹ ≤ c * size μ p.toReal f
  rcases ha.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow h.inv_pos.ne']
    exact mul_nonneg hc (size_nn μ _ _)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz q.toReal⁻¹)
  rw [← Real.rpow_add hz,h.inv_add_inv_eq_one,Real.rpow_one]
  exact hh

variable [μ.IsHaarMeasure]

theorem all_bounds (hp : 1 < p) (ht : p ≠ ∞) : Bounded μ p (mask ∘ initial) := by
  have hr : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr hp
  have hv := Real.HolderConjugate.conjExponent hr
  let Q := ENNReal.ofReal (Real.conjExponent p.toReal)
  have hq : Q.toReal = Real.conjExponent p.toReal := ENNReal.toReal_ofReal hv.symm.pos.le
  have hqt : Q ≠ ∞ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ Q) := ⟨by
    apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).mp
    rw [ENNReal.toReal_one,hq]
    exact hv.symm.lt.le⟩
  have h : p.toReal.HolderConjugate Q.toReal := by rw [hq]; exact hv
  obtain ⟨c,hc,hg⟩ := all_good μ h
  refine ⟨c,hc,fun n s a => ?_⟩
  have H := from_good μ p Q ht hqt h hc hg n (tr s a)
  rw [size_tr μ p ht,size_tr μ p ht] at H
  have e : ft μ (tr s a) = fun k => coeff μ p k (poly μ p s a) := by
    funext k
    rw [coeff_integral]
    have he : poly μ p s a = ContinuousMap.toLp p μ ℂ (tr s a) := by
      simp [poly,wave,tr,map_sum]
    rw [he]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ (tr s a)] with x hx
    rw [hx]
  rw [e] at H
  change ‖mult μ p s a (mask (initial n))‖ ≤ _
  rw [← proj_poly]
  exact H

end Interp

end Pel

theorem OMA.solution : type_of% @OMA.S_mo_313323.main := by
  intro _ _ p _ hp ht _ μ _ _
  exact ⟨Pel.wave μ p ∘ Pel.order, Pel.basis_of_bound μ p ht (Pel.Interp.all_bounds μ p hp ht)⟩

end
