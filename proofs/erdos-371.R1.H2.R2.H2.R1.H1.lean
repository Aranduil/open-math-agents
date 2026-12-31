/-
Adapted from:
1. https://github.com/openai/math/tree/main/lean/OAI/NumberTheory/JointDickman (commit 0364b3e0)
2. https://github.com/AlexKontorovich/PrimeNumberTheoremAnd (commit c39a7511)
Both licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Credit: @GusEllerm
import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1

noncomputable section

section
open Filter Topology
namespace Asymptotics
variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']
theorem isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop
theorem isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
 (isLittleO_const_id_cocompact c).mono atTop_le_cocompact
theorem isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact
theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf
theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop
end Asymptotics
end

section
open Filter
open Topology
namespace Asymptotics
variable {α ι E F : Type*} {s : Set ι}
section Basic
variable [Norm E] [Norm F] {f : ι × α → E} {g : α → F} {l : Filter α}
theorem isBigO_of_isBigOUniformly (h : f =O[𝓟 s ×ˢ l] (g ∘ Prod.snd)) {i : ι}
    (hi : i ∈ s) : (fun x ↦ f (i, x)) =O[l] g := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨t, htl, ht⟩ := hC.exists_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp htl
  refine isBigO_iff.mpr ⟨C, Filter.eventually_iff_exists_mem.mpr ⟨v, hv, ?_⟩⟩
  exact fun y hy ↦ ht _ <| huv ⟨hu hi, hy⟩
theorem isBigO_rev_of_isBigOUniformly_rev (h : (g ∘ Prod.snd) =O[𝓟 s ×ˢ l] f) {i : ι}
    (hi : i ∈ s) : g =O[l] fun x ↦ f (i, x) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨t, htl, ht⟩ := hC.exists_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp htl
  refine isBigO_iff.mpr ⟨C, Filter.eventually_iff_exists_mem.mpr ⟨v, hv, ?_⟩⟩
  exact fun y hy ↦ ht (i, y) <| huv ⟨hu hi, hy⟩
theorem isTheta_of_isThetaUniformly (h : f =Θ[𝓟 s ×ˢ l] (g ∘ Prod.snd)) {i : ι}
    (hi : i ∈ s) : (fun x ↦ f (i, x)) =Θ[l] g :=
  ⟨isBigO_of_isBigOUniformly h.1 hi, isBigO_rev_of_isBigOUniformly_rev h.2 hi⟩
end Basic
section Order
variable [NormedAddCommGroup α] [LinearOrder α] [ProperSpace α] [NormedAddCommGroup F]
theorem isLittleO_const_fst_atBot [NoMinOrder α] [ClosedIicTopology α] (c : F) (ly : Filter E) :
    (fun (_ : α × E) ↦ c) =o[atBot ×ˢ ly] Prod.fst := by
  refine ly.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.fst) =o[atBot ×ˢ ly] (id ∘ Prod.fst)
  rewrite [← isLittleO_map, map_fst_prod]
  exact isLittleO_const_id_atBot2 c
theorem isLittleO_const_snd_atBot [NoMinOrder α] [ClosedIicTopology α] (c : F) (lx : Filter E) :
    (fun (_ : E × α) ↦ c) =o[lx ×ˢ atBot] Prod.snd := by
  refine lx.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.snd) =o[lx ×ˢ atBot] (id ∘ Prod.snd)
  rewrite [← isLittleO_map, map_snd_prod]
  exact isLittleO_const_id_atBot2 c
theorem isLittleO_const_fst_atTop [NoMaxOrder α] [ClosedIciTopology α] (c : F) (ly : Filter E) :
    (fun (_ : α × E) ↦ c) =o[atTop ×ˢ ly] Prod.fst := by
  refine ly.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.fst) =o[atTop ×ˢ ly] (id ∘ Prod.fst)
  rewrite [← isLittleO_map, map_fst_prod]
  exact isLittleO_const_id_atTop2 c
theorem isLittleO_const_snd_atTop [NoMaxOrder α] [ClosedIciTopology α] (c : F) (lx : Filter E) :
    (fun (_ : E × α) ↦ c) =o[lx ×ˢ atTop] Prod.snd := by
  refine lx.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.snd) =o[lx ×ˢ atTop] (id ∘ Prod.snd)
  rewrite [← isLittleO_map, map_snd_prod]
  exact isLittleO_const_id_atTop2 c
end Order
section ContinuousOn
variable [TopologicalSpace ι] {C : ι → E} {c : F}
section IsBigO
variable [SeminormedAddGroup E] [Norm F]
theorem _root_.ContinuousOn.const_isBigOWithUniformlyOn_isCompact
    (hf : ContinuousOn C s) (hs : IsCompact s) (hc : ‖c‖ ≠ 0) (l : Filter α) :
    IsBigOWith (sSup (norm '' (C '' s)) / ‖c‖) (𝓟 s ×ˢ l)
    (fun (i, _x) ↦ C i) fun _ => c := by
  refine isBigOWith_iff.mpr <| eventually_of_mem ?_ (fun x hx ↦ ?_) (U := s ×ˢ Set.univ)
  · exact prod_mem_prod (mem_principal_self s) univ_mem
  · rw [div_mul_cancel₀ _ hc]
    replace hs := hs.image_of_continuousOn hf |>.image continuous_norm
    have h_sSup := hs.isLUB_sSup <| Set.image_nonempty.mpr <| Set.image_nonempty.mpr ⟨x.1, hx.1⟩
    exact h_sSup.1 <| Set.mem_image_of_mem _ <| Set.mem_image_of_mem _ hx.1
theorem _root_.ContinuousOn.const_isBigOUniformlyOn_isCompact
    (hf : ContinuousOn C s) (hs : IsCompact s) (hc : ‖c‖ ≠ 0) (l : Filter α) :
    (fun (i, _x) ↦ C i) =O[𝓟 s ×ˢ l] fun _ => c :=
  (hf.const_isBigOWithUniformlyOn_isCompact hs hc l).isBigO
end IsBigO
section IsTheta
variable [NormedAddGroup E] [SeminormedAddGroup F]
theorem _root_.ContinuousOn.const_isBigOWithUniformlyOn_isCompact_rev
    (hf : ContinuousOn C s) (hs : IsCompact s) (hC : ∀ i ∈ s, C i ≠ 0) (l : Filter α) :
    IsBigOWith (‖c‖ / sInf (norm '' (C '' s))) (𝓟 s ×ˢ l)
    (fun _ => c) fun (i, _x) ↦ C i := by
  refine isBigOWith_iff.mpr <| eventually_of_mem ?_ (fun x hx ↦ ?_) (U := s ×ˢ Set.univ)
  · exact prod_mem_prod (mem_principal_self s) univ_mem
  · rewrite [mul_comm_div]
    replace hs := hs.image_of_continuousOn hf |>.image continuous_norm
    have h_sInf := hs.isGLB_sInf <| Set.image_nonempty.mpr <| Set.image_nonempty.mpr ⟨x.1, hx.1⟩
    refine le_mul_of_one_le_right (norm_nonneg c) <| (one_le_div ?_).mpr <|
      h_sInf.1 <| Set.mem_image_of_mem _ <| Set.mem_image_of_mem _ hx.1
    obtain ⟨_, ⟨x, hx, hCx⟩, hnormCx⟩ := hs.sInf_mem h_sInf.nonempty
    rewrite [← hnormCx, ← hCx]
    exact (norm_ne_zero_iff.mpr (hC x hx)).symm.lt_of_le (norm_nonneg _)
theorem _root_.ContinuousOn.const_isBigOUniformlyOn_isCompact_rev
    (hf : ContinuousOn C s) (hs : IsCompact s) (hC : ∀ i ∈ s, C i ≠ 0) (l : Filter α) :
    (fun _ => c) =O[𝓟 s ×ˢ l] (fun (i, _x) ↦ C i) :=
  (hf.const_isBigOWithUniformlyOn_isCompact_rev hs hC l).isBigO
theorem _root_.ContinuousOn.const_isThetaUniformlyOn_isCompact (hf : ContinuousOn C s)
    (hs : IsCompact s) (hc : ‖c‖ ≠ 0) (hC : ∀ i ∈ s, C i ≠ 0) (l : Filter α) :
    (fun (i, _x) ↦ C i) =Θ[𝓟 s ×ˢ l] fun _ => c :=
  ⟨hf.const_isBigOUniformlyOn_isCompact hs hc l,
    hf.const_isBigOUniformlyOn_isCompact_rev hs hC l⟩
end IsTheta
end ContinuousOn
end Asymptotics
end

section
open Filter Real
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end

section
namespace Complex
lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x
lemma deriv_ofReal (x : ℝ) : deriv ofReal x = 1 :=
  (hasDerivAt_ofReal x).deriv
lemma differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt
end Complex
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv
lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal
lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt
lemma Differentiable.ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]
lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂
lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff
lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]
end

section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) ((RCLike.continuous_ofReal (K := 𝕜)).comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end
end

section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
namespace Rectangle
lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]
lemma symm_re : Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]
end Rectangle
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
def Square (p : ℂ) (c : ℝ) : Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)
lemma Square_apply (p : ℂ) (cpos : c > 0) :
    Square p c = Icc (-c + p.re) (c + p.re) ×ℂ Icc (-c + p.im) (c + p.im) := by
  rw [Square, Rectangle, uIcc_of_le (by simp; linarith), uIcc_of_le (by simp; linarith)]
  simp
@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl
@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl
lemma segment_reProdIm_segment_eq_convexHull (z w : ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto
lemma rectangle_in_convex {U : Set ℂ} (U_convex : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hzw : (z.re + w.im * I) ∈ U) (hwz : (w.re + z.im * I) ∈ U) :
    Rectangle z w ⊆ U := by
  rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex
lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc
lemma square_neg (p : ℂ) (c : ℝ) : Square p (-c) = Square p c := by
  simpa [Square] using! Rectangle.symm
theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)
theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)
lemma left_mem_rect (z w : ℂ) : z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩
lemma right_mem_rect (z w : ℂ) : w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩
lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)
lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (x₀_le_x₁ : x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith
lemma RectSubRect' {z₀ z₁ z₂ z₃ : ℂ} (x₀_le_x₁ : z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃
lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma rectangle_disjoint_singleton {z w p : ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)
lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by apply RectSubRect' <;> tauto, rectangle_disjoint_singleton hp⟩
lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by apply RectSubRect' <;> tauto),
    rectangleBorder_disjoint_singleton hp⟩
lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩
lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩
lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩
lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩
lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma mapsTo_rectangle_left_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
lemma mapsTo_rectangle_right_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
lemma mapsTo_rectangle_left_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
lemma mapsTo_rectangle_right_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
theorem Complex.nhds_hasBasis_square (p : ℂ) : (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _
lemma square_mem_nhds (p : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos
lemma square_subset_square {p : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith
lemma SmallSquareInRectangle {z w p : ℂ} (pInRectInterior : Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε
end

section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y
noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂
lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _
lemma VIntegral_symm :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, integral_symm y₁ y₂, smul_neg, neg_neg]
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w
noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))
noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))
noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ
lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]
lemma DiffVertRect_eq_UpperLowerUs {σ σ' T : ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩
theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]
theorem rectangleIntegral_symm (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]
theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel
def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)
theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable
lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁ : ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₀ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₀ * I) := by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₁ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₁ * I) := by
    simpa [add_comm] using h₂
  rw [← h₁', ← h₂']
  have hcomm₁ :
      ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₀ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₁ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁, hcomm₂]
  abel
lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁ : ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁ : ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module
lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p : ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  rw [h₁, h₃, h₅, h₇, h₂, h₄, h₆, h₈]; abel
lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p : ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo
lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w = RectangleIntegral' f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral', h]
theorem ResidueTheoremAtOrigin_aux1c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem ResidueTheoremAtOrigin_aux1c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem ResidueTheoremAtOrigin_aux2c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem ResidueTheoremAtOrigin_aux2c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (-1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]
theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf
theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]
lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]
lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]
lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]
lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf
theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]
lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]
lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior
lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)
theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z
lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)
noncomputable def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ :=
  ∑' z : S, residue f z
lemma residue_eq_of_tendsto {f : ℂ → ℂ} {p c : ℂ}
    (h : Filter.Tendsto (fun z ↦ (z - p) * f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p = c := by
  unfold residue
  exact h.limUnder_eq
lemma residue_analyticAt_eq_zero {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    residue f p = 0 := by
  apply residue_eq_of_tendsto
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - p) (nhdsWithin p {p}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf' : Filter.Tendsto f (nhdsWithin p {p}ᶜ) (nhds (f p)) :=
    hf.continuousAt.continuousWithinAt.tendsto
  simpa using hsub.mul hf'
lemma simplePole_sub_residue_isBigO_one {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hord : meromorphicOrderAt f p = (-1 : ℤ)) :
    (f - (fun z ↦ residue f p / (z - p))) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres : residue f p = g p :=
    residue_eq_of_tendsto (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p) * f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
        simp [hz, sub_ne_zero.mpr hz_ne]).symm)
  have hdslope : (fun z ↦ (z - p)⁻¹ * (g z - g p)) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g p) p :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig : dslope g p =O[nhds p] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne : dslope g p =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) :=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
  simp [hz, hres, div_eq_mul_inv, sub_eq_add_neg]; ring
private lemma intervalIntegral_congr_ae_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    {a b : ℝ} {p : ℝ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst p (nhds x))
    (hp_maps : Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b, f (p x) = ∫ x in a..b, g (p x) := by
  refine intervalIntegral.integral_congr_ae_restrict (μ := volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (p x) = g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hp_maps hx) heq))
private lemma meromorphicOrderAt_eq_neg_one_of_simplePole
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg : n < 0 := by exact_mod_cast hpneg
  have hn1 : n = -1 := by omega
  simp [hn1]
private lemma residue_toMeromorphicNFOn_eq_residue
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_mero : MeromorphicOn f U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p = residue f p := by
  have hmero : MeromorphicAt f p := hf_mero p hpU
  have h_exists : ∃ c, Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds c) := by
    have hmul_mero : MeromorphicAt (fun z : ℂ ↦ (z - p) * f z) p :=
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z - p) * f z) p := by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p) * f) p
      rw [meromorphicOrderAt_mul (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        meromorphicOrderAt_eq_neg_one_of_simplePole hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto : Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)) := by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p) * toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p) * f z) := by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact residue_eq_of_tendsto
    (h_tendsto.congr' h_eq.symm)
private lemma horizontalPath_not_eventuallyConst (h : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)
lemma verticalPath_not_eventuallyConst (r : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)
private lemma HIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {a b c : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps
private lemma VIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {c a b : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]
private lemma principalPart_meromorphicOn {R : Set ℂ} {polesFin : Finset ℂ} {c : ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin, c p / (s - p)) R := by
  intro x _
  refine MeromorphicAt.fun_sum (G := fun p s ↦ c p / (s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))
private lemma sub_principalPart_analyticAt_of_not_mem_poles
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {x : ℂ}
    (h_nf : MeromorphicNFAt f x)
    (hxnp : x ∉ polesFin)
    (hxneg : 0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
  have h_f_analytic : AnalyticAt ℂ f x :=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic : AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp : x ≠ p := by
      intro heq
      subst heq
      exact hxnp hp
    have : AnalyticAt ℂ (fun z : ℂ ↦ residue f p / (z - p)) x := by
      fun_prop (disch := exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic
private lemma meromorphicOrderAt_sub_principalPart_nonneg
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {p : ℂ}
    (hpFin : p ∈ polesFin)
    (h_mero : MeromorphicAt f p)
    (h_ord : meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) p := by
  have hcore : (f - fun z ↦ residue f p / (z - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    exact simplePole_sub_residue_isBigO_one h_mero h_ord
  let rest : ℂ → ℂ := fun z ↦ ∑ q ∈ polesFin.erase p, residue f q / (z - q)
  have hrest_cont : ContinuousAt rest p := by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont : ContinuousAt (fun z : ℂ ↦ residue f q / (z - q)) p := by
      fun_prop (disch := exact hpq)
    exact h_cont
  have hrest : rest =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have hbig : rest =O[nhds p] (1 : ℂ → ℂ) :=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have htmp : (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) :=
      hcore.sub hrest
    have hdecomp : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =
        (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) := by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s := polesFin) (f := fun q ↦ residue f q / (z - q)) hpFin]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    simpa [hdecomp, rest] using htmp
  by_contra hneg
  have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le
private lemma holoPart_holomorphicOn {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w))
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    HolomorphicOn (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) (Rectangle z w) := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart := toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero : MeromorphicOn fNF R := by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
  have h_principalPart_mero : MeromorphicOn principalPart R := principalPart_meromorphicOn
  have h_raw_mero : MeromorphicOn (fNF - principalPart) R := h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg : 0 ≤ meromorphicOrderAt (fNF - principalPart) x := by
    by_cases hxp : x ∈ poles
    · have hpFin : x ∈ polesFin := by simpa [polesFin, poles] using hxp
      have hord : meromorphicOrderAt f x = (-1 : ℤ) :=
        meromorphicOrderAt_eq_neg_one_of_simplePole hxp.1 f_simple_poles hxp.2
      have hordNF : meromorphicOrderAt fNF x = (-1 : ℤ) := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hxp.1)]
        exact hord
      exact meromorphicOrderAt_sub_principalPart_nonneg hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp : x ∉ polesFin := by
        intro h
        exact hxp (by simpa [polesFin, poles] using h)
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF x := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx, hxneg⟩
      have h_fNF_nf : MeromorphicNFAt fNF x := by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hx)
      exact (sub_principalPart_analyticAt_of_not_mem_poles h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf : MeromorphicNFAt holoPart x := by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f := fNF - principalPart) (U := R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x := by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f := fNF - principalPart) (U := R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt
private lemma principalPart_borderIntegrable {f : ℂ → ℂ} {z w : ℂ}
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin, poles] using hp : p ∈ poles).2) (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ residue fNF p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt
private lemma rectangle_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩
private lemma sum_div_rectangleBorderIntegrable {z w : ℂ} {S : Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt
private lemma rectangleIntegral'_sum_div_sub {z w : ℂ} (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S → RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectangleBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rectangle_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w =
          ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border :
          RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w :=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
            (fun s ↦ c a / (s - a)) +
              (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      have h_add_primed :
          RectangleIntegral' ((fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p))) z w =
            RectangleIntegral' (fun s ↦ c a / (s - a)) z w +
              RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
        unfold RectangleIntegral'
        rw [RectangleBorderIntegrable.add hterm_border (h_partial_border S' hSsub), smul_add]
      rw [hfun, h_add_primed, h_term_integral haFin, ih hSsub, Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)
private lemma toMeromorphicNFOn_add_integral {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w =
      RectangleIntegral' (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) z w +
      RectangleIntegral' (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border : RectangleBorderIntegrable holoPart z w :=
    (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart + principalPart) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ R := rectangleBorder_subset_rectangle z w hs
    have hsnp : s ∉ poles := fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic : AnalyticAt ℂ (fNF - principalPart) s := by
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF s := by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR, hsneg⟩
      exact sub_principalPart_analyticAt_of_not_mem_poles
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hsR)
        (fun h => hsnp (by simpa [polesFin, poles] using h))
        h_fNF_nonneg
    have hs_eq : holoPart s = (fNF - principalPart) s := by
      rw [show holoPart = toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero : MeromorphicOn fNF R := by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
      have hf_sub_mero : MeromorphicOn (fNF - principalPart) R :=
        h_fNF_mero.sub principalPart_meromorphicOn
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f := fNF - principalPart) (U := R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s = (fNF - principalPart) s + principalPart s := by simp
      _ = holoPart s + principalPart s := by rw [← hs_eq]
  rw [RectangleIntegral'_congr h_fNF_eq, RectangleIntegral',
    RectangleBorderIntegrable.add h_holoPart_border
      (principalPart_borderIntegrable f_no_poles_boundary f_poles_finite), smul_add]
lemma RectangleIntegral'_eq_sumResiduesIn {f : ℂ → ℂ} {z w : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' f z w = sumResiduesIn f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}) := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr : sumResiduesIn f poles = sumResiduesIn fNF poles := by
    rw [sumResiduesIn, sumResiduesIn]
    apply tsum_congr
    intro p
    exact (residue_toMeromorphicNFOn_eq_residue p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral : RectangleIntegral' principalPart z w = sumResiduesIn fNF poles := by
    have h_sum : RectangleIntegral' principalPart z w = ∑ p ∈ polesFin, residue fNF p := by
      apply rectangleIntegral'_sum_div_sub zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin, poles, R] at hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles : poles = ↑polesFin := by
      dsimp [poles, polesFin, R]
      exact f_poles_finite.coe_toFinset.symm
    rw [sumResiduesIn, h_eq_poles,
      tsum_fintype (f := fun p : (polesFin : Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    RectangleIntegral' f z w = RectangleIntegral' fNF z w := rectangleIntegral'_toMeromorphicNFOn_eq f_mero
    _ = RectangleIntegral' holoPart z w + RectangleIntegral' principalPart z w :=
      toMeromorphicNFOn_add_integral f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _ = 0 + sumResiduesIn fNF poles := by
      rw [h_principalPart_integral]
      rw [RectangleIntegral',
        (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _ = sumResiduesIn fNF poles := by simp
    _ = sumResiduesIn f poles := h_residue_congr.symm
lemma residue_eq_zero_of_not_pole_of_meromorphicAt {F : ℂ → ℂ} {s : ℂ}
    (hs_mero : MeromorphicAt F s) (hs_not_pole : 0 ≤ meromorphicOrderAt F s) :
    residue F s = 0 := by
  apply residue_eq_of_tendsto
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs_mero hs_not_pole
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - s) (nhdsWithin s {s}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc
lemma sumResiduesIn_inter_eq_of_set_eq {F : ℂ → ℂ} {Rn S2 P : Set ℂ}
    (h_set_eq : Rn ∩ P = S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2, s ∉ P → residue F s = 0) :
    sumResiduesIn F (Rn ∩ P) = sumResiduesIn F S2 := by
  rw [sumResiduesIn, sumResiduesIn, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2 : s ∈ S2
  · by_cases hs_pole : s ∈ P
    · have hs_rect_pole : s ∈ Rn ∩ P := h_set_eq.symm ▸ ⟨hs_S2, hs_pole⟩
      simp [hs_S2, hs_rect_pole]
    · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_pole hs.2
      have hres0 : residue F s = 0 := h_residue_zero s hs_S2 hs_pole
      simp [hs_S2, hs_not_rect_pole, hres0]
  · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2, hs_not_rect_pole]
end

section
open Asymptotics Complex ComplexConjugate Topology Filter Real MeasureTheory Set
open scoped Interval
lemma zeroTendstoDiff (L₁ L₂ : ℂ) (f : ℝ → ℂ) (h : ∀ᶠ T in atTop, f T = 0)
    (h' : Tendsto f atTop (𝓝 (L₂ - L₁))) : L₁ = L₂ := by
  rw [← zero_add L₁, ← @eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (EventuallyEq.tendsto h) h'
lemma RectangleIntegral_tendsTo_VerticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I
lemma verticalIntegral_eq_verticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hf : HolomorphicOn f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  refine zeroTendstoDiff _ _ _ (univ_mem' fun _ ↦ ?_)
    (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1, trivial⟩)
lemma verticalIntegral_sub_verticalIntegral_eq_squareIntegral
    {σ σ' : ℝ} {f : ℂ → ℂ} {p : ℂ} (hσ : σ < p.re ∧ p.re < σ')
    (hf : HolomorphicOn f (Icc σ σ' ×ℂ univ \ {p}))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop :
      Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0, VerticalIntegral f σ' - VerticalIntegral f σ =
    RectangleIntegral f (-c - c * I + p) (c + c * I + p) := by
  have : Icc σ σ' ×ℂ univ ∈ 𝓝 p := by
    rw [← mem_interior_iff_mem_nhds, Complex.interior_reProdIm, interior_Icc, interior_univ]
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> linarith
  obtain ⟨c', hc'0, hc'⟩ := ((nhds_hasBasis_square p).1 _).mp this
  filter_upwards [Ioo_mem_nhdsGT hc'0] with c ⟨hc0, hcc'⟩
  have hsub : Square p c ⊆ Icc σ σ' ×ℂ univ := (square_subset_square hc0 hcc'.le).trans hc'
  apply tendsto_nhds_unique (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
  apply Filter.EventuallyEq.tendsto
  filter_upwards [Filter.Ioi_mem_atTop ((c - p.im) ⊔ (c + p.im))] with y hy
  have : c - p.im < y ∧ c + p.im < y := sup_lt_iff.mp hy
  have : c + σ ≤ p.re := by simpa using (hsub ⟨left_mem_uIcc, left_mem_uIcc⟩).1.1
  have : c + p.re ≤ σ' := by simpa using (hsub ⟨right_mem_uIcc, right_mem_uIcc⟩).1.2
  apply RectanglePullToNhdOfPole'
  · simpa using ⟨by linarith, by linarith, by linarith⟩
  · exact square_mem_nhds p (ne_of_gt hc0)
  · apply RectSubRect' <;> simpa using by linarith
  · refine hf.mono (Set.sdiff_subset_sdiff ?_ subset_rfl)
    simpa [Rectangle, uIcc_of_lt (hσ.1.trans hσ.2)] using! fun x ⟨hx, _⟩ ↦ ⟨hx, trivial⟩
theorem tendsto_truncated_vertical_shift_with_simple_pole
    {σ σ' : ℝ} {f : ℂ → ℂ} {p A : ℂ} (hσ : σ < p.re ∧ p.re < σ')
    (hf : HolomorphicOn f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • VIntegral f σ (-T) T)
      atTop (𝓝 (VerticalIntegral' f σ' - A)) := by
  have hrect : ∀ᶠ T : ℝ in atTop,
      RectangleIntegral' f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) = A := by
    filter_upwards [eventually_gt_atTop (|p.im| + 1)] with T hT
    have hTabs : |p.im| < T := by linarith
    have hTpos : 0 < T := lt_of_le_of_lt (abs_nonneg p.im) hTabs
    refine ResidueTheoremOnRectangleWithSimplePole' ?_ ?_ ?_ ?_ hpole
    · simp [le_of_lt (hσ.1.trans hσ.2)]
    · simp only [sub_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
        zero_add, zero_sub, add_im]
      linarith
    · rw [rectangle_mem_nhds_iff]
      simp only [mem_reProdIm, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add,
        zero_sub, add_im]
      constructor
      · rw [uIoo_of_lt (hσ.1.trans hσ.2)]
        exact ⟨hσ.1, hσ.2⟩
      · rw [uIoo_of_lt (by linarith)]
        exact abs_lt.mp hTabs
    · refine hf.mono (sdiff_subset_sdiff ?_ subset_rfl)
      intro z hz
      rw [Rectangle] at hz
      simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, sub_zero, add_re, add_zero, uIcc_of_le (le_of_lt (hσ.1.trans hσ.2)),
        mem_reProdIm] at hz
      exact ⟨hz.1, trivial⟩
  have hleft_eq : ∀ᶠ T : ℝ in atTop,
      (1 / (2 * π * I) : ℂ) • VIntegral f σ (-T) T =
        (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T) -
          (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T +
          (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T - A := by
    filter_upwards [hrect] with T hT
    have hT' : (1 / (2 * π * I) : ℂ) •
        RectangleIntegral f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) = A := by
      simpa [RectangleIntegral'] using hT
    calc
      (1 / (2 * π * I) : ℂ) • VIntegral f σ (-T) T
          = (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T) -
              (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T +
              (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T -
              (1 / (2 * π * I) : ℂ) •
                RectangleIntegral f ((σ : ℂ) - I * (T : ℂ)) ((σ' : ℂ) + I * (T : ℂ)) := by
            simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
              ofReal_im, mul_zero, sub_self, sub_zero, sub_im, mul_im, one_mul, zero_add,
              zero_sub, add_re, add_zero, add_im]
            module
      _ = (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T) -
              (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T +
              (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T - A := by
            rw [hT']
  have hbotT :
      Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' (-T))
        atTop (𝓝 0) := by
    simpa [HIntegral] using
      (hbot.comp tendsto_neg_atTop_atBot).const_smul (1 / (2 * π * I) : ℂ)
  have htopT :
      Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • HIntegral f σ σ' T)
        atTop (𝓝 0) := by
    simpa [HIntegral] using htop.const_smul (1 / (2 * π * I) : ℂ)
  have hrightT :
      Tendsto (fun T : ℝ ↦ (1 / (2 * π * I) : ℂ) • VIntegral f σ' (-T) T)
        atTop (𝓝 (VerticalIntegral' f σ')) := by
    simpa [VIntegral, VerticalIntegral', VerticalIntegral] using
      ((intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul
        I).const_smul (1 / (2 * π * I) : ℂ)
  have hA : Tendsto (fun _ : ℝ => A) atTop (𝓝 A) := tendsto_const_nhds
  have hsum := ((hbotT.sub htopT).add hrightT).sub hA
  have hleft_eq_symm := hleft_eq.mono (fun _ hT => hT.symm)
  simpa [sub_eq_add_neg, add_assoc] using (hsum.congr' hleft_eq_symm)
theorem tendsto_truncated_vertical_shift_with_simple_pole_Ioo
    {σ σ' : ℝ} {f : ℂ → ℂ} {p A : ℂ} (hσ : σ < p.re ∧ p.re < σ')
    (hf : HolomorphicOn f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) * ∫ t in Set.Ioo (-T) T,
        f (σ + t * I)) atTop (𝓝 (VerticalIntegral' f σ' - A)) := by
  have hbase := tendsto_truncated_vertical_shift_with_simple_pole hσ hf hpole hbot htop hright
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [VIntegral]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp only [smul_eq_mul]
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
lemma RectangleIntegral_tendsTo_UpperU {σ σ' T : ℝ} {f : ℂ → ℂ}
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (U : ℝ) ↦ RectangleIntegral f (σ + I * T) (σ' + I * U)) atTop
      (𝓝 (UpperUIntegral f σ σ' T)) := by
  have h_re  (s : ℝ) (t : ℝ) : (s  + I * t).re = s  := by simp
  have h_im  (s : ℝ) (t : ℝ) : (s  + I * t).im = t  := by simp
  have hbot : Tendsto (fun (_ : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + T * I)) atTop
      (𝓝 <| ∫ (x : ℝ) in σ..σ', f (x + T * I)) := by exact tendsto_const_nhds
  have hvert (s : ℝ) (int : Integrable (fun (y : ℝ) ↦ f (s + y * I))) :
      Tendsto (fun (U : ℝ) ↦ I * ∫ (y : ℝ) in T..U, f (s + y * I)) atTop
        (𝓝 <| I * ∫ (y : ℝ) in Ioi T, f (s + y * I)) := by
    exact (intervalIntegral_tendsto_integral_Ioi T int.restrict tendsto_id).const_smul I
  have := ((hbot.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  simpa only [RectangleIntegral, UpperUIntegral, h_re, h_im, sub_zero,
    ← integral_Ici_eq_integral_Ioi]
lemma RectangleIntegral_tendsTo_LowerU {σ σ' T : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (U : ℝ) ↦ RectangleIntegral f (σ - I * U) (σ' - I * T)) atTop
      (𝓝 (- LowerUIntegral f σ σ' T)) := by
  have h_re  (s : ℝ) (t : ℝ) : (s  - I * t).re = s  := by simp
  have h_im  (s : ℝ) (t : ℝ) : (s  - I * t).im = -t  := by simp
  have hbot' :
      Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x - y * I)) atTop (𝓝 0) := by
    convert (hbot.comp tendsto_neg_atTop_atBot) using 1
    ext; simp only [Function.comp_apply, ofReal_neg, neg_mul]; rfl
  have htop : Tendsto (fun (_ : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x - T * I)) atTop
      (𝓝 <| ∫ (x : ℝ) in σ..σ', f (x - T * I)) := tendsto_const_nhds
  have hvert (s : ℝ) (int : Integrable (fun (y : ℝ) ↦ f (s + y * I))) :
      Tendsto (fun (U : ℝ) ↦ I * ∫ (y : ℝ) in -U..-T, f (s + y * I)) atTop
        (𝓝 <| I * ∫ (y : ℝ) in Iic (-T), f (s + y * I)) := by
    have := (intervalIntegral_tendsto_integral_Iic (-T) int.restrict tendsto_id).const_smul I
    convert! (this.comp tendsto_neg_atTop_atBot) using 1
  have := ((hbot'.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  rw [zero_sub] at this
  simp_rw [RectangleIntegral, LowerUIntegral, HIntegral, VIntegral, h_re, h_im, ofReal_neg, neg_mul,
    neg_add_rev, neg_sub]
  have final :
      (((-∫ (x : ℝ) in σ..σ', f (↑x - ↑T * I)) +
          I * ∫ (y : ℝ) in Iic (-T), f (↑σ' + ↑y * I)) -
          I * ∫ (y : ℝ) in Iic (-T), f (↑σ + ↑y * I)) =
      (-(I * ∫ (y : ℝ) in Iic (-T), f (↑σ + ↑y * I)) +
        ((I * ∫ (y : ℝ) in Iic (-T), f (↑σ' + ↑y * I)) -
          ∫ (x : ℝ) in σ..σ', f (↑x - ↑T * I))) := by
    ring_nf
    congr
    ext
    ring_nf
  exact final ▸ this
lemma limitOfConstant {a : ℝ → ℂ} {σ : ℝ} (σpos : 0 < σ)
    (ha : ∀ (σ' : ℝ) (σ'' : ℝ) (_ : 0 < σ') (_ : 0 < σ''), a σ' = a σ'')
    (ha' : Tendsto a atTop (𝓝 0)) : a σ = 0 := by
  have := eventuallyEq_of_mem (mem_atTop σ) fun σ' h ↦ ha σ' σ (σpos.trans_le h) σpos
  exact tendsto_const_nhds_iff.mp (ha'.congr' this)
lemma limitOfConstantLeft {a : ℝ → ℂ} {σ : ℝ} (σlt : σ ≤ -3 / 2)
    (ha : ∀ (σ' : ℝ) (σ'' : ℝ) (_ : σ' ≤ -3 / 2) (_ : σ'' ≤ -3 / 2), a σ' = a σ'')
    (ha' : Tendsto a atBot (𝓝 0)) : a σ = 0 := by
  have := eventuallyEq_of_mem (mem_atBot (-3/2)) fun σ' h ↦ ha σ' σ h σlt
  exact tendsto_const_nhds_iff.mp (ha'.congr' this)
lemma tendsto_rpow_atTop_nhds_zero_of_norm_lt_one {x : ℝ} (xpos : 0 < x) (x_lt_one : x < 1)
    (C : ℝ) :
    Tendsto (fun (σ : ℝ) ↦ x ^ σ * C) atTop (𝓝 0) := by
  have := Tendsto.mul_const C (tendsto_rpow_atTop_of_base_lt_one x (by linarith) x_lt_one)
  simpa only [rpow_eq_pow, zero_mul] using this
lemma tendsto_rpow_atTop_nhds_zero_of_norm_gt_one {x : ℝ} (x_gt_one : 1 < x) (C : ℝ) :
    Tendsto (fun (σ : ℝ) ↦ x ^ σ * C) atBot (𝓝 0) := by
  have := (zero_lt_one.trans x_gt_one)
  have h := tendsto_rpow_atTop_nhds_zero_of_norm_lt_one (inv_pos.mpr this)
    (inv_lt_one_of_one_lt₀ x_gt_one) C
  convert (h.comp tendsto_neg_atBot_atTop) using 1
  ext; simp only [this.le, inv_rpow, Function.comp_apply, rpow_neg, inv_inv]
lemma Complex.cpow_eq_exp_log_ofReal (x : ℝ) (hx : 0 < x) (y : ℂ) :
    (x : ℂ) ^ y = Complex.exp (Real.log x * y) := by
  simp [← Complex.cpow_eq_pow, Complex.cpow, hx.ne.symm, ← Complex.ofReal_log hx.le]
lemma Complex.cpow_neg_eq_inv_pow_ofReal_pos {a : ℝ} (ha : 0 < a) (r : ℂ) :
    (a : ℂ) ^ (-r) = (a⁻¹ : ℂ) ^ r := by
  rw [cpow_neg, ← Complex.inv_cpow]
  exact slitPlane_arg_ne_pi (Or.inl ha)
namespace Perron
variable {x σ σ' σ'' T : ℝ}
noncomputable abbrev f (x : ℝ) := fun (s : ℂ) ↦ x ^ s / (s * (s + 1))
lemma f_mul_eq_f {x t : ℝ} (tpos : 0 < t) (xpos : 0 < x) (s : ℂ) :
    f t s * (x : ℂ) ^ (-s) = f (t / x) s := by
  by_cases s_eq_zero : s = 0
  · simp [f, s_eq_zero]
  by_cases s_eq_neg_one : s = -1
  · simp [f, s_eq_neg_one]
  field_simp [f, s_eq_zero,
    show s + 1 ≠ 0 from fun hs ↦ add_eq_zero_iff_eq_neg.mp hs |> s_eq_neg_one]
  convert (Complex.mul_cpow_ofReal_nonneg tpos.le (inv_pos.mpr xpos).le s).symm using 2
  · convert Complex.cpow_neg_eq_inv_pow_ofReal_pos xpos s
    exact ofReal_inv x
  · norm_cast
lemma isHolomorphicOn (xpos : 0 < x) : HolomorphicOn (f x) {0, -1}ᶜ := by
  unfold f
  simp_rw [Complex.cpow_def_of_ne_zero <| ofReal_ne_zero.mpr <| ne_of_gt xpos]
  apply DifferentiableOn.div
    <| DifferentiableOn.cexp <| DifferentiableOn.const_mul differentiableOn_id _
  · exact DifferentiableOn.mul differentiableOn_id
      <| DifferentiableOn.add_const _ differentiableOn_id
  · intro x hx
    obtain ⟨h0, h1⟩ := not_or.mp hx
    exact mul_ne_zero h0 <| add_ne_add_left 1 |>.mpr h1 |>.trans_eq (neg_add_cancel 1)
lemma integral_one_div_const_add_sq_pos (c : ℝ) (hc : 0 < c) :
    0 < ∫ (t : ℝ), 1 / (c + t ^ 2) := by
  have hfun_eq (t : ℝ) : 1 / (c + t ^ 2) = c⁻¹ * (1 + (c.sqrt⁻¹ * t) ^ 2)⁻¹ := by
    field_simp [hc.ne.symm]
    simp [hc.le]
    ring
  simp_rw [hfun_eq, integral_const_mul,
    Measure.integral_comp_mul_left (fun t ↦ (1 + t ^ 2)⁻¹) (a:=c.sqrt⁻¹)]
  simp [abs_eq_self.mpr <| Real.sqrt_nonneg c,
    mul_pos (inv_pos.mpr hc) <| mul_pos (sqrt_pos.mpr hc) Real.pi_pos]
lemma Integrable.one_div_const_add_sq (c : ℝ) (hc : 0 < c) :
    Integrable fun (t : ℝ) ↦ 1 / (c + t ^ 2) :=
  .of_integral_ne_zero (integral_one_div_const_add_sq_pos c hc).ne'
lemma integralPosAux'_of_le (c₁ c₂ : ℝ) (c₁_pos : 0 < c₁) (hle : c₁ ≤ c₂) :
    0 < ∫ (t : ℝ), 1 / ((c₁ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt) := by
  have c₂_pos : 0 < c₂ := by linarith
  have hlower (t : ℝ) :
      1 / (c₂ + t ^ 2) ≤ 1 / ((c₁ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt) := by
    gcongr
    calc
      _ ≤ (c₂ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt := by gcongr
      _ ≤ c₂ + t ^ 2 := by rw [← Real.sqrt_mul, sqrt_mul_self] <;> positivity
  have hupper (t : ℝ) :
      1 / ((c₁ + t ^ 2).sqrt * (c₂ + t ^ 2).sqrt) ≤ 1 / (c₁ + t ^ 2) := by
      gcongr
      calc
        _ ≥ (c₁ + t ^ 2).sqrt * (c₁ + t ^ 2).sqrt := by gcongr
        _ ≥ c₁ + t ^ 2 := by rw [← Real.sqrt_mul, sqrt_mul_self] <;> positivity
  calc 0 < ∫ t, 1 / (c₂ + t^2) := integral_one_div_const_add_sq_pos c₂ c₂_pos
       _ ≤ ∫ t, 1 / (Real.sqrt (c₁ + t^2) * Real.sqrt (c₂ + t^2)) := ?_
  refine integral_mono (Integrable.one_div_const_add_sq c₂ c₂_pos) ?_ hlower
  apply MeasureTheory.Integrable.mono (g := fun t : ℝ ↦ 1 / (c₁ + t ^ 2))
    <| Integrable.one_div_const_add_sq c₁ c₁_pos
  · refine (measurable_const.div <| Measurable.mul ?_ ?_).aestronglyMeasurable <;>
      exact (measurable_const.add <| measurable_id'.pow_const 2).sqrt
  · refine ae_of_all _ (fun x ↦ ?_)
    repeat rewrite [norm_of_nonneg (by positivity)]
    exact hupper x
lemma integralPosAux' (c₁ c₂ : ℝ) (c₁_pos : 0 < c₁) (c₂_pos : 0 < c₂) :
    0 < ∫ (t : ℝ), 1 / ((c₁ + t^2).sqrt * (c₂ + t^2).sqrt) := by
  by_cases hc : c₁ ≤ c₂
  · exact integralPosAux'_of_le c₁ c₂ c₁_pos hc
  · convert integralPosAux'_of_le c₂ c₁ c₂_pos (by linarith) using 4; rw [mul_comm]
lemma integralPosAux : 0 < ∫ (t : ℝ), 1 / ((1 + t^2).sqrt * (2 + t^2).sqrt) := by
  apply integralPosAux' <;> norm_num
lemma vertIntBound (xpos : 0 < x) (σ_gt_one : 1 < σ) :
    ‖VerticalIntegral (f x) σ‖ ≤
      x ^ σ * ∫ (t : ℝ), 1 / ((1 + t ^ 2).sqrt * (2 + t ^ 2).sqrt) := by
  calc
    _ = ‖∫ (t : ℝ), x ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ := ?_
    _ ≤ ∫ (t : ℝ), ‖x ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ (t : ℝ), x ^ σ / ‖((σ + t * I) * (σ + t * I + 1))‖ := ?_
    _ = x ^ σ * ∫ (t : ℝ), 1 / (‖σ + t * I‖ * ‖σ + t * I + 1‖) := ?_
    _ ≤ x ^ σ * ∫ (t : ℝ), 1 / ((1 + t ^ 2).sqrt * (2 + t ^ 2).sqrt) :=
        mul_le_mul_of_nonneg_left ?_ (rpow_nonneg xpos.le _)
  · simp [VerticalIntegral]
  · simp [Complex.norm_cpow_eq_rpow_re_of_pos xpos]
  · simp [integral_const_mul, div_eq_mul_inv]
  · by_cases hint : Integrable fun (a : ℝ) ↦ 1 / (‖σ + a * I‖ * ‖σ + a * I + 1‖)
    swap
    · rw [integral_undef hint]; exact integral_nonneg <| fun t ↦ by positivity
    conv => rhs; rhs; intro a; rhs
    apply integral_mono hint
    · have := integralPosAux
      contrapose! this
      simp_rw [integral_undef this, le_rfl]
    rw [Pi.le_def]
    intro t
    gcongr <;> apply sqrt_le_sqrt
    · simp_rw [normSq_add_mul_I, add_le_add_iff_right, one_le_pow₀ σ_gt_one.le]
    · rw [add_right_comm, ← ofReal_one, ← ofReal_add, normSq_add_mul_I, add_le_add_iff_right]
      nlinarith
  rfl
lemma vertIntBoundLeft (xpos : 0 < x) :
    ∃ C, ∀ (σ : ℝ) (_ : σ < -3 / 2), ‖VerticalIntegral' (f x) σ‖ ≤ C * x ^ σ := by
  use 1 / (2 * π) *
    ‖(∫ (t : ℝ), 1 / ((4⁻¹ + t ^ 2).sqrt * (4⁻¹ + t ^ 2).sqrt : ℂ))‖
  intro σ hσ
  simp only [VerticalIntegral', smul_eq_mul, norm_mul]
  rw [(by simp [pi_pos.le] : ‖1 / (2 * ↑π * I)‖ = 1 / (2 * π)), mul_assoc]
  apply (mul_le_mul_iff_right₀ (by simp [pi_pos])).mpr
  calc
    _ = ‖∫ (t : ℝ), x ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ := ?_
    _ ≤ ∫ (t : ℝ), ‖x ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ (t : ℝ), x ^ σ / ‖((σ + t * I) * (σ + t * I + 1))‖ := ?_
    _ = x ^ σ * ∫ (t : ℝ), 1 / (‖σ + t * I‖ * ‖σ + t * I + 1‖) := ?_
    _ ≤ x ^ σ * ∫ (t : ℝ), 1 / ((4⁻¹ + t ^ 2).sqrt * (4⁻¹ + t ^ 2).sqrt) := ?_
    _ ≤ _ := ?_
  · simp [VerticalIntegral]
  · congr with t
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos xpos, add_re, ofReal_re,
      re_ofReal_mul, I_re, mul_zero, add_zero]
  · simp_rw [div_eq_mul_inv, integral_const_mul, one_mul, norm_mul]
  · gcongr x ^ σ * ?_
    by_cases hint : Integrable fun (a : ℝ) ↦ 1 / (‖σ + ↑a * I‖ * ‖σ + ↑a * I + 1‖)
    swap
    · rw [integral_undef hint]
      exact integral_nonneg <| fun t ↦ by simp only [Pi.zero_apply]; positivity
    apply integral_mono hint
    · have := integralPosAux' (4⁻¹) (4⁻¹) (by norm_num) (by norm_num)
      contrapose! this
      simp_rw [integral_undef this, le_rfl]
    rw [Pi.le_def]
    intro t
    gcongr <;> apply sqrt_le_sqrt
    · rw [normSq_add_mul_I, add_le_add_iff_right]; ring_nf; nlinarith
    · rw [(by push_cast; ring : σ + t * I + 1 = ofReal (σ + 1) + t * I),
        normSq_add_mul_I, add_le_add_iff_right]; ring_nf; nlinarith
  · rw [mul_comm]
    gcongr
    · have : 0 ≤ ∫ (t : ℝ), 1 / (Real.sqrt (4⁻¹ + t ^ 2) * Real.sqrt (4⁻¹ + t ^ 2)) :=
        by positivity
      rw [← norm_of_nonneg this, ← Complex.norm_real]
      apply le_of_eq; congr; norm_cast
lemma map_conj (hx : 0 ≤ x) (s : ℂ) : f x (conj s) = conj (f x s) := by
  simp only [f, map_div₀, map_mul, map_add, map_one]
  congr
  rw [cpow_conj, Complex.conj_ofReal]
  rw [Complex.arg_ofReal_of_nonneg hx]
  exact pi_ne_zero.symm
theorem isTheta_uniformlyOn_uIcc {x : ℝ} (xpos : 0 < x) (σ' σ'' : ℝ) :
    (fun (σ, (y : ℝ)) ↦ f x (σ + y * I)) =Θ[𝓟 [[σ', σ'']] ×ˢ (atBot ⊔ atTop)]
    ((fun y ↦ 1 / y^2) ∘ Prod.snd) := by
  set l := 𝓟 [[σ', σ'']] ×ˢ (atBot ⊔ atTop : Filter ℝ) with hl
  refine IsTheta.div (isTheta_norm_left.mp ?_) ?_
  · suffices (fun (σ, _y) ↦ |x| ^ σ) =Θ[l] fun _ ↦ (1 : ℝ) by
      simpa [Complex.norm_cpow_of_ne_zero <| ofReal_ne_zero.mpr (ne_of_gt xpos),
        arg_ofReal_of_nonneg xpos.le] using this
    exact (continuousOn_const.rpow continuousOn_id fun _ _ ↦
        Or.inl <| ne_of_gt (abs_pos_of_pos xpos))
      |>.const_isThetaUniformlyOn_isCompact isCompact_uIcc (by norm_num)
      (fun i _ ↦ ne_of_gt <| rpow_pos_of_pos (abs_pos_of_pos xpos) _) _
  · have h_c {c : ℂ} : (fun (_ : ℝ × ℝ) ↦ c) =o[l] Prod.snd := by
      rewrite [hl, Filter.prod_sup, isLittleO_sup]
      exact ⟨isLittleO_const_snd_atBot c _, isLittleO_const_snd_atTop c _⟩
    have h_yI : (fun ((_σ, y) : ℝ × ℝ) ↦ y * I) =Θ[l] Prod.snd :=
      IsTheta.of_norm_eventuallyEq_norm (by simp)
    have h_σ_yI : (fun (σy : ℝ × ℝ) ↦ σy.1 + σy.2 * I) =Θ[l] Prod.snd := by
      refine IsLittleO.add_isTheta ?_ h_yI
      exact continuous_ofReal.continuousOn.const_isBigOUniformlyOn_isCompact isCompact_uIcc
        (by norm_num : ‖(1 : ℂ)‖ ≠ 0) _ |>.trans_isLittleO h_c
    simp_rw [sq]; exact h_σ_yI.mul (h_σ_yI.add_isLittleO h_c)
theorem isTheta_uniformlyOn_uIoc {x : ℝ} (xpos : 0 < x) (σ' σ'' : ℝ) :
    (fun (σ, (y : ℝ)) ↦ f x (σ + y * I)) =Θ[𝓟 (uIoc σ' σ'') ×ˢ (atBot ⊔ atTop)]
    fun (_, y) ↦ 1 / y^2 := by
  refine (𝓟 (uIoc σ' σ'')).eq_or_neBot.casesOn (fun hbot ↦ by simp [hbot]) (fun _ ↦ ?_)
  have : NeBot (atBot (α := ℝ) ⊔ atTop) := sup_neBot.mpr (Or.inl atBot_neBot)
  exact (isTheta_uniformlyOn_uIcc xpos σ' σ'').mono (by simpa using! Ioc_subset_Icc_self)
lemma isTheta (xpos : 0 < x) :
    ((fun (y : ℝ) ↦ f x (σ + y * I)) =Θ[atBot] fun (y : ℝ) ↦ 1 / y^2) ∧
    (fun (y : ℝ) ↦ f x (σ + y * I)) =Θ[atTop] fun (y : ℝ) ↦ 1 / y^2 :=
  isTheta_sup.mp <| isTheta_of_isThetaUniformly (isTheta_uniformlyOn_uIcc xpos σ σ) left_mem_uIcc
lemma isIntegrable (xpos : 0 < x) (σ_ne_zero : σ ≠ 0) (σ_ne_neg_one : σ ≠ -1) :
    Integrable fun (t : ℝ) ↦ f x (σ + t * I) := by
  have : Continuous (fun (y : ℝ) ↦ f x (σ + y * I)) := by
    refine (isHolomorphicOn xpos).continuousOn.comp_continuous (by continuity) fun x ↦
      not_or.mpr ?_
    simp [Complex.ext_iff, σ_ne_zero, σ_ne_neg_one]
  refine this.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
    (univ_mem' fun y ↦ ?_) (isTheta xpos).2.isBigO ⟨Ioi 1, Ioi_mem_atTop 1, ?_⟩
  · 
    change ‖f x (↑σ + ↑y * I)‖ = ‖f x (↑σ + ↑(-y) * I)‖
    have : (↑σ + ↑(-y) * I) = conj (↑σ + ↑y * I) := Complex.ext (by simp) (by simp)
    simp_rw [this, map_conj xpos.le, norm_conj]
  · 
    refine integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
      (show (0 : ℝ) < 1 by norm_num) |>.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) < y := (show (0 : ℝ) < 1 by norm_num).trans hy
    change (y : ℝ) ^ (-2 : ℝ) = 1 / y ^ 2
    rw [eq_div_iff (pow_ne_zero 2 hy0.ne'), ← rpow_natCast y 2, ← rpow_add hy0]
    norm_num
theorem horizontal_integral_isBigO {x : ℝ} (xpos : 0 < x) (σ' σ'' : ℝ) (μ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] :
    (fun (y : ℝ) ↦ ∫ (σ : ℝ) in σ'..σ'', f x (σ + y * I) ∂μ) =O[atBot ⊔ atTop]
      fun y ↦ 1 / y^2 := by
  let g := fun ((σ, y) : ℝ × ℝ) ↦ f x (σ + y * I)
  calc
    _ =Θ[atBot ⊔ atTop] fun (y : ℝ) ↦ ∫ (σ : ℝ) in uIoc σ' σ'', g (σ, y) ∂μ :=
        IsTheta.of_norm_eventuallyEq_norm <| univ_mem'
          fun _ ↦ intervalIntegral.norm_intervalIntegral_eq _ _ _ _
    _ =O[atBot ⊔ atTop] fun y ↦ 1 / y^2 :=
      (isTheta_uniformlyOn_uIoc xpos σ' σ'').isBigO.set_integral_isBigO
        (g := fun x => 1 / (x ^ 2))
        measure_Ioc_lt_top
lemma tendsto_zero_Lower (xpos : 0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun (t : ℝ) ↦ ∫ (σ : ℝ) in σ'..σ'', f x (σ + t * I)) atBot (𝓝 0) := by
  have hcast : (fun (y : ℝ) ↦ 1 / y ^ 2) =ᶠ[atBot] fun y ↦ (-y) ^ (-2 : ℝ) := by
    filter_upwards [Iic_mem_atBot 0] with y hy using
      by rw [rpow_neg (neg_nonneg.mpr hy), inv_eq_one_div, rpow_two, neg_sq]
  exact isBigO_sup.mp (horizontal_integral_isBigO xpos σ' σ'' volume)
    |>.1.trans_eventuallyEq hcast |>.trans_tendsto
    <| tendsto_rpow_neg_atTop (by norm_num) |>.comp tendsto_neg_atBot_atTop
lemma tendsto_zero_Upper (xpos : 0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun (t : ℝ) ↦ ∫ (σ : ℝ) in σ'..σ'', f x (σ + t * I)) atTop (𝓝 0) := by
  have hcast : (fun (y : ℝ) ↦ 1 / y ^ 2) =ᶠ[atTop] fun y ↦ y ^ (-2 : ℝ) := by
    filter_upwards [Ici_mem_atTop 0] with y hy using by rw [rpow_neg hy, inv_eq_one_div, rpow_two]
  refine isBigO_sup.mp (horizontal_integral_isBigO xpos σ' σ'' volume)
    |>.2.trans_eventuallyEq hcast |>.trans_tendsto <| tendsto_rpow_neg_atTop (by norm_num)
lemma contourPull {σ' σ'' : ℝ} (xpos : 0 < x) (hσ0 : 0 ∉ [[σ', σ'']])
    (hσ1 : -1 ∉ [[σ', σ'']]) :
    VerticalIntegral (f x) σ' = VerticalIntegral (f x) σ'' := by
  refine verticalIntegral_eq_verticalIntegral ((isHolomorphicOn xpos).mono ?_)
    (tendsto_zero_Lower xpos σ' σ'') (tendsto_zero_Upper xpos σ' σ'')
    (isIntegrable xpos (fun h ↦ hσ0 (h ▸ left_mem_uIcc))
      (fun h ↦ hσ1 (h ▸ left_mem_uIcc)))
    (isIntegrable xpos (fun h ↦ hσ0 (h ▸ right_mem_uIcc))
      (fun h ↦ hσ1 (h ▸ right_mem_uIcc)))
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨hc | hc⟩ <;> simp_all [Complex.ext_iff]
lemma formulaLtOne (xpos : 0 < x) (x_lt_one : x < 1) (σ_pos : 0 < σ)
    : VerticalIntegral (f x) σ = 0 := by
  have h_contourPull (σ' σ'' : ℝ) (σ'pos : 0 < σ') (σ''pos : 0 < σ'') :
      VerticalIntegral (f x) σ' = VerticalIntegral (f x) σ'' :=
    contourPull xpos (notMem_uIcc_of_lt σ'pos σ''pos)
      (notMem_uIcc_of_lt (by linarith) (by linarith))
  have VertIntBound : ∃ C > 0, ∀ σ' > 1, ‖VerticalIntegral (f x) σ'‖ ≤ x^σ' * C := by
    let C := ∫ (t : ℝ), 1 / ((1 + t ^ 2).sqrt * (2 + t ^ 2).sqrt)
    exact ⟨C, integralPosAux, fun _ ↦ vertIntBound xpos⟩
  have AbsVertIntTendsto :
      Tendsto ((‖·‖ : ℂ → ℝ) ∘ (VerticalIntegral (f x))) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := VertIntBound
    have := tendsto_rpow_atTop_nhds_zero_of_norm_lt_one xpos x_lt_one C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    · filter_upwards; exact fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_gt_atTop 1]; exact hC
  have VertIntTendsto : Tendsto (VerticalIntegral (f x)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr AbsVertIntTendsto
  exact limitOfConstant σ_pos h_contourPull VertIntTendsto
theorem HolomorphicOn.upperUIntegral_eq_zero {f : ℂ → ℂ} {σ σ' T : ℝ} (hσ : σ ≤ σ')
    (hf : HolomorphicOn f {z : ℂ | σ ≤ z.re ∧ z.re ≤ σ' ∧ T ≤ z.im})
    (htop : Tendsto (fun y : ℝ ↦ ∫ (x : ℝ) in σ..σ', f (↑x + ↑y * I)) atTop (𝓝 0))
    (hleft : Integrable fun y : ℝ ↦ f (↑σ + ↑y * I))
    (hright : Integrable fun y : ℝ ↦ f (↑σ' + ↑y * I)) :
    UpperUIntegral f σ σ' T = 0 := by
  apply tendsto_nhds_unique (RectangleIntegral_tendsTo_UpperU htop hleft hright)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop T]
  refine fun _ hTU ↦ hf.vanishesOnRectangle fun _ ↦ ?_
  rw [mem_Rect (by simp [hσ]) (by simp [hTU])]
  simpa using by tauto
theorem HolomorphicOn.lowerUIntegral_eq_zero {f : ℂ → ℂ} {σ σ' T : ℝ} (hσ : σ ≤ σ')
    (hf : HolomorphicOn f {z : ℂ | σ ≤ z.re ∧ z.re ≤ σ' ∧ z.im ≤ -T})
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (hleft : Integrable fun y : ℝ ↦ f (↑σ + ↑y * I))
    (hright : Integrable fun y : ℝ ↦ f (↑σ' + ↑y * I)) :
    LowerUIntegral f σ σ' T = 0 := by
  suffices h : - LowerUIntegral f σ σ' T = 0 by exact neg_eq_zero.mp h
  apply tendsto_nhds_unique (RectangleIntegral_tendsTo_LowerU hbot hleft hright)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop T]
  refine fun _ hTU ↦ hf.vanishesOnRectangle fun _ ↦ ?_
  rw [mem_Rect (by simp [hσ]) (by simp [hTU])]
  simpa using by tauto
lemma sPlusOneNeZero {s : ℂ} (s_ne_neg_one : s ≠ -1) : s + 1 ≠ 0 :=
  fun h ↦ s_ne_neg_one (add_eq_zero_iff_eq_neg.mp h)
lemma keyIdentity (x : ℝ) {s : ℂ} (s_ne_zero : s ≠ 0) (s_ne_neg_one : s ≠ -1) :
    (x : ℂ) ^ s / (s * (s + 1))
      = (x : ℂ) ^ s / s - (x : ℂ) ^ s / (s + 1) := by
    field_simp [sPlusOneNeZero, mul_ne_zero]; ring_nf
variable {α β : Type*} [LinearOrder β] [NoMaxOrder β] [TopologicalSpace β]
  [ClosedIciTopology β] {y : β} {l : Filter α}
lemma _root_.Filter.Tendsto.eventually_bddAbove {f : α → β} (hf : Tendsto f l (𝓝 y)) :
    ∀ᶠ s in l.smallSets, BddAbove (f '' s) := by
  obtain ⟨y', hy'⟩ := exists_gt y
  obtain ⟨s, hsl, hs⟩ := (Tendsto.eventually_le_const hy' hf).exists_mem
  simp_rw [Filter.eventually_smallSets, bddAbove_def]
  refine ⟨s, hsl, fun t ht ↦ ⟨y', fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hxt, hxy⟩ := hy
  exact hxy ▸ hs x (ht hxt)
lemma bddAbove_square_of_tendsto {f : ℂ → β} {x : ℂ}
    (hf : Tendsto f (𝓝[≠] x) (𝓝 y)) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0, BddAbove (f '' (Square x c \ {x})) := by
  obtain ⟨t, htf, ht⟩ := eventually_smallSets.mp hf.eventually_bddAbove
  obtain ⟨ε, hε0, hε⟩ := nhdsWithin_hasBasis (nhds_hasBasis_square x) {x}ᶜ |>.1 t |>.mp htf
  filter_upwards [Ioo_mem_nhdsGT hε0] with ε' ⟨hε'0, hε'⟩
  exact ht _ <| (Set.sdiff_subset_sdiff (square_subset_square hε'0 hε'.le) subset_rfl).trans hε
lemma diffBddAtZero {x : ℝ} (xpos : 0 < x) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0,
      BddAbove ((norm ∘ (fun (s : ℂ) ↦ (x : ℂ) ^ s / (s * (s + 1)) - 1 / s)) ''
        (Square 0 c \ {0})) := by
  apply bddAbove_square_of_tendsto
  suffices
      Tendsto
        (norm ∘ (fun (s : ℂ) ↦ ↑x ^ s / s - ↑x ^ (0 : ℂ) / s - ↑x ^ s / (1 + s)))
        (𝓝[≠] 0)
        (𝓝 (‖(deriv (fun (s : ℂ) ↦ (x : ℂ) ^ s) 0) -
          x ^ (0 : ℂ) / (1 + 0)‖))
    by
    apply this.congr'
    filter_upwards
      [sdiff_mem_nhdsWithin_compl (isOpen_compl_singleton.mem_nhds
        (Set.mem_compl_singleton_iff.mpr (by norm_num : (0 : ℂ) ≠ -1))) {0}]
    with s hs
    rw [Function.comp_apply, Function.comp_apply, keyIdentity _ hs.2 hs.1, cpow_zero]; ring_nf
  have hx0 : (x : ℂ) ≠ 0 := slitPlane_ne_zero (.inl xpos)
  refine (Tendsto.sub ?_ (tendsto_nhdsWithin_of_tendsto_nhds ?_)).norm
  · convert hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_fun_id.const_cpow (.inl hx0)).hasDerivAt using 2
    rw [slope_def_field]; ring
  · exact (continuous_id.const_cpow (.inl hx0)).tendsto 0
      |>.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
lemma diffBddAtNegOne {x : ℝ} (xpos : 0 < x) :
    ∀ᶠ (c : ℝ) in 𝓝[>] 0,
      BddAbove ((norm ∘ (fun (s : ℂ) ↦ (x : ℂ) ^ s / (s * (s + 1)) -
          (-x⁻¹) / (s + 1))) '' (Square (-1) c \ {-1})) := by
  apply bddAbove_square_of_tendsto
  suffices
      Tendsto (norm ∘ (fun (s : ℂ) ↦ ↑x ^ s / s - (↑x ^ s / (s + 1) - x⁻¹ / (s + 1))))
        (𝓝[≠] (-1))
        (𝓝 (‖x ^ (-1 : ℂ) / -1 - (deriv (fun (s : ℂ) ↦ (x : ℂ) ^ s) (-1))‖))
    by
    apply this.congr'
    filter_upwards
      [sdiff_mem_nhdsWithin_compl (isOpen_compl_singleton.mem_nhds
        (Set.mem_compl_singleton_iff.mpr (by norm_num : (-1 : ℂ) ≠ 0))) {-1}]
    with s hs
    rw [Function.comp_apply, Function.comp_apply, keyIdentity _ hs.1 hs.2]
    ring_nf
  have hx0 : (x : ℂ) ≠ 0 := slitPlane_ne_zero (.inl xpos)
  refine (Tendsto.sub (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_).norm
  · exact ((continuous_id.const_cpow (.inl hx0)).tendsto _).div tendsto_id (by norm_num)
  · convert hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_fun_id.const_cpow (.inl hx0)).hasDerivAt using 2
    rw [slope_def_field, cpow_neg_one, ofReal_inv]; ring
lemma residueAtZero (xpos : 0 < x) : ∀ᶠ (c : ℝ) in 𝓝[>] 0,
    RectangleIntegral' (f x) (-c - c * I) (c + c * I) = 1 := by
  filter_upwards
    [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 / 2), diffBddAtZero xpos]
  intro c hc bddAbove
  obtain ⟨cpos, _⟩ := hc
  have RectSub : Square 0 c \ {0} ⊆ {0, -1}ᶜ := by
    refine fun s ⟨hs, hs0⟩ ↦ not_or.mpr ⟨hs0, ?_⟩
    rw [Square, mem_Rect (by simpa using by linarith) (by simp [cpos.le])] at hs
    replace hs : -c ≤ s.re ∧ s.re ≤ c ∧ -c ≤ s.im ∧ s.im ≤ c := by simpa using hs
    simpa [Complex.ext_iff] using fun h ↦ by linarith
  have fHolo : HolomorphicOn (f x) (Square 0 c \ {0}) := (isHolomorphicOn xpos).mono RectSub
  have f1Holo : HolomorphicOn ((f x) - (fun (s : ℂ) ↦ 1 / s)) (Square 0 c \ {0}) :=
    fHolo.sub (by simpa using differentiableOn_inv.mono fun s hs ↦ hs.2)
  have RectMemNhds : Square 0 c ∈ 𝓝 0 := square_mem_nhds 0 (ne_of_gt cpos)
  obtain ⟨g, gHolo, g_eq_fDiff⟩ :=
    existsDifferentiableOn_of_bddAbove RectMemNhds f1Holo bddAbove
  simp_rw [Square, add_zero] at fHolo gHolo RectMemNhds
  refine ResidueTheoremOnRectangleWithSimplePole ?_ ?_ RectMemNhds gHolo ?_
  any_goals simpa using cpos.le
  convert g_eq_fDiff using 3 <;> simp [Square]
lemma residueAtNegOne (xpos : 0 < x) : ∀ᶠ (c : ℝ) in 𝓝[>] 0,
    RectangleIntegral' (f x) (-c - c * I - 1) (c + c * I - 1) = -x⁻¹ := by
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 / 2), diffBddAtNegOne xpos]
  intro c hc bddAbove
  obtain ⟨cpos, _⟩ := hc
  have h_mem {s : ℂ} (hs : s ∈ Square (-1) c) :
      -c ≤ s.re + 1 ∧ s.re + 1 ≤ c ∧ -c ≤ s.im ∧ s.im ≤ c := by
    rw [Square, mem_Rect (by simpa using by linarith) (by simp [cpos.le])] at hs
    simpa using hs
  have RectSub : Square (-1) c \ {-1} ⊆ {0, -1}ᶜ := by
    refine fun s ⟨hs, hs1⟩ ↦ not_or.mpr ⟨?_, hs1⟩
    simpa [Complex.ext_iff] using fun _ _ ↦ by linarith [h_mem hs]
  have fHolo : HolomorphicOn (f x) (Square (-1) c \ {-1}) := (isHolomorphicOn xpos).mono RectSub
  have f1Holo :
      HolomorphicOn ((f x) - (fun (s : ℂ) ↦ -x⁻¹ / (s + 1))) (Square (-1) c \ {-1}) := by
    refine fHolo.sub <| (differentiableOn_const _).neg.div ?_
      fun x hx ↦ sPlusOneNeZero hx.2
    exact differentiableOn_id.add (differentiableOn_const 1)
  have RectMemNhds : Square (-1) c ∈ 𝓝 (-1) := square_mem_nhds (-1) (ne_of_gt cpos)
  obtain ⟨g, gHolo, g_eq_fDiff⟩ :=
    existsDifferentiableOn_of_bddAbove RectMemNhds f1Holo bddAbove
  simp_rw [Square] at fHolo gHolo RectMemNhds
  refine ResidueTheoremOnRectangleWithSimplePole ?_ ?_ RectMemNhds gHolo ?_
  · simpa using cpos.le
  · simpa using cpos.le
  · convert! g_eq_fDiff using 3; simp
lemma residuePull1 (x_gt_one : 1 < x) (σ_pos : 0 < σ) :
    VerticalIntegral' (f x) σ = 1 + VerticalIntegral' (f x) (-1 / 2) := by
  apply eq_add_of_sub_eq
  have xpos : 0 < x := zero_lt_one.trans x_gt_one
  have hf : HolomorphicOn (f x) (Icc (-1 / 2) σ ×ℂ univ \ {0}) :=
    (isHolomorphicOn xpos).mono fun s ⟨⟨⟨_, _⟩, _⟩, hs0⟩ hc ↦ hc.casesOn
      (fun hc ↦ hs0 hc) (fun hc ↦ by linarith [show s.re = -1 from congrArg _ hc])
  have := (residueAtZero xpos).and <| verticalIntegral_sub_verticalIntegral_eq_squareIntegral
    (by simpa using ⟨by linarith, by linarith⟩) hf
    (tendsto_zero_Lower xpos _ _) (tendsto_zero_Upper xpos _ _)
    (isIntegrable xpos (by norm_num) (by norm_num))
    (isIntegrable xpos (by linarith) (by linarith))
  obtain ⟨c, hcf, hc⟩ := this.exists_mem
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhdsWithin_iff.mp hcf
  obtain hε := hc (ε/2)
    (hεc ⟨mem_ball_iff_norm.mpr (by simp [abs_of_pos hε, hε]), half_pos hε⟩)
  rw [VerticalIntegral', ← smul_sub, hε.2, ← RectangleIntegral', add_zero, add_zero, hε.1]
lemma residuePull2 (x_gt_one : 1 < x) :
    VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) (-1 / 2)
    = -1 / x + VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) (-3 / 2) := by
  apply eq_add_of_sub_eq
  have xpos : 0 < x := zero_lt_one.trans x_gt_one
  have hf : HolomorphicOn (f x) (Icc (-3 / 2) (-1 / 2) ×ℂ univ \ {-1}) :=
    (isHolomorphicOn xpos).mono fun s ⟨⟨⟨_, _⟩, _⟩, hs1⟩ hc ↦ hc.casesOn
      (fun hc ↦ by linarith [show s.re = 0 from congrArg _ hc]) (fun hc ↦ hs1 hc)
  have := (residueAtNegOne xpos).and <| verticalIntegral_sub_verticalIntegral_eq_squareIntegral
    (by simpa using ⟨by linarith, by linarith⟩) hf
    (tendsto_zero_Lower xpos _ _) (tendsto_zero_Upper xpos _ _)
    (isIntegrable xpos (by norm_num) (by norm_num))
    (isIntegrable xpos (by norm_num) (by norm_num))
  obtain ⟨c, hcf, hc⟩ := this.exists_mem
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhdsWithin_iff.mp hcf
  replace hε := hc (ε/2)
    (hεc ⟨mem_ball_iff_norm.mpr (by simp [abs_of_pos, hε]), half_pos hε⟩)
  rw [VerticalIntegral', ← smul_sub, hε.2, ← RectangleIntegral', neg_div, one_div,
    ← ofReal_inv]
  exact hε.1
lemma contourPull3 (x_gt_one : 1 < x) (σ'le : σ' ≤ -3 / 2) (σ''le : σ'' ≤ -3 / 2) :
    VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) σ' =
      VerticalIntegral' (fun s ↦ x ^ s / (s * (s + 1))) σ'' := by
  unfold VerticalIntegral'
  congr 1
  exact contourPull (by linarith) (notMem_uIcc_of_gt (by linarith) (by linarith))
    (notMem_uIcc_of_gt (by linarith) (by linarith))
lemma formulaGtOne (x_gt_one : 1 < x) (σ_pos : 0 < σ) :
    VerticalIntegral' (fun s ↦ x^s / (s * (s + 1))) σ = 1 - 1 / x := by
  set f : ℂ → ℂ := (fun s ↦ x^s / (s * (s + 1)))
  rw [residuePull1 x_gt_one σ_pos]
  rw [residuePull2 x_gt_one]
  have contourPull₃ (σ' σ'' : ℝ) (hσ' : σ' ≤ -3/2) (hσ'' : σ'' ≤ -3/2) :
      VerticalIntegral' f σ' = VerticalIntegral' f σ'' :=
    contourPull3 x_gt_one hσ' hσ''
  have VertIntBound : ∃ C, ∀ σ' < -3/2, ‖VerticalIntegral' f σ'‖ ≤ C * x ^ σ' :=
    vertIntBoundLeft (by linarith : 0 < x)
  have AbsVertIntTendsto :
      Tendsto ((‖·‖ : ℂ → ℝ) ∘ (VerticalIntegral' f)) atBot (𝓝 0) := by
    obtain ⟨C, hC⟩ := VertIntBound
    have := tendsto_rpow_atTop_nhds_zero_of_norm_gt_one x_gt_one C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    · filter_upwards using fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_lt_atBot (-3/2)]
      (conv at hC => intro σ hσ; rw [mul_comm]); exact fun _ ↦ hC _
  rw [limitOfConstantLeft (σ := -3/2) (Eq.le rfl) contourPull₃ ?_]
  · ring
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr AbsVertIntTendsto
end Perron
end

section
open Complex Topology Filter Interval Set Asymptotics
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
lemma one_div_cpow_eq_cpow_neg (x s : ℂ) : 1 / x ^ s = x ^ (-s) := by
  convert div_cpow_eq_cpow_neg 1 x s using 1; simp
lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]
lemma div_rpow_neg_eq_rpow_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (-s) / y ^ (-s) = (y / x) ^ s := by
  rw [div_eq_mul_inv, Real.rpow_neg hx, Real.rpow_neg hy, Real.div_rpow hy hx]; field_simp
lemma div_rpow_eq_rpow_div_neg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ s / y ^ s = (y / x) ^ (-s) := by
  convert div_rpow_neg_eq_rpow_div (s := -s) hx hy using 1; simp only [neg_neg]
theorem ResidueOfTendsTo {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by
  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs
  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  obtain ⟨g, hg_holo, hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖
  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
theorem analyticAt_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
  AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz
theorem differentiableAt_deriv_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
    DifferentiableAt ℂ (deriv riemannZeta) s := by
  exact (analyticAt_riemannZeta s_ne_one).deriv.differentiableAt
theorem riemannZetaResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert ResidueOfTendsTo univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem deriv_eqOn_of_eqOn_punctured (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem analytic_deriv_bounded_near_point
    (f : ℂ → ℂ) {U : Set ℂ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U) (hf : HolomorphicOn f U) :
    (deriv f) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have U_in_filter : U ∈ 𝓝 p := by
    exact IsOpen.mem_nhds hU hp
  have T := (analyticOn_iff_differentiableOn hU).mpr hf
  have T2 : ContDiffOn ℂ 1 f U :=
      DifferentiableOn.contDiffOn hf hU
  have T3 : ContinuousOn (fun x ↦ ((deriv f) x)) U := by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4 := T3.continuousAt U_in_filter
  have T5 : (deriv f) =O[𝓝 p] (1 : ℂ → ℂ) :=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left
theorem derivative_const_plus_product {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp
lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem deriv_f_minus_A_inv_sub_clean (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring
theorem nonZeroOfBddAbove {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ s ∈ V \ {p}, f s ≠ 0 := by
  have h_decomp : ∀ s, f s = (f s - A * (s - p)⁻¹) + A * (s - p)⁻¹ := by
    intro s
    ring
  obtain ⟨M, hM⟩ := f_near_p
  have A_norm_pos : 0 < ‖A‖ := norm_pos_iff.mpr A_ne_zero
  let δ := ‖A‖ / (‖M‖ + 1)
  have δ_pos : 0 < δ := by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  obtain ⟨V, hV_open, hV_mem, hV_sub⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∩ Metric.ball p δ := by
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp U_in_nhds
    let V := W ∩ Metric.ball p δ
    have VNp : V ∈ 𝓝 p := (𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V, IsOpen.inter hW_open Metric.isOpen_ball, mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V, mem_nhds_iff.mpr ⟨V, subset_refl V, hV_open, hV_mem⟩, hV_open
  intro s hs
  have hs_in_U : s ∈ U := hV_sub hs.1 |>.1
  have hs_near_p : dist s p < δ := hV_sub hs.1 |>.2
  have hs_ne_p : s ≠ p := hs.2
  rw [h_decomp s]
  have bound_first : ‖f s - A * (s - p)⁻¹‖ ≤ M := by
    apply hM
    exact ⟨s, ⟨hs_in_U, hs_ne_p⟩, rfl⟩
  have large_second : ‖M‖ + 1 < ‖A * (s - p)⁻¹‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm, ← lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  by_contra h_zero
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero, norm_neg] at bound_first
  have : ‖M‖ + 1 < ‖M‖ := (lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this
theorem logDerivResidue' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_is_open : IsOpen U)
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have simpleHolo : HolomorphicOn (fun s ↦ A / (s - p)) (U \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by rw [sub_ne_zero]; exact hx
    · rintro s ⟨_, hs⟩ ; exact hs
  have f_minus_pole_is_holomorphic : HolomorphicOn (f - (fun s ↦ A * (s - p)⁻¹)) (U \ {p}) := by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo
  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := existsDifferentiableOn_of_bddAbove
    U_in_nhds f_minus_pole_is_holomorphic f_near_p
  let h := (fun _ ↦ A) + g * (fun (s : ℂ) ↦ (s - p))
  have linear_is_holomorphic : HolomorphicOn (fun (s : ℂ ) ↦ (s - p)) U := by
    exact DifferentiableOn.sub_const differentiableOn_id p
  have h_is_holomorphic : HolomorphicOn h U := by
    have T := DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T
  have h_continuous : ContinuousOn h U :=
    by exact DifferentiableOn.continuousOn h_is_holomorphic
  have deriv_h_identity : ∀x ∈ (U \ {p}), (deriv h) x = f x + (deriv f x) * (x - p) := by
    intro x x_in_u_not_p
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff x_in_u_not_p
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    have weird : U ∈ 𝓝 x := by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)
    rw [derivative_const_plus_product, ← g_is_f_minus_pole x_in_u_not_p,
      ← deriv_eqOn_of_eqOn_punctured _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      deriv_f_minus_A_inv_sub_clean]
    · simp only [Pi.sub_apply]
      have := sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    · apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    · exact x_not_p
    · exact g_is_holomorphic.differentiableAt weird
  have h_identity : ∀x ∈ (U \ {p}), h x = (f x) * (x - p)  := by
    intro x x_in_u_not_p
    have hyp_x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h, Pi.add_apply, Pi.mul_apply]
    rw [← g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h :
      EqOn (deriv f * f⁻¹ + fun s ↦ (s - p)⁻¹) ((deriv h) * h⁻¹) (U \ {p}) := by
    simp only [Set.mem_sdiff, mem_singleton_iff, ne_eq, and_imp, Function.comp_apply, Pi.sub_apply,
      DifferentiableOn.sub_iff_right, differentiableOn_const, DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p, h_identity _ x_in_u x_not_p]
    field [sub_ne_zero.mpr x_not_p, non_zero x (x_in_u) x_not_p]
  have h_inv_bounded :
      h⁻¹ =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have : ContinuousAt h⁻¹ p := by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h, A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left
  have h_deriv_bounded :
        (deriv h) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
          analytic_deriv_bounded_near_point h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic
  have h_log_deriv_bounded :
    ((deriv h) * h⁻¹) =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
      have T := Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T
  have u_not_p_in_filter : U \ {p} ∈ 𝓝[≠] p := by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T := Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded
theorem logDerivResidue {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    by
      let ⟨U', ⟨a,b,c⟩⟩ := mem_nhds_iff.mp U_in_nhds
      have W : (U' \ {p}) ⊆ U' := by
        exact Set.sdiff_subset
      have T : (U' \ {p}) ⊆ (U \ {p}) := by
        exact Set.sdiff_subset_sdiff a (subset_refl _)
      refine logDerivResidue' b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma BddAbove_to_IsBigO {f : ℂ → ℂ} {p : ℂ}
    {U : Set ℂ} (hU : U ∈ 𝓝 p) (bdd : BddAbove (norm ∘ f '' (U \ {p}))) :
    f =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
  dsimp [BddAbove, upperBounds] at bdd
  rcases bdd with ⟨C, hC⟩
  have h : ∀ x ∈ U \ {p}, ‖f x‖ ≤ C := by
    intro x hx
    have fx_is_norm : ‖f x‖ ∈ norm ∘ f ''(U \ {p}) := by
      exact ⟨x, hx, rfl⟩
    exact hC fx_is_norm
  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff, mem_singleton_iff, and_imp, mem_compl_iff, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one] at h ⊢
  filter_upwards [hU] using h
theorem logDerivResidue'' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply IsBigO_to_BddAbove
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem ResidueMult {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (g_holc : HolomorphicOn g U) (U_in_nhds : U ∈ 𝓝 p) {A : ℂ}
    (f_near_p : (f - (fun s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f * g - (fun s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have : (f * g - fun s ↦ A * g p * (s - p)⁻¹)
      = (f - A • fun s ↦ (s - p)⁻¹) * g + fun s ↦ (A * (g s - g p) / (s - p)) := by
    ext; simp; ring
  rw[this]
  have p_in_U : p ∈ U := mem_of_mem_nhds U_in_nhds
  refine Asymptotics.IsBigO.add ?_ ?_
  · rw[← mul_one (1 : ℂ → ℂ)]
    refine Asymptotics.IsBigO.mul f_near_p ?_
    have g_cont : ContinuousAt g p := by
      exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
    have := g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono this inf_le_left
  · 
    suffices (fun s ↦ A * ((s - p)⁻¹ * (g s - g p))) =O[𝓝[≠] p] 1 by
      convert! this using 2
      rw[div_eq_mul_inv]
      ring
    apply Asymptotics.IsBigO.const_mul_left
    have g_diff : HasDerivAt g (deriv g p) p :=
        (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at g_diff
    apply Asymptotics.IsLittleO.isBigO at g_diff
    have : (fun x' ↦ deriv g p * (x' - p)) =O[𝓝 p] fun x' ↦ x' - p := by
      apply Asymptotics.IsBigO.const_mul_left
      exact Asymptotics.isBigO_refl (fun x ↦ x - p) (𝓝 p)
    have h1 := g_diff.add this
    have h2 : (fun x ↦ g x - g p) =O[𝓝 p] fun x' ↦ x' - p := by
      convert! h1 using 2
      simp
      ring
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff] at hx
      exact inv_ne_zero (sub_ne_zero.mpr hx)
    · simp only [div_inv_eq_mul]
      refine Asymptotics.IsBigO.mono ?_ inf_le_left
      simpa
theorem riemannZetaLogDerivResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-((deriv riemannZeta) / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := riemannZetaResidue
  have hU' : BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := nonZeroOfBddAbove U_in_nhds one_ne_zero hU'
  let W := V ∩ interior U
  have hW : ∀ s ∈ W \ {1}, riemannZeta s ≠ 0 := by
    intro s hs
    have s_in_V_diff : s ∈ V \ {1} := ⟨hs.1.1, hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc: HolomorphicOn riemannZeta (W \ {1}) := by
    intro y hy
    simp only [Set.mem_sdiff, mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds : W ∈ 𝓝 1 := by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have := logDerivResidue'' hW ζ_holc W_in_nhds one_ne_zero
  have HW : BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})) := by
    obtain ⟨c, hc⟩ := bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x, x_in_W, fxy⟩
    apply hc
    exact ⟨x, ⟨interior_subset x_in_W.1.2, x_in_W.2⟩, fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a, ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW
theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := riemannZetaLogDerivResidue
  convert BddAbove_to_IsBigO hU bdd using 2
  rw [neg_div]
noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])
lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf
lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1
lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]
lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp
lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s
lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)
lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
open MeasureTheory in
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
open MeasureTheory in
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub
lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num
lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos
lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma Finset.Ioc_eq_Icc (M N : ℕ) : Finset.Ioc N M = Finset.Icc (N + 1) M := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N : ℕ) : Finset.Icc N M = Finset.Ico N (M + 1) := by
  ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3
lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop
open MeasureTheory in
lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]
lemma ZetaBnd_aux1 (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (hσ : σ ∈ Ioc 0 2) (ht : 2 ≤ |t|) :
    ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ 2 * |t| * N ^ (-σ) / σ := by
  rw [norm_mul, mul_div_assoc]
  rw [Set.mem_Ioc] at hσ
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [Complex.norm_of_nonneg hσ.1.le, Complex.norm_mul, norm_real, Real.norm_eq_abs, norm_I,
    mul_one]
  linarith [hσ.2]
lemma ZetaBnd_aux1p (N : ℕ) (Npos : 1 ≤ N) {σ : ℝ} (hσ : σ ∈ Ioc 0 2) :
    (fun (t : ℝ) ↦
      ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖)
    =O[Filter.principal {t | 2 ≤ |t|}] fun t ↦ |t| * N ^ (-σ) / σ := by
  rw [Asymptotics.IsBigO_def]
  use 2
  rw [Asymptotics.isBigOWith_principal]
  intro t ht
  simp only [mem_ofPred_eq] at ht
  rw [norm_norm, norm_mul, mul_div_assoc, norm_mul]
  have : 2 * (‖|t|‖ * ‖↑N ^ (-σ) / σ‖) = (2 * |t|) * ((N : ℝ) ^ (-σ) / σ) := by
    simp only [Real.norm_eq_abs, _root_.abs_abs, norm_div]
    have : σ ≠ 0 := by linarith [hσ.1]
    field_simp
    rw [abs_of_pos hσ.1]
    have : 0 < (N : ℝ) ^ (-σ) := by
      refine Real.rpow_pos_of_pos ?_ _
      positivity
    rw [abs_of_pos this]
    ring
  rw [this]
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [norm_real, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hσ.1.le, Real.norm_eq_abs]
  linarith [hσ.2]
lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp
open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf
noncomputable def riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))
lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero
lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
  unfold riemannZeta0 riemannZeta0'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1
lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity
lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma DerivZeta0EqDerivZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re)
    (s_ne_one : s ≠ 1) :
    deriv (riemannZeta0 N) s = (deriv riemannZeta) s := by
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have {x : ℂ} (hx : x ∈ U) : riemannZeta0 N x = riemannZeta x := by
    simp only [mem_ofPred_eq, U] at hx; exact Zeta0EqZeta (N := N) N_pos hx.2 hx.1
  refine deriv_eqOn isOpen_aux ?_ (by simp [s_ne_one, reS_pos])
  intro x hx
  have hζ := HolomorphicOn_riemannZeta.mono (by aesop)|>.hasDerivAt (s := U) <|
    isOpen_aux.mem_nhds hx
  exact hζ.hasDerivWithinAt.congr (fun y hy ↦ this hy) (this hx)
lemma le_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a ≤ b → b ≤ c → c ≤ d → a ≤ d :=
  fun hab hbc hcd ↦ le_trans (le_trans hab hbc) hcd
lemma lt_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a < b → b < c → c < d → a < d :=
  fun hab hbc hcd ↦ lt_trans (lt_trans hab hbc) hcd
lemma norm_add₅_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  apply le_trans <| norm_add_le (a + b + c + d) e
  simp only [add_le_add_iff_right]; apply norm_add₄_le
lemma norm_add₆_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E)
    (f : E) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  apply le_trans <| norm_add_le (a + b + c + d + e) f
  simp only [add_le_add_iff_right]; apply norm_add₅_le
lemma mul_le_mul₃ {α : Type*} {a b c d e f : α} [MulZeroClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) (c0 : 0 ≤ c) (b0 : 0 ≤ b)
    (e0 : 0 ≤ e) : a * c * e ≤ b * d * f := by
  apply mul_le_mul (mul_le_mul h₁ h₂ c0 b0) h₃ e0 <| mul_nonneg b0 <| le_trans c0 h₂
lemma ZetaBnd_aux2 {n : ℕ} {t A σ : ℝ} (Apos : 0 < A) (σpos : 0 < σ) (n_le_t : n ≤ |t|)
    (σ_ge : (1 : ℝ) - A / Real.log |t| ≤ σ) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * Real.exp A := by
  set s := σ + t * I
  by_cases n0 : n = 0
  · simp_rw [n0, CharP.cast_eq_zero, inv_zero, zero_mul]
    rw [Complex.zero_cpow ?_]
    · simp
    · exact fun h ↦ σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
  have n_gt_0 : 0 < n := Nat.pos_of_ne_zero n0
  have n_gt_0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n_gt_0
  have n_ge_1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
  calc
    _ = |((n : ℝ) ^ (-σ))| := ?_
    _ ≤ Real.exp (Real.log n * -σ) := Real.abs_rpow_le_exp_log_mul (n : ℝ) (-σ)
    _ ≤ Real.exp (Real.log n *  -(1 - A / Real.log t)) := ?_
    _ ≤ Real.exp (- Real.log n + A) := Real.exp_le_exp_of_le ?_
    _ ≤ _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log n_gt_0']
  · have : ‖(n : ℂ) ^ (-s)‖ = n ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos n_gt_0' (-s)
    rw [this, abs_eq_self.mpr <| Real.rpow_nonneg n_gt_0'.le _]; simp [s]
  · apply Real.exp_le_exp_of_le <| mul_le_mul_of_nonneg_left _ <| Real.log_nonneg n_ge_1
    rw [neg_sub, neg_le_sub_iff_le_add, add_comm, ← Real.log_abs]; linarith
  · simp only [neg_sub, le_neg_add_iff_add_le]
    ring_nf
    conv => rw [mul_comm, ← mul_assoc, ← Real.log_abs]; rhs; rw [← one_mul A]
    gcongr
    by_cases ht1 : |t| = 1
    · simp [ht1]
    apply (inv_mul_le_iff₀ ?_).mpr
    · convert! Real.log_le_log n_gt_0' n_le_t using 1; rw [mul_one]
    · exact Real.log_pos <| lt_of_le_of_ne (le_trans n_ge_1 n_le_t) <| fun t ↦ ht1 (t.symm)
lemma logt_gt_one {t : ℝ} (t_ge : 3 ≤ t) : 1 < Real.log t :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
lemma UpperBnd_aux {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (σ_ge : 1 - A / Real.log |t| ≤ σ) :
    let N := ⌊|t|⌋₊;
    0 < N ∧ N ≤ |t| ∧ 1 < Real.log |t| ∧ 1 - A < σ ∧ 0 < σ ∧ σ + t * I ≠ 1 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  have logt_gt := logt_gt_one t_gt.le
  have σ_gt : 1 - A < σ := by
    apply lt_of_lt_of_le ((sub_lt_sub_iff_left (a := 1)).mpr ?_) σ_ge
    exact (div_lt_iff₀ (by linarith)).mpr <| lt_mul_right hA.1 logt_gt
  refine ⟨Npos, N_le_t, logt_gt, σ_gt, by linarith [hA.2], ?_⟩
  contrapose! t_gt
  simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im] at t_gt
  norm_num [t_gt.2]
lemma UpperBnd_aux2 {A σ t : ℝ} (t_ge : 3 < |t|) (σ_ge : 1 - A / Real.log |t| ≤ σ) :
      |t| ^ (1 - σ) ≤ Real.exp A := by
  have : |t| ^ (1 - σ) ≤ |t| ^ (A / Real.log |t|) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply le_trans this ?_
  conv => lhs; lhs; rw [← Real.exp_log (by linarith : 0 < |t|)]
  rw [div_eq_mul_inv, Real.rpow_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, mul_comm,
    ← mul_assoc, inv_mul_cancel₀, one_mul]
  apply Real.log_ne_zero.mpr; split_ands <;> linarith
lemma riemannZeta0_zero_aux (N : ℕ) (Npos : 0 < N) :
    ∑ x ∈ Finset.Ico 0 N, ((x : ℝ))⁻¹ = ∑ x ∈ Finset.Ico 1 N, ((x : ℝ))⁻¹ := by
  have : Finset.Ico 1 N ⊆ Finset.Ico 0 N := by
    intro x hx
    simp only [Finset.mem_Ico, Nat.Ico_zero_eq_range, Finset.mem_range] at hx ⊢
    exact hx.2
  rw [← Finset.sum_sdiff (s₁ := Finset.Ico 1 N) (s₂ := Finset.Ico 0 N) this]
  have : Finset.Ico 0 N \ Finset.Ico 1 N = Finset.range 1 := by
    ext a
    simp only [Nat.Ico_zero_eq_range, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and,
      not_lt, Finset.range_one, Finset.mem_singleton]
    exact ⟨fun _ ↦ by omega, fun ha ↦ ⟨by simp [ha, Npos], by omega⟩⟩
  rw [this]; simp
lemma UpperBnd_aux3 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), (n : ℂ) ^ (-(σ + t * I))‖ ≤
      Real.exp A * C * Real.log |t| := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have (n : ℕ) (hn : n ∈ Finset.range (N + 1)) := ZetaBnd_aux2 (n := n) hA.1 σPos ?_ σ_ge
  · replace := norm_sum_le_of_le (Finset.range (N + 1)) this
    rw [← Finset.sum_mul, mul_comm _ (Real.exp A)] at this
    rw [mul_assoc]
    apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
    have : 1 + Real.log (N : ℝ) ≤ C * Real.log |t| := by
      by_cases hN : N = 1
      · simp only [hN, Nat.cast_one, Real.log_one, add_zero]
        have : 2 * 1 ≤ C * Real.log |t| := mul_le_mul hC logt_gt.le (by linarith) (by linarith)
        linarith
      · rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
          ← one_mul <| Real.log (N: ℝ)]
        apply add_le_add logt_gt.le
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact Real.log_le_log (by positivity) N_le_t
    refine le_trans ?_ this
    convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
    · simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.range_eq_Ico]
      rw [riemannZeta0_zero_aux (N + 1) (by linarith)]; congr! 1
  · simp only [Finset.mem_range] at hn
    linarith [(by exact_mod_cast (by omega : n ≤ N) : (n : ℝ) ≤ N)]
lemma Nat.self_div_floor_bound {t : ℝ} (t_ge : 1 ≤ |t|) : let N := ⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  constructor
  · apply le_div_iff₀ (by simp [Npos]) |>.mpr; simp [N_le_t]
  · apply div_le_iff₀ (by positivity) |>.mpr
    suffices |t| < N + 1 by linarith [(by exact_mod_cast (by omega) : 1 ≤ (N : ℝ))]
    apply Nat.lt_floor_add_one
lemma UpperBnd_aux5 {σ t : ℝ} (t_ge : 3 < |t|) (σ_le : σ ≤ 2) : (|t| / ⌊|t|⌋₊) ^ σ ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := Nat.self_div_floor_bound (by linarith)
  calc _ ≤ ((|t| / ↑⌊|t|⌋₊) ^ (2 : ℝ)) := by gcongr
       _ ≤ (2 : ℝ) ^ (2 : ℝ) := by gcongr
       _ = 4 := by norm_num
lemma UpperBnd_aux6 {σ t : ℝ} (t_ge : 3 < |t|) (hσ : σ ∈ Ioc (1 / 2) 2)
    (neOne : σ + t * I ≠ 1) (Npos : 0 < ⌊|t|⌋₊) (N_le_t : ⌊|t|⌋₊ ≤ |t|) :
    ⌊|t|⌋₊ ^ (1 - σ) / ‖1 - (σ + t * I)‖ ≤ |t| ^ (1 - σ) * 2 ∧
    ⌊|t|⌋₊ ^ (-σ) / 2 ≤ |t| ^ (1 - σ) ∧ ⌊|t|⌋₊ ^ (-σ) / σ ≤ 8 * |t| ^ (-σ) := by
  have bnd := UpperBnd_aux5 t_ge hσ.2
  have bnd' : (|t| / ⌊|t|⌋₊) ^ σ ≤ 2 * |t| := by linarith
  split_ands
  · apply (div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
    conv => rw [mul_assoc]; rhs; rw [mul_comm]
    apply (div_le_iff₀ <| Real.rpow_pos_of_pos (by linarith) _).mp
    rw [div_rpow_eq_rpow_div_neg (by positivity) (by positivity), neg_sub]
    refine le_trans₄ ?_ bnd' ?_
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_div (by positivity) |>.mpr N_le_t) (by simp)
    · apply (mul_le_mul_iff_right₀ (by norm_num)).mpr; simpa using abs_im_le_norm (1 - (σ + t * I))
  · apply div_le_iff₀ (by norm_num) |>.mpr
    rw [Real.rpow_sub (by linarith), Real.rpow_one, div_mul_eq_mul_div, mul_comm]
    apply div_le_iff₀ (by positivity) |>.mp
    convert! bnd' using 1
    rw [← Real.rpow_neg (by linarith), div_rpow_neg_eq_rpow_div (by positivity) (by positivity)]
  · apply div_le_iff₀ (by linarith [hσ.1]) |>.mpr
    rw [mul_assoc, mul_comm, mul_assoc]
    apply div_le_iff₀' (by positivity) |>.mp
    apply le_trans ?_ (by linarith [hσ.1] : 4 ≤ σ * 8)
    convert! bnd using 1; exact div_rpow_neg_eq_rpow_div (by positivity) (by positivity)
lemma ZetaUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * (5 + 8 * 2); 
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s‖ + ‖(N : ℂ) ^ (1 - s) / (1 - s)‖
    + ‖(N : ℂ) ^ (-s) / 2‖
    + ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
    ≤ C * Real.log |t| := by
  intros C N s
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, σPos, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  calc
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      ‖s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ = Real.exp A * 2 * Real.log |t| + N ^ (1 - σ) / ‖(1 - s)‖ + N ^ (-σ) / 2 +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + |t| ^ (1 - σ) * 2 +
        |t| ^ (1 - σ) + 2 * |t| * (8 * |t| ^ (-σ)) := ?_
    _ = Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * |t| ^ (1 - σ) := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * 1 := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * Real.log |t| := ?_
    _ = _ := by ring
  · simp only [add_le_add_iff_right, one_div_cpow_eq_cpow_neg]
    convert UpperBnd_aux3 (C := 2) hA hσ.1 t_gt le_rfl using 1
  · simp only [add_le_add_iff_left]; exact ZetaBnd_aux1 N (by linarith) ⟨σPos, hσ.2⟩ (by linarith)
  · simp only [norm_div, RCLike.norm_ofNat, s]
    congr <;> (convert norm_natCast_cpow_of_pos Npos _; simp)
  · have ⟨h₁, h₂, h₃⟩ := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t
    gcongr
    rw [mul_div_assoc]
    gcongr
  · ring_nf; conv => lhs; rhs; lhs; rw [mul_comm |t|]
    rw [← Real.rpow_add_one (by positivity)]; ring_nf
  · simp only [Real.log_abs, add_le_add_iff_left, mul_one]
    exact mul_le_mul_iff_right₀ (by positivity) |>.mpr <| UpperBnd_aux2 t_gt hσ.1
  · simp only [add_le_add_iff_left]
    apply mul_le_mul_iff_right₀ (by norm_num [Real.exp_pos]) |>.mpr <| logt_gt.le
lemma ZetaUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2), ‖riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| := by
  let A := (1 / 2 : ℝ)
  let C := Real.exp A * (5 + 8 * 2) 
  refine ⟨A, ⟨by norm_num, by norm_num⟩, C, (by positivity), ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, _, _, _, σPos, neOne⟩ := UpperBnd_aux ⟨by norm_num, by norm_num⟩ t_gt σ_ge
  rw [← Zeta0EqZeta Npos (by simp [σPos]) neOne]
  apply le_trans (by apply norm_add₄_le) ?_
  convert! ZetaUpperBnd' ⟨by norm_num, le_rfl⟩ t_gt ⟨σ_ge, σ_le⟩ using 1; simp
lemma norm_complex_log_ofNat (n : ℕ) : ‖(n : ℂ).log‖ = (n : ℝ).log := by
  have := Complex.ofReal_log (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [(by simp : ((n : ℝ) : ℂ) = (n : ℂ))] at this
  rw [← this, Complex.norm_of_nonneg]
  exact Real.log_natCast_nonneg n
lemma Real.log_natCast_monotone : Monotone (fun (n : ℕ) ↦ Real.log n) := by
  intro n m hnm
  cases n
  · simp only [CharP.cast_eq_zero, Real.log_zero, Real.log_natCast_nonneg]
  · apply Real.log_le_log <;> simp only [Nat.cast_add, Nat.cast_one]
    · exact Nat.cast_add_one_pos _
    · exact_mod_cast hnm
lemma Finset.Icc0_eq (N : ℕ) : Finset.Icc 0 N = {0} ∪ Finset.Icc 1 N := by
  refine Finset.ext_iff.mpr ?_
  intro a
  cases a
  · simp only [Finset.mem_Icc, le_refl, zero_le, and_self, Finset.mem_union, Finset.mem_singleton,
    nonpos_iff_eq_zero, one_ne_zero, and_true, or_false]
  · simp only [Finset.mem_Icc, le_add_iff_nonneg_left, zero_le, true_and, Finset.mem_union,
    Finset.mem_singleton, add_eq_zero, one_ne_zero, and_false, false_or]
lemma harmonic_eq_sum_Icc0_aux (N : ℕ) :
    ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = ∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹ := by
  rw [Finset.Icc0_eq, Finset.sum_union]
  · simp only [Finset.sum_singleton, CharP.cast_eq_zero, inv_zero, zero_add]
  · simp only [Finset.disjoint_singleton_left, Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero,
    zero_le, and_true, not_false_eq_true]
lemma harmonic_eq_sum_Icc0 (N : ℕ) : ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc0_aux, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
lemma DerivUpperBnd_aux1 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖
      ≤ Real.exp A * C * (Real.log |t|) ^ 2 := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have logN_pos : 0 ≤ Real.log N := Real.log_nonneg (by norm_cast)
  have fact0 {n : ℕ} (hn : n ≤ N) : n ≤ |t| := by linarith [(by exact_mod_cast hn : (n : ℝ) ≤ N)]
  have fact1 {n : ℕ} (hn : n ≤ N) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * A.exp := ZetaBnd_aux2 hA.1 σPos (fact0 hn) σ_ge
  have fact2 {n : ℕ} (hn : n ≤ N) : Real.log n ≤ Real.log |t| := by
    cases n
    · simp only [CharP.cast_eq_zero, Real.log_zero]; linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
  have fact3 (n : ℕ) (hn : n ≤ N) :
    ‖-1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖ ≤ (n : ℝ)⁻¹ * Real.exp A * (Real.log |t|) := by
    convert! mul_le_mul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) (by positivity)
    simp only [norm_mul, norm_div, norm_neg, norm_one, one_div, natCast_log, ← norm_inv, cpow_neg]
    congr; exact norm_complex_log_ofNat n
  have := norm_sum_le_of_le (Finset.range (N + 1))
    (by simp only [Finset.mem_range, Nat.lt_succ_iff]; exact fact3)
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ A.exp, mul_assoc] at this
  rw [mul_assoc]
  apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
  rw [pow_two, ← mul_assoc, Finset.range_eq_Ico, ← Finset.Icc_eq_Ico, harmonic_eq_sum_Icc0]
  apply le_trans (mul_le_mul (h₁ := harmonic_le_one_add_log (n := N)) (le_refl (Real.log |t|))
    (by linarith) (by linarith))
  apply (mul_le_mul_iff_left₀ (by linarith)).mpr
  rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
      ← one_mul <| Real.log (N: ℝ)]
  refine add_le_add logt_gt.le <| mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
  exact Real.log_le_log (by positivity) N_le_t
lemma DerivUpperBnd_aux2 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 →
    1 / 2 < σ → ‖-↑N ^ (1 - s) / (1 - s) ^ 2‖ ≤ A.exp * 2 * (1 / 3) := by
  intro N s Npos N_le_t neOne σ_gt
  dsimp only [s]
  simp_rw [norm_div, norm_neg, norm_pow, norm_natCast_cpow_of_pos Npos _,
    sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
  rw [(by ring_nf : N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ ^ 2 =
          N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ * 1 / ‖1 - (↑σ + ↑t * I)‖)]
  apply mul_le_mul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
  · rw [mul_one]; exact le_trans h (by gcongr; exact UpperBnd_aux2 t_gt hσ.1)
  · rw [inv_eq_one_div, div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
        mul_comm, ← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num), one_mul]
    apply le_trans t_gt.le ?_
    rw [← abs_neg]; convert! abs_im_le_norm (1 - (σ + t * I)); simp
  · exact mul_nonneg (Real.exp_nonneg _) (by norm_num)
theorem DerivUpperBnd_aux3 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * ↑N ^ (1 - s) / (1 - s)‖ ≤ A.exp * 2 * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
    convert le_trans h ?_ using 1
    · simp [s, norm_natCast_cpow_of_pos Npos _, N]
    · gcongr; exact UpperBnd_aux2 t_gt hσ.1
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux4 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * (N : ℂ) ^ (-s) / 2‖ ≤ A.exp * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm, RCLike.norm_ofNat]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.1
    convert le_trans h (UpperBnd_aux2 t_gt hσ.1) using 1
    simp [s, norm_natCast_cpow_of_pos Npos _, N]
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux5 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → 1 / 2 < σ →
    ‖1 * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1)‖ ≤
    1 / 3 * (2 * |t| * ↑N ^ (-σ) / σ) := by
  intro N s Npos σ_gt
  have neZero : s ≠ 0 := by
    contrapose! σ_gt
    simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re, add_im, mul_im, zero_add, zero_im, s] at σ_gt
    linarith
  have : 1 = 1 / s * s := by field_simp
  nth_rewrite 1 [this]
  rw [mul_assoc, norm_mul]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · simp only [s, norm_div, norm_one]
    apply one_div_le_one_div (norm_pos_iff.mpr neZero) (by norm_num) |>.mpr
    apply le_trans t_gt.le ?_
    convert! abs_im_le_norm (σ + t * I); simp
  · have hσ : σ ∈ Ioc 0 2 := ⟨(by linarith), hσ.2⟩
    simp only [s]
    have := ZetaBnd_aux1 N (by omega) hσ (by linarith)
    simp only [div_cpow_eq_cpow_neg] at this
    convert! this using 1; congr; funext x; ring_nf
theorem DerivUpperBnd_aux6 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    0 < N → ↑N ≤ |t| → ↑σ + ↑t * I ≠ 1 → 1 / 2 < σ →
    2 * |t| * ↑N ^ (-σ) / σ ≤ 2 * (8 * A.exp) := by
  intro N Npos N_le_t neOne σ_gt
  rw [mul_div_assoc, mul_assoc]
  apply mul_le_mul_iff_right₀ (by norm_num) |>.mpr
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.2
  apply le_trans (mul_le_mul_iff_right₀ (a := |t|) (by positivity) |>.mpr h) ?_
  rw [← mul_assoc, mul_comm _ 8, mul_assoc]
  gcongr
  convert! UpperBnd_aux2 t_gt hσ.1 using 1
  rw [mul_comm, ← Real.rpow_add_one (by positivity)]; ring_nf
lemma DerivUpperBnd_aux7_1 {x σ t : ℝ} (hx : 1 ≤ x) :
    let s := ↑σ + ↑t * I;
    ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ = |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
  have xpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have : ‖(x.log : ℂ)‖ = x.log := Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [← norm_real, this, Complex.norm_cpow_eq_rpow_re_of_pos xpos, ← Real.norm_eq_abs, ← ofReal_ofNat,
    ← ofReal_inv, ← ofReal_add, ← ofReal_sub, ← ofReal_intCast, one_div]
lemma DerivUpperBnd_aux7_2 {x σ : ℝ} (hx : 1 ≤ x) :
    |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log ≤ x ^ (-σ - 1) * x.log := by
  rw [← one_mul (x ^ (-σ - 1) * Real.log x), mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by bound)
  exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
lemma DerivUpperBnd_aux7_3 {x σ : ℝ} (xpos : 0 < x) (σnz : σ ≠ 0) :
    HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -σ) (Or.inl xpos.ne.symm)
  have h2 := h1.const_mul (1 / σ^2)
  have cancel : 1 / σ^2 * σ = 1 / σ := by field_simp
  rw [neg_mul, mul_neg, ← mul_assoc, cancel] at h2
  have h3 := Real.hasDerivAt_log xpos.ne.symm
  have h4 := HasDerivAt.mul (h1.const_mul (1 / σ)) h3
  have cancel := Real.rpow_add xpos (-σ) (-1)
  have : -σ + -1 = -σ - 1 := by rfl
  rw [← Real.rpow_neg_one x, mul_assoc (1 / σ) (x ^ (-σ)), ← cancel, this] at h4
  convert! h2.add h4 |>.neg using 1
  field_simp; ring
lemma DerivUpperBnd_aux7_3' {a σ : ℝ} (apos : 0 < a) (σnz : σ ≠ 0) :
    ∀ x ∈ Ici a, HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  intro x hx
  simp at hx
  exact DerivUpperBnd_aux7_3 (by linarith) σnz
lemma DerivUpperBnd_aux7_nonneg {a σ : ℝ} (ha : 1 ≤ a) :
    ∀ x ∈ Ioi a, 0 ≤ x ^ (-σ - 1) * Real.log x := by
  intro x hx
  simp at hx
  bound
lemma DerivUpperBnd_aux7_tendsto {σ : ℝ} (σpos : 0 < σ) :
    Tendsto (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t)) atTop (nhds 0) := by
  have h1 := tendsto_rpow_neg_atTop σpos
  have h2 := h1.const_mul (1 / σ^2)
  have h3 : Tendsto (fun t : ℝ ↦ t ^ (-σ) * Real.log t) atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_pow_atTop σ 1 σpos
    simp only [Real.rpow_one] at this
    apply Tendsto.congr' _ this
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_comm]
    apply div_rpow_eq_rpow_neg _ _ _ hx
  have h4 := h3.const_mul (1 / σ)
  have h5 := (h2.add h4).neg
  convert h5 using 1
  · ext; ring
  simp
open MeasureTheory in
lemma DerivUpperBnd_aux7_4 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ x ^ (-σ - 1) * Real.log x) (Ioi a) volume := by
  apply integrableOn_Ioi_deriv_of_nonneg' (l := 0)
  · exact DerivUpperBnd_aux7_3' (by linarith) (by linarith)
  · exact DerivUpperBnd_aux7_nonneg ha
  · exact DerivUpperBnd_aux7_tendsto σpos
open MeasureTheory in
lemma DerivUpperBnd_aux7_5 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ |(↑⌊x⌋ + (1 : ℝ) / 2 - x)| * x ^ (-σ - 1) * Real.log x)
      (Ioi a) volume := by
  simp_rw [mul_assoc]
  apply Integrable.bdd_mul (c := 1 / 2) <| DerivUpperBnd_aux7_4 σpos ha
  · exact Measurable.aestronglyMeasurable <| Measurable.abs measurable_floor_add_half_sub
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs, _root_.abs_abs]
  exact  ZetaSum_aux1_3 x
open MeasureTheory in
lemma DerivUpperBnd_aux7_integral_eq {a σ : ℝ} (ha : 1 ≤ a) (σpos : 0 < σ) :
    ∫ (x : ℝ) in Ioi a, x ^ (-σ - 1) * Real.log x =
      1 / σ^2 * a ^ (-σ) + 1 / σ * a ^ (-σ) * Real.log a := by
  convert integral_Ioi_of_hasDerivAt_of_nonneg'
    (DerivUpperBnd_aux7_3' (by linarith) (by linarith))
    (DerivUpperBnd_aux7_nonneg ha) (DerivUpperBnd_aux7_tendsto σpos) using 1
  ring
open MeasureTheory in
theorem DerivUpperBnd_aux7 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ ≤
      6 * |t| * ↑N ^ (-σ) / σ * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  have σpos : 0 < σ := lt_trans (by norm_num) σ_gt
  rw [norm_mul, (by ring : 6 * |t| * ↑N ^ (-σ) / σ * Real.log |t| = (2 * |t|) * (3 * ↑N ^ (-σ) / σ * Real.log |t|))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply le_trans (by apply norm_add_le)
    simp [abs_of_pos σpos]
    linarith [hσ.2]
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x : ℝ) in Ioi (N : ℝ), ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖
    _ = ∫ (x : ℝ) in Ioi (N : ℝ), |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact DerivUpperBnd_aux7_1 (lt_of_le_of_lt (mod_cast Npos) hx).le
    _ ≤ ∫ (x : ℝ) in Ioi (N : ℝ), x ^ (-σ - 1) * x.log := by
      apply setIntegral_mono_on _ _ (by measurability)
      · intro x hx
        exact DerivUpperBnd_aux7_2 (lt_of_le_of_lt (mod_cast Npos) hx).le
      · apply DerivUpperBnd_aux7_5 σpos (mod_cast Npos)
      apply DerivUpperBnd_aux7_4 σpos (mod_cast Npos)
    _ = 1 / σ^2 * N ^ (-σ) + 1 / σ * N ^ (-σ) * Real.log N :=
      DerivUpperBnd_aux7_integral_eq (mod_cast Npos) σpos
    _ ≤ 3 * ↑N ^ (-σ) / σ * |t|.log := by
      have h2 : 1 / σ * ↑N ^ (-σ) * Real.log ↑N ≤ ↑N ^ (-σ) / σ * Real.log |t| := calc
        _ = ↑N ^ (-σ) / σ * Real.log N := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.log_le_log (mod_cast Npos) N_le_t
      have : 2 ≤ 2 * Real.log |t| := by
        nth_rewrite 1  [← mul_one 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact logt_gt_one t_gt.le |>.le
      have h1 : 1 / σ^2 * ↑N ^ (-σ) ≤ 2 * ↑N ^ (-σ) / σ * Real.log |t| := calc
        1 / σ^2 * ↑N ^ (-σ) = (↑N ^ (-σ) / σ) * (1 / σ) := by ring
        _ ≤ ↑N ^ (-σ) / σ * (2 * Real.log |t|):= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply le_trans _ this
          exact (one_div_le σpos (by norm_num)).mpr σ_gt.le
        _ = _ := by ring
      convert! add_le_add h1 h2 using 1
      ring
lemma ZetaDerivUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * 59;
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * (Real.log n)‖ +
      ‖-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖
        ≤ C * Real.log |t| ^ 2 := by
  intros C N s
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, _, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  calc _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      ‖-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux1 hA hσ.1 t_gt (by simp : (2 : ℝ) ≤ 2)
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux2 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux3 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux4 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * |t| * N ^ (-σ) / σ) +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux5 t_gt hσ Npos σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      (6 * |t| * N ^ (-σ) / σ) * (Real.log |t|) := by
        gcongr; exact DerivUpperBnd_aux7 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      (6 * (8 * Real.exp A)) * (Real.log |t|) := by
        gcongr; convert mul_le_mul_of_nonneg_left (DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt) (by norm_num : (0 : ℝ) ≤ 3) using 1 <;> ring
    _ ≤ _ := by
      simp only [C]
      ring_nf
      rw [(by ring : A.exp * |t|.log ^ 2 * 59 = A.exp * |t|.log ^ 2 * 6 + A.exp * |t|.log ^ 2 * 51 +
        A.exp * |t|.log ^ 2 * 2)]
      nth_rewrite 1 [← mul_one A.exp]
      gcongr
      swap
      · nth_rewrite 1 [← mul_one |t|.log, (by ring : |t|.log ^ 2 = |t|.log * |t|.log)]
        gcongr
      nlinarith
lemma ZetaDerivUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2),
    ‖(deriv riemannZeta) (σ + t * I)‖ ≤ C * Real.log |t| ^ 2 := by
  obtain ⟨A, hA, _, _, _⟩ := ZetaUpperBnd
  let C := Real.exp A * 59
  refine ⟨A, hA, C, by positivity, ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, N_le_t, _, _, σPos, neOne⟩ := UpperBnd_aux hA t_gt σ_ge
  rw [← DerivZeta0EqDerivZeta Npos (by simp [σPos]) neOne]
  set N : ℕ := ⌊|t|⌋₊
  rw [(HasDerivAtZeta0 Npos (s := σ + t * I) (by simp [σPos]) neOne).deriv]
  dsimp only [riemannZeta0']
  rw [← add_assoc]
  set aa := ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)
  set bb := -(N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I)) ^ 2
  set cc := (Real.log N) * (N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I))
  set dd := (Real.log N) * (N : ℂ) ^ (-(σ + t * I)) / 2
  set ee := 1 * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1)
  set ff := (σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1) * -(Real.log x)
  rw [(by ring : aa + (bb + cc) + dd + ee + ff = aa + bb + cc + dd + ee + ff)]
  apply le_trans (by apply norm_add₆_le) ?_
  convert ZetaDerivUpperBnd' hA t_gt ⟨σ_ge, σ_le⟩
lemma Tendsto_nhdsWithin_punctured_map_add {f : ℝ → ℝ} (a x : ℝ)
    (f_mono : StrictMono f) (f_iso : Isometry f) :
    Tendsto (fun y ↦ f y + a) (𝓝[>] x) (𝓝[>] (f x + a)) := by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro v hv
  simp only [mem_nhdsWithin] at hv
  obtain ⟨u, hu, hu2, hu3⟩ := hv
  let t := {x | f x + a ∈ u}
  have : t ∩ Ioi x ∈ 𝓝[>] x := by
    simp only [mem_nhdsWithin]
    use t
    simp only [subset_inter_iff, inter_subset_left, inter_subset_right, and_self,
      and_true, t, mem_ofPred_eq]
    refine ⟨?_, by simp [hu2]⟩
    simp only [Metric.isOpen_iff, gt_iff_lt, mem_ofPred_eq] at hu ⊢
    intro x hx
    obtain ⟨ε, εpos, hε⟩ := hu (f x + a) hx
    simp only [Metric.ball, ofPred_subset_ofPred] at hε ⊢
    exact ⟨ε, εpos, fun _ hy ↦ hε (by simp [isometry_iff_dist_eq.mp f_iso, hy])⟩
  filter_upwards [this]
  intro b hb
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, t] at hb
  refine hu3 ?_
  simp only [mem_inter_iff, mem_Ioi, add_lt_add_iff_right]
  exact ⟨hb.1, f_mono hb.2⟩
lemma Tendsto_nhdsWithin_punctured_add (a x : ℝ) :
    Tendsto (fun y ↦ y + a) (𝓝[>] x) (𝓝[>] (x + a)) :=
  Tendsto_nhdsWithin_punctured_map_add a x strictMono_id isometry_id
lemma riemannZeta_isBigO_near_one_horizontal :
    (fun x : ℝ ↦ riemannZeta (1 + x)) =O[𝓝[>] 0] (fun x ↦ (1 : ℂ) / x) := by
  have : (fun w : ℂ ↦ riemannZeta (1 + w)) =O[𝓝[≠] 0] (1 / ·) := by
    have H : Tendsto (fun w ↦ w * riemannZeta (1 + w)) (𝓝[≠] 0) (𝓝 1) := by
      convert Tendsto.comp (f := fun w ↦ 1 + w) riemannZeta_residue_one ?_ using 1
      · ext w
        simp only [Function.comp_apply, add_sub_cancel_left]
      · refine tendsto_iff_comap.mpr <| map_le_iff_le_comap.mp <| Eq.le ?_
        convert Homeomorph.map_punctured_nhds_eq (Homeomorph.addLeft (1 : ℂ)) 0 using 2 <;> simp
    exact ((Asymptotics.isBigO_mul_iff_isBigO_div eventually_mem_nhdsWithin).mp <|
      Tendsto.isBigO_one ℂ H).trans <| Asymptotics.isBigO_refl ..
  exact (isBigO_comp_ofReal_nhds_ne this).mono <| nhdsGT_le_nhdsNE 0
lemma ZetaNear1BndFilter :
    (fun σ : ℝ ↦ riemannZeta σ) =O[𝓝[>](1 : ℝ)] (fun σ ↦ (1 : ℂ) / (σ - 1)) := by
  have := Tendsto_nhdsWithin_punctured_add (a := -1) (x := 1)
  simp only [add_neg_cancel, ← sub_eq_add_neg] at this
  have := riemannZeta_isBigO_near_one_horizontal.comp_tendsto this
  convert this using 1 <;> {ext; simp}
lemma ZetaNear1BndExact :
    ∃ (c : ℝ) (_ : 0 < c), ∀ (σ : ℝ) (_ : σ ∈ Ioc 1 2), ‖riemannZeta σ‖ ≤ c / (σ - 1) := by
  have := ZetaNear1BndFilter
  rw [Asymptotics.isBigO_iff] at this
  obtain ⟨c, U, hU, V, hV, h⟩ := this
  obtain ⟨T, hT, T_open, h1T⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp T_open 1 h1T
  simp only [Metric.ball] at hε
  replace hε : Ico 1 (1 + ε) ⊆ U := by
    refine subset_trans (subset_trans ?_ hε) hT
    intro x hx
    simp only [mem_Ico] at hx
    simp only [dist, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let W := Icc (1 + ε) 2
  have W_compact : IsCompact {ofReal z | z ∈ W} :=
    IsCompact.image isCompact_Icc continuous_ofReal
  have cont : ContinuousOn riemannZeta {ofReal z | z ∈ W} := by
    apply HasDerivAt.continuousOn (f' := (deriv riemannZeta))
    intro σ hσ
    exact (differentiableAt_riemannZeta (by contrapose! hσ; simp [W, hσ, εpos])).hasDerivAt
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn W_compact cont
  let C' := max (C + 1) 1
  replace hC : ∀ (σ : ℝ), σ ∈ W → ‖riemannZeta σ‖ < C' := by
    intro σ hσ
    simp only [lt_max_iff, C']
    have := hC σ
    simp only [mem_ofPred_eq, ofReal_inj, exists_eq_right] at this
    exact Or.inl <| lt_of_le_of_lt (this hσ) (by norm_num)
  have Cpos : 0 < C' := by simp [C']
  use max (2 * C') c, (by simp [Cpos])
  intro σ ⟨σ_ge, σ_le⟩
  by_cases hσ : σ ∈ U ∩ V
  · simp only [← h, mem_ofPred_eq] at hσ
    apply le_trans hσ ?_
    norm_cast
    have : 0 ≤ 1 / (σ - 1) := by apply one_div_nonneg.mpr; linarith
    simp only [Real.norm_eq_abs, abs_eq_self.mpr this, mul_div, mul_one]
    exact div_le_div₀ (by simp [Cpos.le]) (by simp) (by linarith) (by rfl)
  · replace hσ : σ ∈ W := by
      simp only [mem_inter_iff, hV σ_ge, and_true] at hσ
      simp only [mem_Icc, σ_le, and_true, W]
      contrapose! hσ; exact hε ⟨σ_ge.le, hσ⟩
    apply le_trans (hC σ hσ).le ((le_div_iff₀ (by linarith)).mpr ?_)
    rw [le_max_iff, mul_comm 2]; exact Or.inl <| mul_le_mul_of_nonneg_left (by linarith) Cpos.le
lemma norm_zeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖riemannZeta (1 + x) ^ 3 * riemannZeta (1 + x + I * y) ^ 4 * riemannZeta (1 + x + 2 * I * y)‖ ≥ 1 := by
  have h₀ : 1 < ( 1 + x : ℂ).re := by simp[hx]
  have h₁ : 1 < (1 + x + I * y).re := by simp [hx]
  have h₂ : 1 < (1 + x + 2 * I * y).re := by simp [hx]
  simpa only [one_pow, norm_mul, norm_pow, DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta, h₀, h₁, h₂] using
    DirichletCharacter.norm_LSeries_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
theorem ZetaLowerBound1_aux1 {σ t : ℝ} (this : 1 ≤ ‖riemannZeta σ‖ ^ (3 : ℝ) * ‖riemannZeta (σ + I * t)‖ ^ (4 : ℝ) * ‖riemannZeta (σ + 2 * I * t)‖) :
  ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) * ‖riemannZeta (σ + t * I)‖ ≥ 1 := by
  use (one_le_pow_iff_of_nonneg (by bound) four_ne_zero).1 (by_contra (this.not_gt ∘ ?_))
  simp_rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num [mul_right_comm, mul_comm (t : ℂ), mul_pow]
lemma ZetaLowerBound1 {σ t : ℝ} (σ_gt : 1 < σ) :
    ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) * ‖riemannZeta (σ + t * I)‖ ≥ 1 := by
  have := norm_zeta_product_ge_one (x := σ - 1) (by linarith) t
  simp_rw [ge_iff_le, norm_mul, norm_pow, ofReal_sub, ofReal_one, add_sub_cancel, ← Real.rpow_natCast]
    at this
  apply ZetaLowerBound1_aux1 this
lemma ZetaLowerBound2 {σ t : ℝ} (σ_gt : 1 < σ) :
    1 / (‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4)) ≤ ‖riemannZeta (σ + t * I)‖ := by
  have := ZetaLowerBound1 (t := t) σ_gt
  exact (div_le_iff₀' (pos_of_mul_pos_left (one_pos.trans_le this) (norm_nonneg _) ) ).mpr this
theorem ZetaLowerBound3_aux1 (A : ℝ) (ha : A ∈ Ioc 0 (1 / 2)) (t : ℝ)
  (ht_2 : 3 < |2 * t|) : 0 < A / Real.log |2 * t| := by
  exact div_pos ha.1 <| Real.log_pos (by linarith)
theorem ZetaLowerBound3_aux2 {C : ℝ}
  {σ t : ℝ}
  (ζ_2t_bound : ‖riemannZeta (σ + (2 * t) * I)‖ ≤ C * Real.log |2 * t|) :
  ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤ (C * Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
  bound
theorem ZetaLowerBound3_aux3 (C : ℝ) (c_near : ℝ) {σ : ℝ} (t : ℝ) (σ_gt : 1 < σ) :
  c_near ^ ((3 : ℝ) / 4) * ((-1 + σ) ^ ((3 : ℝ) / 4))⁻¹ * C ^ ((1 : ℝ) / 4) * Real.log |t * 2| ^ ((1 : ℝ) / 4) =
    c_near ^ ((3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * Real.log |t * 2| ^ ((1 : ℝ) / 4) * (-1 + σ) ^ (-(3 : ℝ) / 4) := by
  exact (symm) (.trans (by rw [neg_div, Real.rpow_neg (by linarith)]) (by ring))
theorem ZetaLowerBound3_aux4 (C : ℝ) (hC : 0 < C)
  (c_near : ℝ) (hc_near : 0 < c_near) {σ : ℝ} (t : ℝ) (ht : 3 < |t|)
  (σ_gt : 1 < σ)
   :
  0 < c_near ^ ((3 : ℝ) / 4) * (σ - 1) ^ (-(3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * Real.log |2 * t| ^ ((1 : ℝ) / 4) := by
  match sub_pos.mpr σ_gt with | S => match Real.log_pos (by simp; linarith : abs (2 *t) > 1) with | S => positivity
theorem ZetaLowerBound3_aux5
  {σ : ℝ} (t : ℝ)
  (this : ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) * ‖riemannZeta (σ + t * I)‖ ≥ 1) :
  0 < ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) :=
  pos_of_mul_pos_left (this.trans_lt' zero_lt_one) (norm_nonneg _)
lemma ZetaLowerBound3 :
    ∃ c > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    c * (σ - 1) ^ ((3 : ℝ) / 4) / (Real.log |t|) ^ ((1 : ℝ) / 4) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨A, ha, C, hC, h_upper⟩ := ZetaUpperBnd
  obtain ⟨c_near, hc_near, h_near⟩ := ZetaNear1BndExact
  use 1 / (c_near ^ ((3 : ℝ) / 4) * (2 * C) ^ ((1 : ℝ) / 4)), by positivity
  intro σ hσ t ht
  obtain ⟨σ_gt, σ_le⟩ := hσ
  have lower := ZetaLowerBound2 (t := t) σ_gt
  apply le_trans _ lower
  have ζ_σ_bound : ‖riemannZeta σ‖ ≤ c_near / (σ - 1) := by
    exact h_near σ ⟨σ_gt, σ_le⟩
  have ht_2 : 3 < |2 * t| := by simp only [abs_mul, Nat.abs_ofNat]; linarith
  have σ_in_range : σ ∈ Icc (1 - A / Real.log |2 * t|) 2 := by
    constructor
    · 
      have : 0 < A / Real.log |2 * t| := by
        exact ZetaLowerBound3_aux1 A ha t ht_2
      nlinarith
    · exact σ_le
  have ζ_2t_bound := h_upper σ (2 * t) ht_2 σ_in_range
  have denom_bound : ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤
      (c_near / (σ - 1)) ^ ((3 : ℝ) / 4) * (C * Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
    apply mul_le_mul
    · apply Real.rpow_le_rpow (norm_nonneg _) ζ_σ_bound (by norm_num)
    · apply ZetaLowerBound3_aux2
      convert ζ_2t_bound
      norm_cast
    · apply Real.rpow_nonneg (norm_nonneg _)
    · apply Real.rpow_nonneg (div_nonneg (by linarith) (by linarith))
  have : (c_near / (σ - 1)) ^ ((3 : ℝ) / 4) * (C * Real.log |2 * t|) ^ ((1 : ℝ) / 4) =
         c_near ^ ((3 : ℝ) / 4) * (σ - 1) ^ (-(3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * (Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
    rw [Real.div_rpow (by linarith) (by linarith), Real.mul_rpow (by linarith) (Real.log_nonneg (by linarith))]
    ring_nf
    exact ZetaLowerBound3_aux3 _ _ _ σ_gt
  rw [this] at denom_bound
  have pos_left : 0 < c_near ^ ((3 : ℝ) / 4) * (σ - 1) ^ (-(3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * (Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
    apply ZetaLowerBound3_aux4 C hC c_near hc_near t ht σ_gt
  have pos_right : 0 < ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by
    apply ZetaLowerBound3_aux5 _ <| ZetaLowerBound1 (t := t) σ_gt
  use (div_le_div_of_nonneg_left zero_le_one pos_right denom_bound).trans' ?_
  simp_rw [abs_mul, abs_two, neg_div, Real.rpow_neg (sub_pos.2 σ_gt).le] at *
  have hlog : 0 < Real.log |t| := Real.log_pos <| ht.trans' <| by norm_num
  have : 0 < Real.log |t| ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlog _
  have hlog2 : 0 < Real.log (2 * |t|) := Real.log_pos <| ht_2.trans' <| by norm_num
  have : 0 < Real.log (2 * |t|) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlog2 (1 / 4)
  field_simp
  rw [Real.mul_rpow two_pos.le hC.le]
  move_mul [C ^ (1 / 4)]
  rw [mul_le_mul_iff_left₀]
  swap
  · positivity
  rw [← Real.mul_rpow two_pos.le hlog.le]
  apply Real.rpow_le_rpow hlog2.le ?_ (by norm_num)
  rw [← Real.log_rpow (ht.trans' (by norm_num))]
  apply Real.log_le_log (ht_2.trans' (by norm_num))
  rw [Real.rpow_two, sq]
  gcongr
  exact ht.trans' (by norm_num) |>.le
lemma ZetaInvBound1 {σ t : ℝ} (σ_gt : 1 < σ) :
    1 / ‖riemannZeta (σ + t * I)‖ ≤ ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by
  apply (div_le_iff₀ ?_).mpr
  · apply (Real.rpow_le_rpow_iff (z := 4) (by norm_num) ?_ (by norm_num)).mp
    · simp only [Real.one_rpow]
      rw [Real.mul_rpow, Real.mul_rpow, ← Real.rpow_mul, ← Real.rpow_mul]
      · simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          IsUnit.div_mul_cancel, Real.rpow_one]
        conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm]
        rw [← mul_assoc]
        have := norm_zeta_product_ge_one (x := σ - 1) (by linarith) t
        simp_rw [ge_iff_le, norm_mul, norm_pow, ofReal_sub, ofReal_one, add_sub_cancel, ← Real.rpow_natCast] at this
        convert this using 3 <;> ring_nf
      any_goals ring_nf
      any_goals apply norm_nonneg
      any_goals apply Real.rpow_nonneg <| norm_nonneg _
      apply mul_nonneg <;> apply Real.rpow_nonneg <| norm_nonneg _
    · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> simp [Real.rpow_nonneg]
  · have s_ne_one : σ + t * I ≠ 1 := by
      contrapose! σ_gt; apply le_of_eq; apply And.left; simpa [Complex.ext_iff] using σ_gt
    simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma Ioi_union_Iio_mem_cocompact {a : ℝ} (ha : 0 ≤ a) : Ioi (a : ℝ) ∪ Iio (-a : ℝ) ∈ cocompact ℝ := by
  simp only [Filter.mem_cocompact]
  use Icc (-a) a
  constructor
  · exact isCompact_Icc
  · rw [@compl_subset_iff_union, ← union_assoc, Icc_union_Ioi_eq_Ici, union_comm, Iio_union_Ici]
    linarith
lemma lt_abs_mem_cocompact {a : ℝ} (ha : 0 ≤ a) : {t | a < |t|} ∈ cocompact ℝ := by
  convert Ioi_union_Iio_mem_cocompact ha using 1; ext t
  simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
lemma ZetaInvBound2 :
    ∃ C > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (σ - 1) ^ (-(3 : ℝ) / 4) * (Real.log |t|) ^ ((1 : ℝ) / 4) := by
  obtain ⟨A, ha, C, hC, h⟩ := ZetaUpperBnd
  obtain ⟨c, hc, h_inv⟩ := ZetaNear1BndExact
  refine ⟨(2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4), by positivity, ?_⟩
  intro σ hσ t t_gt
  obtain ⟨σ_gt, σ_le⟩ := hσ
  have ht' : 3 < |2 * t| := by simp only [abs_mul, Nat.abs_ofNat]; linarith
  have hnezero: ((σ - 1) / c) ^ (-3 / 4 : ℝ) ≠ 0 := by
    have : (σ - 1) / c ≠ 0 := ne_of_gt <| div_pos (by linarith) hc
    contrapose! this
    rwa [Real.rpow_eq_zero (div_nonneg (by linarith) hc.le) (by norm_num)] at this
  calc
    _ ≤ ‖‖riemannZeta σ‖ ^ (3 / 4 : ℝ) * ‖riemannZeta (↑σ + 2 * ↑t * I)‖ ^ (1 / 4 : ℝ)‖ := ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4 : ℝ) * ‖riemannZeta (↑σ + 2 * ↑t * I)‖ ^ (1 / 4 : ℝ)‖ := ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) * (Real.log |2 * t|) ^ (1 / 4 : ℝ)‖ := ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) * (Real.log (|t| ^ 2)) ^ (1 / 4 : ℝ)‖ := ?_
    _ = ‖((σ - 1)) ^ (-3 / 4 : ℝ) * c ^ (3 / 4 : ℝ) * (C ^ (1 / 4 : ℝ) * (Real.log (|t| ^ 2)) ^ (1 / 4 : ℝ))‖ := ?_
    _ = ‖((σ - 1)) ^ (-3 / 4 : ℝ) * c ^ (3 / 4 : ℝ) * ((2 * C) ^ (1 / 4 : ℝ) * Real.log |t| ^ (1 / 4 : ℝ))‖ := ?_
    _ = _ := ?_
  · simp only [norm_mul]
    convert ZetaInvBound1 σ_gt using 2
    <;> exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
  · have bnd1: ‖riemannZeta σ‖ ^ (3 / 4 : ℝ) ≤ ((σ - 1) / c) ^ (-(3 : ℝ) / 4) := by
      have : ((σ - 1) / c) ^ (-(3 : ℝ) / 4) = (((σ - 1) / c) ^ (-1 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul ?_]
        · ring_nf
        · exact div_nonneg (by linarith) hc.le
      rw [this]
      apply Real.rpow_le_rpow (by simp [norm_nonneg]) ?_ (by norm_num)
      convert! h_inv σ ⟨σ_gt, σ_le⟩ using 1; simp [Real.rpow_neg_one, inv_div]
    simp only [norm_mul]
    apply (mul_le_mul_iff_left₀ ?_).mpr
    · convert! bnd1 using 1
      · exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
      · exact abs_eq_self.mpr <| Real.rpow_nonneg (div_nonneg (by linarith) hc.le) _
    · apply lt_iff_le_and_ne.mpr ⟨(by simp), ?_⟩
      have : riemannZeta (↑σ + 2 * ↑t * I) ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
      symm; exact fun h2 ↦ this (by simpa using h2)
  · replace h := h σ (2 * t) (by simpa using ht') ⟨?_, σ_le⟩
    · have : 0 ≤ Real.log |2 * t| := Real.log_nonneg (by linarith)
      conv => rhs; rw [mul_assoc, ← Real.mul_rpow hC.le this]
      rw [norm_mul, norm_mul]
      conv => rhs; rhs; rw [Real.norm_rpow_of_nonneg <| mul_nonneg hC.le this]
      conv => lhs; rhs; rw [Real.norm_rpow_of_nonneg <| norm_nonneg _]
      apply (mul_le_mul_iff_right₀ ?_).mpr
      · apply Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        convert h using 1
        · simp
        · rw [Real.norm_eq_abs, abs_eq_self.mpr <| mul_nonneg hC.le this]
      · simpa only [Real.norm_eq_abs, abs_pos]
    · linarith [(div_nonneg ha.1.le (Real.log_nonneg (by linarith)) : 0 ≤ A / Real.log |2 * t|)]
  · simp only [Real.log_abs, norm_mul]
    apply (mul_le_mul_iff_right₀ ?_).mpr
    · rw [← Real.log_abs, Real.norm_rpow_of_nonneg <| Real.log_nonneg (by linarith)]
      have : 1 ≤ |(|t| ^ 2)| := by
        simp only [_root_.sq_abs, _root_.abs_pow, one_le_sq_iff_one_le_abs]
        linarith
      conv => rhs; rw [← Real.log_abs, Real.norm_rpow_of_nonneg <| Real.log_nonneg this]
      apply Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      · rw [Real.norm_eq_abs, abs_eq_self.mpr <| Real.log_nonneg (by linarith)]
        rw [abs_eq_self.mpr <| Real.log_nonneg this, abs_mul, Real.log_abs, Nat.abs_ofNat]
        apply Real.log_le_log (mul_pos (by norm_num) (by linarith)) (by nlinarith)
    · apply mul_pos (abs_pos.mpr hnezero) (abs_pos.mpr ?_)
      have : C ≠ 0 := ne_of_gt hC
      contrapose! this; rwa [Real.rpow_eq_zero (by linarith) (by norm_num)] at this
  · have : (-3 : ℝ) / 4 = -((3 : ℝ)/ 4) := by norm_num
    simp only [norm_mul, mul_eq_mul_right_iff, this, ← mul_assoc]; left; left
    conv => lhs; rw [Real.div_rpow (by linarith) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, norm_mul]
  · simp only [Real.log_pow, Nat.cast_ofNat, norm_mul, Real.norm_eq_abs]
    congr! 1
    rw [Real.mul_rpow (by norm_num) hC.le, Real.mul_rpow (by norm_num) <|
        Real.log_nonneg (by linarith), abs_mul, abs_mul, ← mul_assoc, mul_comm _ |2 ^ (1 / 4)|]
  · simp only [norm_mul, Real.norm_eq_abs]
    have : (2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4) =
      |(2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4)| := by
      rw [abs_eq_self.mpr (by apply mul_nonneg <;> (apply Real.rpow_nonneg; linarith))]
    rw [this, abs_mul, abs_eq_self.mpr (by apply Real.rpow_nonneg; linarith), abs_eq_self.mpr (by positivity),
      abs_eq_self.mpr (by positivity), abs_eq_self.mpr (by apply Real.rpow_nonneg (Real.log_nonneg (by linarith)))]
    ring_nf
lemma deriv_fun_re {t : ℝ} {f : ℂ → ℂ} (diff : ∀ (σ : ℝ), DifferentiableAt ℂ f (↑σ + ↑t * I)) :
    (deriv fun {σ₂ : ℝ} ↦ f (σ₂ + t * I)) = fun (σ : ℝ) ↦ deriv f (σ + t * I) := by
  ext σ
  have := deriv_comp (h := fun (σ : ℝ) ↦ σ + t * I) (h₂ := f) σ (diff σ) ?_
  · have hd : deriv ((↑) : ℝ → ℂ) σ = 1 := Complex.ofRealCLM.hasDerivAt.deriv
    simp only [deriv_add_const', hd, mul_one] at this
    exact this
  · apply DifferentiableAt.add_const _ <| differentiableAt_ofReal σ
lemma Zeta_eq_int_derivZeta {σ₁ σ₂ t : ℝ} (t_ne_zero : t ≠ 0) :
    (∫ σ in σ₁..σ₂, (deriv riemannZeta) (σ + t * I)) = riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I) := by
  have diff : ∀ (σ : ℝ), DifferentiableAt ℂ riemannZeta (σ + t * I) := by
    intro σ
    refine differentiableAt_riemannZeta ?_
    contrapose! t_ne_zero; apply And.right; simpa [Complex.ext_iff] using t_ne_zero
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact deriv_fun_re diff
  · intro s _
    apply DifferentiableAt.comp
    · exact (diff s).restrictScalars ℝ
    · exact DifferentiableAt.add_const (c := t * I) <| differentiableAt_ofReal _
  · apply ContinuousOn.comp (g := (deriv riemannZeta)) ?_ ?_ (mapsTo_image _ _)
    · apply HasDerivAt.continuousOn (f' := deriv <| (deriv riemannZeta))
      intro x hx
      apply hasDerivAt_deriv_iff.mpr
      replace hx : x ≠ 1 := by
        contrapose! hx
        simp only [hx, mem_image, Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im, not_exists,
          not_and]
        exact fun _ _ _ ↦ t_ne_zero
      exact differentiableAt_deriv_riemannZeta hx
    · exact continuous_ofReal.continuousOn.add continuousOn_const
lemma Zeta_diff_Bnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ₁ σ₂ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : 1 - A / Real.log |t| ≤ σ₁) (_ : σ₂ ≤ 2) (_ : σ₁ < σ₂),
    ‖riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I)‖ ≤  C * Real.log |t| ^ 2 * (σ₂ - σ₁) := by
  obtain ⟨A, hA, C, Cpos, hC⟩ := ZetaDerivUpperBnd
  refine ⟨A, hA, C, Cpos, ?_⟩
  intro σ₁ σ₂ t t_gt σ₁_ge σ₂_le σ₁_lt_σ₂
  have t_ne_zero : t ≠ 0 := by contrapose! t_gt; simp only [t_gt, abs_zero, Nat.ofNat_nonneg]
  rw [← Zeta_eq_int_derivZeta t_ne_zero]
  convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  · congr; rw [_root_.abs_of_nonneg (by linarith)]
  · intro σ hσ; rw [uIoc_of_le σ₁_lt_σ₂.le, mem_Ioc] at hσ
    exact hC σ t t_gt ⟨le_trans σ₁_ge hσ.1.le, le_trans hσ.2 σ₂_le⟩
lemma ZetaInvBnd_aux' {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| < Real.log |t| ^ (9 : ℝ) := by
  nth_rewrite 1 [← Real.rpow_one <| Real.log |t|]
  exact mod_cast Real.rpow_lt_rpow_left_iff (y := 1) (z := 9) logt_gt_one |>.mpr (by norm_num)
lemma ZetaInvBnd_aux {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| ≤ Real.log |t| ^ (9 : ℝ) :=
    ZetaInvBnd_aux' logt_gt_one |>.le
lemma ZetaInvBnd_aux2 {A C₁ C₂ : ℝ} (Apos : 0 < A) (C₁pos : 0 < C₁) (C₂pos : 0 < C₂)
    (hA : A ≤ 1 / 2 * (C₁ / (C₂ * 2)) ^ (4 : ℝ)) :
    0 < (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹ := by
  simp only [inv_pos, sub_pos]
  apply div_lt_iff₀ (by positivity) |>.mp
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_assoc]
  apply lt_div_iff₀' (by positivity) |>.mp
  nth_rewrite 1 [← Real.rpow_one A]
  rw [← Real.rpow_add (by positivity)]
  norm_num
  apply Real.rpow_lt_rpow_iff (z := 4) (by positivity) (by positivity) (by positivity) |>.mp
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  apply lt_of_le_of_lt hA
  rw [div_mul_comm, mul_one, Real.rpow_ofNat]
  apply half_lt_self
  positivity
lemma ZetaInvBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) (1 + A / (Real.log |t|) ^ (9 : ℝ))),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (Real.log |t|) ^ (7 : ℝ) := by
  obtain ⟨C', C'pos, hC₁⟩ := ZetaInvBound2
  obtain ⟨A', hA', C₂, C₂pos, hC₂⟩ := Zeta_diff_Bnd
  set C₁ := 1 / C'
  let A := min A' <| (1 / 2 : ℝ) * (C₁ / (C₂ * 2)) ^ (4 : ℝ)
  have Apos : 0 < A := by have := hA'.1; positivity
  have Ale : A ≤ 1 / 2 := by dsimp only [A]; apply min_le_iff.mpr; left; exact hA'.2
  set C := (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹
  have Cpos : 0 < C := by
    refine ZetaInvBnd_aux2 (by positivity) (by positivity) (by positivity) ?_
    apply min_le_right
  refine ⟨A, ⟨Apos, by linarith [hA'.2]⟩ , C, Cpos, ?_⟩
  intro σ t t_gt hσ
  have logt_gt_one := logt_gt_one t_gt.le
  have σ_ge : 1 - A / Real.log |t| ≤ σ := by
    apply le_trans ?_ hσ.1
    suffices A / Real.log |t| ^ (9 : ℝ) ≤ A / Real.log |t| by linarith
    exact div_le_div₀ Apos.le (by rfl) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  obtain ⟨_, _, neOne⟩ := UpperBnd_aux ⟨Apos, Ale⟩ t_gt σ_ge
  set σ' := 1 + A / Real.log |t| ^ (9 : ℝ)
  have σ'_gt : 1 < σ' := by simp only [σ', lt_add_iff_pos_right]; positivity
  have σ'_le : σ' ≤ 2 := by
    simp only [σ']
    suffices A / Real.log |t| ^ (9 : ℝ) < 1 by linarith
    apply div_lt_one (by positivity) |>.mpr
    exact lt_trans₄ (by linarith) logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
  set s := σ + t * I
  set s' := σ' + t * I
  by_cases h0 : ‖riemannZeta s‖ ≠ 0
  swap
  · simp only [ne_eq, not_not] at h0; simp only [h0, div_zero]; positivity
  apply div_le_iff₀ (by positivity) |>.mpr <| div_le_iff₀' (by positivity) |>.mp ?_
  have pos_aux : 0 < (σ' - 1) := by linarith
  calc
    _ ≥ ‖riemannZeta s'‖ - ‖riemannZeta s - riemannZeta s'‖ := ?_
    _ ≥ C₁ * (σ' - 1) ^ ((3 : ℝ)/ 4) * Real.log |t|  ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ 2 * (σ' - σ) := ?_
    _ ≥ C₁ * (A / Real.log |t| ^ (9 : ℝ)) ^ ((3 : ℝ)/ 4) * Real.log |t| ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ (2 : ℝ) * 2 * A / Real.log |t| ^ (9 : ℝ) := ?_
    _ ≥ C₁ * A ^ ((3 : ℝ)/ 4) * Real.log |t| ^ (-7 : ℝ) - C₂ * 2 * A * Real.log |t| ^ (-7 : ℝ) := ?_
    _ = (C₁ * A ^ ((3 : ℝ)/ 4) - C₂ * 2 * A) * Real.log |t| ^ (-7 : ℝ) := by ring
    _ ≥ _ := ?_
  · apply ge_iff_le.mpr
    convert norm_sub_norm_le (a := riemannZeta s') (b := riemannZeta s' - riemannZeta s) using 1
    · rw [(by simp : riemannZeta s' - riemannZeta s = -(riemannZeta s - riemannZeta s'))]; simp only [norm_neg]
    · simp
  · apply sub_le_sub
    · have := one_div_le ?_ (by positivity) |>.mp <| hC₁ ⟨σ'_gt, σ'_le⟩ t t_gt
      · convert this using 1
        rw [one_div, mul_inv_rev, mul_comm, mul_inv_rev, mul_comm _ C'⁻¹]
        simp only [one_div C', C₁]
        congr <;> (rw [← Real.rpow_neg (by linarith), neg_div]); rw [neg_neg]
      · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
    · rw [(by simp : riemannZeta s - riemannZeta s' = -(riemannZeta s' - riemannZeta s)), norm_neg]
      refine hC₂ σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ; exact hσ.2
      apply le_trans ?_ hσ.1
      rw [tsub_le_iff_right, ← add_sub_right_comm, le_sub_iff_add_le, add_le_add_iff_left]
      exact div_le_div₀ hA'.1.le (by simp [A]) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  · apply sub_le_sub (by simp only [add_sub_cancel_left, σ']; exact_mod_cast le_rfl) ?_
    rw [mul_div_assoc, mul_assoc _ 2 _]
    apply mul_le_mul (by exact_mod_cast le_rfl) ?_ (by linarith [hσ.2]) (by positivity)
    suffices h : σ' + (1 - A / Real.log |t| ^ (9 : ℝ)) ≤ (1 + A / Real.log |t| ^ (9 : ℝ)) + σ by
      simp only [tsub_le_iff_right]
      convert! le_sub_right_of_add_le h using 1; ring_nf
    exact add_le_add (by linarith) (by linarith [hσ.1])
  · simp_rw [tsub_le_iff_right, div_eq_mul_inv _ (Real.log |t| ^ (9 : ℝ))]
    rw [← Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
    conv => rhs; lhs; rw [mul_assoc, ← Real.rpow_add (by positivity)]
    rw [(by ring : C₂ * Real.log |t| ^ (2 : ℝ) * A * Real.log |t| ^ (-9 : ℝ) * 2 = C₂ * (Real.log |t| ^ (2 : ℝ) * Real.log |t| ^ (-9 : ℝ) ) * A * 2)]
    rw [← Real.rpow_add (by positivity)]; norm_num; group; exact le_rfl
  · apply div_le_iff₀ (by positivity) |>.mpr
    conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm C, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have := inv_inv C ▸ mul_inv_cancel₀ (a := C⁻¹) (by positivity) |>.symm.le
    simpa [C] using this
lemma ZetaLowerBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (c : ℝ) (_ : 0 < c),
    ∀ (σ : ℝ)
    (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) 1),
    c / (Real.log |t|) ^ (7 : ℝ) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨C₁, C₁pos, hC₁⟩ := ZetaLowerBound3
  obtain ⟨A', hA', C₂, C₂pos, hC₂⟩ := Zeta_diff_Bnd
  let A := min A' ((C₁ / (4 * C₂)) ^ 4)
  have hA : A ∈ Ioc 0 (1 / 2) :=
    ⟨lt_min hA'.1 (by positivity), (min_le_left A' _).trans hA'.2⟩
  let C := C₁ * A ^ ((3:ℝ) /4) - 2 * C₂ * A
  have hc_pos : 0 < C := by
    have:= A.rpow_le_rpow hA.1.le (min_le_right _ _) (inv_pos.mpr four_pos).le
    erw [Real.pow_rpow_inv_natCast (div_pos C₁pos (mul_pos four_pos C₂pos)).le four_ne_zero,
      le_div_iff₀ (mul_pos four_pos C₂pos)] at this
    norm_num [mul_assoc, C, mul_left_comm, C₂pos, hA.1,
      (mul_le_mul_of_nonneg_right this (A.rpow_nonneg hA.1.le _)).trans_lt', ←A.rpow_add]
  refine ⟨A, hA, C, hc_pos, fun σ t L ⟨σ_low_bound, σ_le_one⟩=>?_⟩
  let σ' := 1 + A / Real.log |t| ^  (9 : ℝ)
  have triangular :  ‖riemannZeta (σ + t * I)‖ ≥  ‖riemannZeta (σ' + t * I)‖ -  ‖riemannZeta (σ + t * I) - riemannZeta (σ' + t * I)‖ := by
    apply sub_le_iff_le_add.mpr.comp (sub_sub_self @_ (@_ : ℂ)▸norm_sub_le _ _).trans
      (by rw [add_comm])
  have one_leLogT : 1 ≤ Real.log |t| := (logt_gt_one L.le).le
  have one_half_le_log_pow : 1 / 2 ≤ Real.log |t| ^ 9 :=
    one_half_lt_one.le.trans <| one_le_pow₀ one_leLogT
  have σ'_ge : 1 ≤ σ' := by
    simp_all only [gt_iff_lt, mem_Ioc, Real.log_abs, one_div, and_imp, tsub_le_iff_right,
      lt_inf_iff, div_pos_iff_of_pos_left, Nat.ofNat_pos, mul_pos_iff_of_pos_left, pow_pos,
      and_self, inf_le_iff, true_or, sub_pos, mem_Ico, and_true, ofReal_add, ofReal_one,
      ofReal_div, ge_iff_le, le_add_iff_nonneg_right, A, C, σ']
    apply div_nonneg
    · apply le_min
      · linarith
      · have : (C₁ / (4 * C₂)) ^ 4 = ((C₁ / (4 * C₂)) ^ 2) ^ 2 := by ring
        rw [this]
        apply sq_nonneg
    · positivity
  have right_sub :  -‖riemannZeta (σ + t * I) -  riemannZeta (σ' + t * I)‖ ≥ - C₂ * Real.log |t| ^ 2 * (σ' - σ) := by
    change - C₂ * Real.log |t| ^ 2 * (σ' - σ) ≤ -‖riemannZeta (σ + t * I) -  riemannZeta (σ' + t * I)‖
    have := hC₂ σ σ' t L ?_ ?_ ?_
    · convert! neg_le_neg this using 1
      · ring
      · congr! 1
        have : riemannZeta (↑σ + ↑t * I) - riemannZeta (↑σ' + ↑t * I) =
            - (riemannZeta (↑σ' + ↑t * I) - riemannZeta (↑σ + ↑t * I)) := by ring
        rw [this, norm_neg]
    · have : 1 - A' / Real.log |t| ≤ (1 : ℝ) - A / (Real.log |t|) ^ (9 : ℝ) := by
        gcongr
        · exact hA'.1.le
        · bound
        · rw [← Real.rpow_one (Real.log |t|), ← Real.rpow_mul (by linarith), one_mul]
          exact Real.rpow_le_rpow_of_exponent_le one_leLogT Nat.one_le_ofNat
      linarith
    · have : σ' ≤ 1 + A := by
        simp_all only [gt_iff_lt, mem_Ioc, Real.log_abs, one_div, and_imp, tsub_le_iff_right,
          lt_inf_iff, div_pos_iff_of_pos_left, Nat.ofNat_pos, mul_pos_iff_of_pos_left, pow_pos,
          and_self, inf_le_iff, true_or, sub_pos, mem_Ico, and_true, ofReal_add, ofReal_one,
          ofReal_div, ge_iff_le, le_add_iff_nonneg_right, add_le_add_iff_left, le_inf_iff,
          σ', A, C]
        have : 1 ≤ Real.log t ^ (9 : ℝ) := Real.one_le_rpow one_leLogT (Nat.ofNat_nonneg' 9)
        refine ⟨?_, ?_⟩
        · rw [← min_div_div_right]
          · rw [min_le_iff]
            left
            bound
          · exact le_trans (zero_le_one) this
        · rw [← min_div_div_right]
          · rw [min_le_iff]
            right
            bound
          · exact le_trans (zero_le_one) this
      · bound [hA.2]
    · linarith
  have right' : -‖riemannZeta (σ + t * I) -  riemannZeta (σ' + t * I)‖   ≥ - C₂ * 2 * A / Real.log |t| ^ 7 := by
    have := (abs t).log_pos (by bound)
    refine right_sub.trans' ((div_le_iff₀ (pow_pos this 7)).2 @?_|>.trans
      (mul_le_mul_of_nonpos_left (sub_le_sub_left σ_low_bound (1+_) )
        (by ·linear_combination C₂*this*(.log |t|))))
    exact (mod_cast (by linear_combination (2 *_* A) *div_self ↑(pow_pos this 09).ne'))
  have left_sub : ‖riemannZeta (σ' + t * I)‖ ≥ C₁ * (σ' - 1) ^ ((3:ℝ) /4) / Real.log |t| ^ 4 := by
    use (hC₁ ⟨lt_add_of_pos_right (1) (by bound[hA.1]),
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans (?_)))⟩ t L).trans' ?_
    · norm_num only [one_mul, Real.rpow_ofNat, one_half_le_log_pow]
    · simp_all only [gt_iff_lt, mem_Ioc, lt_inf_iff, div_pos_iff_of_pos_left, Nat.ofNat_pos,
        mul_pos_iff_of_pos_left, pow_pos, and_self, inf_le_iff, true_or, sub_pos, mem_Ico,
        ofReal_add, ofReal_one, ofReal_div, ge_iff_le, le_add_iff_nonneg_right, neg_mul,
        neg_le_neg_iff, add_sub_cancel_left, σ', A, C]
      gcongr
      have :  Real.log |t| ^ ((1 : ℝ) / 4) ≤ Real.log |t| ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_leLogT (by norm_num)
      exact_mod_cast this
  have left' : ‖riemannZeta (σ' + t * I)‖ ≥ C₁ * A ^ ((3:ℝ) /4) / Real.log |t| ^ 7 := by
    contrapose! hC₁
    use σ', ⟨lt_add_of_pos_right 1<|by bound[hA'.1],
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans ?_))⟩, t, L, hC₁.trans_le ?_
    · norm_num only [one_mul, Real.rpow_ofNat, one_half_le_log_pow]
    · norm_num only [σ', add_sub_cancel_left, A.div_rpow hA.1.le, mul_div, pow_pos, L.trans',
        ←Real.rpow_natCast, ←Real.rpow_mul, le_of_lt, Real.log_pos, refl, div_div, ←Real.rpow_sub]
      rw [Real.div_rpow hA.1.le, ← Real.rpow_mul (by linarith), ← mul_div_assoc, div_div, ← Real.rpow_add (by linarith)]
      · norm_num
      · apply Real.rpow_nonneg (by linarith)
  have ineq : ‖riemannZeta (σ + t * I)‖ ≥ (C₁ * A ^ ((3:ℝ) /4) - C₂ * 2 * A) / Real.log |t| ^ 7 := by
    linear_combination left'+triangular+right'
  rw [mul_comm C₂] at ineq
  exact_mod_cast ineq
def ZetaZeroFreeGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|) (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ n) 1),
    riemannZeta (σ + t * I) ≠ 0
lemma ZetaZeroFree9 : ZetaZeroFreeGenProp 9 := by
  obtain ⟨A, hA, c, hc, h_lower⟩ := ZetaLowerBnd
  refine ⟨A, hA, ?_⟩
  intro σ t ht hσ h_zero
  have := h_lower σ t ht hσ
  rw [h_zero, norm_zero] at this
  have pos_bound : 0 < c / (Real.log |t|) ^ (7 : ℝ) := by
    apply div_pos hc
    apply Real.rpow_pos_of_pos
    apply Real.log_pos
    linarith
  linarith
lemma LogDerivZetaBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / Real.log |t| ^ (9 : ℝ)) (1 + A / Real.log |t| ^ (9 : ℝ))),
      ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| ^ (9 : ℝ) := by
  obtain ⟨A, hA, C, hC, h⟩ := ZetaInvBnd
  obtain ⟨A', hA', C', hC', h'⟩ := ZetaDerivUpperBnd
  use min A A', ⟨lt_min hA.1 hA'.1, min_le_of_right_le hA'.2⟩, C * C', mul_pos hC hC'
  intro σ t t_gt ⟨σ_ge, σ_lt⟩
  have logt_gt : (1 : ℝ) < Real.log |t| := logt_gt_one t_gt.le
  have σ_ge' : 1 - A / Real.log |t| ^ (9 : ℝ) ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div_of_nonneg_right (min_le_left A A')
    apply Real.rpow_nonneg
    linarith
  have σ_ge'' : 1 - A' / Real.log |t| ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div₀ hA'.1.le (min_le_right A A') (lt_trans (by norm_num) logt_gt) ?_
    rw [← Real.rpow_one (Real.log |t|), ← Real.rpow_mul (by linarith), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le logt_gt.le Nat.one_le_ofNat
  replace h := h σ t t_gt ⟨σ_ge', by calc
    σ < 1 + min A A' / Real.log |t| ^ (9 : ℝ) := σ_lt
    _ ≤ 1 + A / Real.log |t| ^ (9 : ℝ) := by gcongr; simp⟩
  replace h' := h' σ t t_gt ⟨σ_ge'', by
   calc
    σ ≤ 1 + min A A' / Real.log |t| ^ (9 : ℝ) := by linarith [σ_lt]
    _ ≤ 1 + (1/2) / Real.log |t| ^ (9 : ℝ) := by gcongr; simp [Set.mem_Ioc] at hA' hA ⊢ ; simp [hA.2]
    _ ≤ 1 + (1/2) / 1 := by
          gcongr
          calc
            1 ≤ Real.log |t| := by linarith
            _ ≤ (Real.log |t|) ^ (9 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    _ ≤ 2 := by linarith
    ⟩
  simp only [norm_div]
  convert! mul_le_mul h h' (by simp) ?_ using 1 <;> (norm_cast; ring_nf); positivity
lemma ZetaNoZerosOn1Line (t : ℝ) : riemannZeta (1 + t * I) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  simp
lemma ZetaCont : ContinuousOn riemannZeta (univ \ {1}) := by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  convert differentiableAt_riemannZeta ?_
  simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and] at hx
  exact hx
lemma ZetaNoZerosInBox (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (σ' : ℝ) (_ : σ' ≥ σ), riemannZeta (σ' + t * I) ≠ 0 := by
  by_contra! h
  have hn (n : ℕ) := h (1 - 1 / (n + 1)) (sub_lt_self _ (by positivity))
  have : ∃ (tn : ℕ → ℝ) (σn : ℕ → ℝ), (∀ n, σn n ≤ 1) ∧
    (∀ n, (1 : ℝ) - 1 / (n + 1) ≤ σn n) ∧ (∀ n, |tn n| ≤ T) ∧
    (∀ n, riemannZeta (σn n + tn n * I) = 0) := by
    choose t ht σ' hσ' hζ using hn
    refine ⟨t, σ', ?_, hσ', ht, hζ⟩
    intro n
    by_contra! hσn
    have := riemannZeta_ne_zero_of_one_lt_re (s := σ' n + t n * I)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, ne_eq] at this
    exact this hσn (hζ n)
  choose t σ' hσ'_le hσ'_ge ht hζ using this
  have σTo1 : Filter.Tendsto σ' Filter.atTop (𝓝 1) := by
    use sub_zero (1: ℝ)▸tendsto_order.2 ⟨fun A B=>? _,fun A B=>?_⟩
    · apply (((tendsto_inv_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat (1))).congr (by norm_num)).const_sub 1).eventually_const_lt
          B|>.mono (hσ'_ge ·|>.trans_lt')
    · norm_num[(hσ'_le _).trans_lt, B.trans_le']
  have : ∃ (t₀ : ℝ) (subseq : ℕ → ℕ),
      Filter.Tendsto (t ∘ subseq) Filter.atTop (𝓝 t₀) ∧
      Filter.Tendsto subseq Filter.atTop Filter.atTop := by
    refine (isCompact_Icc.isSeqCompact fun and => abs_le.1 (ht and)).imp fun and ⟨x, A, B, _⟩ => ?_
    use A, by omega, B.tendsto_atTop
  obtain ⟨t₀, subseq, tTendsto, subseqTendsto⟩ := this
  have σTo1 : Filter.Tendsto (σ' ∘ subseq) Filter.atTop (𝓝 1) :=
    σTo1.comp subseqTendsto
  have (n : ℕ) : riemannZeta (σ' (subseq n) + I * (t (subseq n))) = 0 := by
    convert hζ (subseq n) using 3
    ring
  have ToOneT0 : Filter.Tendsto (fun n ↦ (σ' (subseq n) : ℂ) + Complex.I * (t (subseq n))) Filter.atTop
      (𝓝[≠]((1 : ℂ) + I * t₀)) := by
    simp_rw [tendsto_nhdsWithin_iff, Function.comp_def] at tTendsto ⊢
    constructor
    · exact (σTo1.ofReal.add (tTendsto.ofReal.const_mul _)).trans (by simp)
    · filter_upwards with n
      apply ne_of_apply_ne riemannZeta
      rw [this]
      apply Ne.symm
      apply riemannZeta_ne_zero_of_one_le_re
      simp only [add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, add_zero, le_refl]
  by_cases ht₀ : t₀ = 0
  · have ZetaBlowsUp : ∀ᶠ s in 𝓝[≠](1 : ℂ), ‖riemannZeta s‖ ≥ 1 := by
      simp_all only [ge_iff_le, one_div, tsub_le_iff_right, Function.comp_def, ofReal_zero,
        mul_zero, add_zero, norm_eq_sqrt_real_inner, Complex.inner, mul_re, conj_re, conj_im,
        mul_neg, sub_neg_eq_add, Real.one_le_sqrt, eventually_nhdsWithin_iff, mem_compl_iff,
        mem_singleton_iff]
      contrapose! h
      simp_all only [ne_eq]
      delta abs at*
      exfalso
      simp_rw [Metric.nhds_basis_ball.frequently_iff]at*
      choose! I A B using h
      choose a s using exists_seq_strictAnti_tendsto (0: ℝ)
      apply ((isCompact_closedBall _ _).isSeqCompact
        fun and=>(A _ (s.2.1 and)).le.trans (s.2.2.bddAbove_range.some_mem ⟨and, rfl⟩)).elim
      simp only [Metric.mem_ball, dist_eq_norm_sub] at A
      refine fun and ⟨a, H, S, M⟩=> ?_
      refine absurd (tendsto_nhds_unique M (tendsto_sub_nhds_zero_iff.1
        (( squeeze_zero_norm fun and=>le_of_lt (A _ (s.2.1 _) ) )
          (s.2.2.comp S.tendsto_atTop)))) fun and=>?_
      norm_num[*,Function.comp_def] at M
      have:=@riemannZeta_residue_one
      use one_ne_zero (tendsto_nhds_unique (this.comp (tendsto_nhdsWithin_iff.2
        ⟨ M,.of_forall (by norm_num[*])⟩)) ( squeeze_zero_norm ?_
          ((M.sub_const 1).norm.trans (by rw [sub_self,norm_zero]))))
      use fun and =>.trans (norm_mul_le_of_le ↑(le_rfl) (Complex.norm_def _▸Real.sqrt_le_one.mpr
        (B ↑_ (s.2.1 ↑_)).right.le)) (by rw [mul_one])
    have ZetaNonZ : ∀ᶠ s in 𝓝[≠](1 : ℂ), riemannZeta s ≠ 0 := by
      filter_upwards [ZetaBlowsUp]
      intro s hs hfalse
      rw [hfalse] at hs
      simp only [norm_zero, ge_iff_le] at hs
      linarith
    rw [ht₀] at ToOneT0
    simp only [ofReal_zero, mul_zero, add_zero] at ToOneT0
    rcases (ToOneT0.eventually ZetaNonZ).exists with ⟨n, hn⟩
    exact hn (this n)
  · have zetaIsZero : riemannZeta (1 + Complex.I * t₀) = 0 := by
      have cont := @ZetaCont
      use isClosed_singleton.isSeqClosed
        this
        (.comp
          (cont.continuousAt.comp (eventually_ne_nhds (by field_simp; simp [ht₀])).mono
            fun and=>.intro ⟨⟩)
          (ToOneT0.trans (inf_le_left)))
    exact riemannZeta_ne_zero_of_one_le_re (s := 1 + I * t₀) (by simp) zetaIsZero
lemma LogDerivZetaHoloOn {S : Set ℂ} (s_ne_one : 1 ∉ S)
    (nonzero : ∀ s ∈ S, riemannZeta s ≠ 0) :
    HolomorphicOn (fun s ↦ (deriv riemannZeta) s / riemannZeta s) S := by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  · apply differentiableAt_deriv_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
  · apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
theorem LogDerivZetaHolcSmallT :
    ∃ (σ₂ : ℝ) (_ : σ₂ < 1), HolomorphicOn (fun (s : ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂, hσ₂_lt_one, hζ_ne_zero⟩ := ZetaNoZerosInBox 3
  refine ⟨σ₂, hσ₂_lt_one, ?_⟩
  let U := ([[σ₂, 2]] ×ℂ [[-3, 3]]) \ {1}
  have s_in_U_im_le3 : ∀ s ∈ U, |s.im| ≤ 3 := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower, him_upper⟩ := him
    apply abs_le.2
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, inf_of_le_left] at him_lower
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, sup_of_le_right] at him_upper
    exact ⟨him_lower, him_upper⟩
  have s_in_U_re_ges2 : ∀ s ∈ U, σ₂ ≤ s.re := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, _him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower, hre_upper⟩ := hre
    have : min σ₂ 2 = σ₂ := by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rwa [← this]
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  · intro s hs
    rw[← re_add_im s]
    apply hζ_ne_zero
    · apply s_in_U_im_le3 _ hs
    · apply s_in_U_re_ges2 _ hs
lemma LogDerivZetaHolcSmallT' : ∃ (σ₂ : ℝ)
  (_ : σ₂ ∈ Ioo 0 1), HolomorphicOn (fun (s : ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
    (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂', σ₂'_lt_one, holo2'⟩ := LogDerivZetaHolcSmallT
  let σ₂ : ℝ := max σ₂' (1 / 2)
  have σ₂_pos : 0 < σ₂ := by bound
  have σ₂_lt_one : σ₂ < 1 := by bound
  refine ⟨σ₂, ⟨σ₂_pos, σ₂_lt_one⟩, holo2'.mono (fun s hs ↦ ?_)⟩
  simp only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le, Set.mem_sdiff, mem_reProdIm, mem_Icc,
    mem_singleton_iff] at hs ⊢
  refine ⟨?_, hs.2⟩
  refine ⟨?_, hs.1.2⟩
  rcases hs.1.1 with ⟨left, right⟩
  constructor
  · apply le_trans _ left
    apply min_le_min_right
    apply le_max_left
  · rw [max_eq_right (by linarith)] at right ⊢
    exact right
def LogDerivZetaHolcLargeTGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (( (Icc ((1 : ℝ) - A / Real.log T ^ n) 2)  ×ℂ (Icc (-T) T) ) \ {1})
lemma LogDerivZetaHolcLargeTGen {n : ℝ} (ZetaZeroFree : ZetaZeroFreeGenProp n) (n_pos : 0 < n) :
  LogDerivZetaHolcLargeTGenProp n := by
  obtain ⟨A, A_inter, restOfZetaZeroFree⟩ := ZetaZeroFree
  obtain ⟨σ₁, σ₁_lt_one, noZerosInBox⟩ := ZetaNoZerosInBox 3
  let A₀ := min A ((1 - σ₁) * Real.log 3 ^ n)
  refine ⟨A₀, ?_, ?_⟩
  · constructor
    · apply lt_min A_inter.1
      bound
    · exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  · exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [← re_add_im s]
  have := Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  · apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_, lt_one⟩
    calc
      _ ≤ 1 - A₀ / Real.log T ^ n := by
        gcongr
        · exact A_inter.1.le
        · bound
        · bound
        · bound
        · exact abs_le.mpr ⟨this.2.1, this.2.2⟩
      _ ≤ _:= by exact this.1.1
  · apply noZerosInBox _ le3
    calc
      _ ≥ 1 - A₀ / Real.log T ^ n := by exact this.1.1
      _ ≥ 1 - A₀ / Real.log 3 ^ n := by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ ≥ 1 - (((1 - σ₁) * Real.log 3 ^ n)) / Real.log 3 ^ n := by
        gcongr
        apply min_le_right
      _ = _ := by field_simp; simp
theorem LogDerivZetaHolcLargeT9 : LogDerivZetaHolcLargeTGenProp 9 := by
  apply LogDerivZetaHolcLargeTGen ZetaZeroFree9 Nat.ofNat_pos'
theorem summable_complex_then_summable_real_part (f : ℕ → ℂ)
    (h : Summable f) : Summable (fun n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
theorem dlog_riemannZeta_bdd_on_vertical_lines_generalized
    (σ₀ σ₁ t : ℝ) (σ₀_gt_one : 1 < σ₀) (σ₀_lt_σ₁ : σ₀ ≤ σ₁) :
    ‖(- (deriv riemannZeta) (σ₁ + t * I) / riemannZeta (σ₁ + t * I))‖ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
  let s₁ := σ₁ + t * I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]
  let s₀ := σ₀
  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one
  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries
  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one
  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i).re) := by
    exact summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(vonMangoldt n)) s₁ i‖) := by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma, s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
theorem triv_bound_zeta :  ∃C ≥ 0, ∀(σ₀ t : ℝ), 1 < σ₀ →
    ‖- (deriv riemannZeta) (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C := by
  let ⟨U, ⟨U_in_nhds, zeta_residue_on_U⟩⟩ := riemannZetaLogDerivResidue
  let ⟨open_in_U, ⟨open_in_U_subs_U, open_in_U_is_open, one_in_open_U⟩⟩ :=
    mem_nhds_iff.mp U_in_nhds
  let ⟨ε₀, ⟨ε_pos, metric_ball_around_1_is_in_U'⟩⟩ :=
    EMetric.isOpen_iff.mp open_in_U_is_open (1 : ℂ) one_in_open_U
  let ε := if ε₀ = ⊤ then ENNReal.ofReal 1 else ε₀
  have O1 : ε ≠ ⊤ := by
    unfold ε
    by_cases h : ε₀ = ⊤ <;> simp [*]
  have metric_ball_around_1_is_in_U :
    Metric.eball (1 : ℂ) ε ⊆ U := by
      unfold ε
      by_cases h : ε₀ = ⊤
      · simp only [↓reduceIte, ENNReal.ofReal_one, h]
        have T : Metric.eball (1 : ℂ) 1 ⊆ Metric.eball 1 ε₀ := by
          simp [*]
        exact subset_trans (subset_trans T metric_ball_around_1_is_in_U') open_in_U_subs_U
      · simp only [h, ↓reduceIte]
        exact subset_trans metric_ball_around_1_is_in_U' open_in_U_subs_U
  have O2 : ε ≠ 0 := by
    unfold ε
    by_cases h : ε₀ = ⊤
    · simp [*]
    · simp only [↓reduceIte, ne_eq, h]
      exact pos_iff_ne_zero.mp ε_pos
  let metric_ball_around_1 := Metric.eball (1 : ℂ) ε
  let ε_div_two := ε / 2
  let boundary := ENNReal.toReal (1 + ε_div_two)
  let ⟨bound, ⟨bound_pos, bound_prop⟩⟩ :=
      BddAbove.exists_ge zeta_residue_on_U 0
  have boundary_geq_one : 1 < boundary := by
      unfold boundary
      have Z : (1 : ENNReal).toReal = 1 := by rfl
      rw [←Z]
      have U : ε_div_two ≠ ⊤ := by
        refine ENNReal.div_ne_top O1 ?_
        simp
      simp only [ENNReal.toReal_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true,
        ENNReal.toReal_add _ U, lt_add_iff_pos_right, gt_iff_lt]
      refine ENNReal.toReal_pos ?_ ?_
      · unfold ε_div_two
        simp [*]
      · exact U
  let const : ℝ := bound
  let final_const : ℝ := (boundary - 1)⁻¹ + const
  have final_const_pos : final_const ≥ 0 := by bound
  have const_le_final_const : const ≤ final_const := by bound
  refine ⟨final_const, final_const_pos, fun σ₀ t σ₀_gt ↦ ?_⟩
  have U4 : ENNReal.ofReal 1 ≠ ⊤ := by exact ENNReal.ofReal_ne_top
  have Z0 : ε_div_two.toReal < ε.toReal := by
    exact ENNReal.toReal_strict_mono O1 <| ENNReal.half_lt_self O2 O1
  by_cases! h : σ₀ ≤ boundary
  · have σ₀_in_ball : (↑σ₀ : ℂ) ∈ metric_ball_around_1 := by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_ofPred_eq]
      rw [edist_dist, dist_eq_norm]
      norm_cast
      have U : 0 ≤ σ₀ - 1 := by linarith
      simp only [Real.norm_of_nonneg U, gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ ≤ boundary - 1 := by linarith
        _ = ENNReal.toReal (1 + ε_div_two) - 1 := rfl
        _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1) := by simp
        _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1) := ENNReal.le_toReal_sub U4
        _ = ENNReal.toReal (ε_div_two) := by
          simp only [ENNReal.ofReal_one, ENNReal.addLECancellable_iff_ne, ne_eq,
            ENNReal.one_ne_top, not_false_eq_true, AddLECancellable.add_tsub_cancel_left]
        _ < ε.toReal := Z0
    have σ₀_in_U : (↑σ₀ : ℂ) ∈ (U \ {1}) := by
      refine Set.mem_sdiff_singleton.mpr ?_
      constructor
      · exact metric_ball_around_1_is_in_U σ₀_in_ball
      · by_contra a
        have U : σ₀ = 1 := by exact ofReal_eq_one.mp a
        rw [U] at σ₀_gt
        linarith
    have bdd := Set.forall_mem_image.mp bound_prop (σ₀_in_U)
    simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply] at bdd
    calc
      _ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
        exact dlog_riemannZeta_bdd_on_vertical_lines_generalized σ₀ σ₀ t (σ₀_gt) (by simp)
      _ = ‖- (deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by simp only [Complex.norm_div, norm_neg]
      _ = ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) + (σ₀ - 1)⁻¹‖ := by
        simp only [Complex.norm_div, norm_neg, ofReal_inv, ofReal_sub, ofReal_one, sub_add_cancel]
      _ ≤ ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹)‖ + ‖(σ₀ - 1)⁻¹‖ := by
        have Z := norm_add_le (- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) ((σ₀ - 1)⁻¹)
        norm_cast at Z
      _ ≤ const + ‖(σ₀ - 1)⁻¹‖ := by
        have U := add_le_add_left bdd ‖(σ₀ - 1)⁻¹‖
        ring_nf at U
        ring_nf
        norm_cast at U
        norm_cast
      _ ≤ const + (σ₀ - 1)⁻¹ := by
        simp [norm_inv]
        have pos : 0 ≤ σ₀ - 1 := by
          linarith
        simp [abs_of_nonneg pos]
      _ = (σ₀ - 1)⁻¹ + const := by
        rw [add_comm]
      _ ≤ (σ₀ - 1)⁻¹ + final_const := by
        simp [const_le_final_const]
  · have boundary_in_ball : (↑boundary : ℂ) ∈ metric_ball_around_1 := by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_ofPred_eq]
      rw [edist_dist, dist_eq_norm]
      norm_cast
      have U : 0 ≤ boundary - 1 := by linarith
      simp only [Real.norm_of_nonneg U, gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ = ENNReal.toReal (1 + ε_div_two) - 1 := rfl
        _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1) := by simp
        _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1) := ENNReal.le_toReal_sub U4
        _ = ENNReal.toReal (ε_div_two) := by
          simp only [ENNReal.ofReal_one, ENNReal.addLECancellable_iff_ne, ne_eq,
            ENNReal.one_ne_top, not_false_eq_true, AddLECancellable.add_tsub_cancel_left]
        _ < ε.toReal := Z0
    have boundary_in_U : (↑boundary : ℂ) ∈ U \ {1} := by
      refine Set.mem_sdiff_singleton.mpr ?_
      constructor
      · exact metric_ball_around_1_is_in_U boundary_in_ball
      · by_contra a
        norm_cast at a
        norm_cast at boundary_geq_one
        simp [←a] at boundary_geq_one
    have bdd := Set.forall_mem_image.mp bound_prop (boundary_in_U)
    calc
      _ ≤ ‖(deriv riemannZeta) boundary / riemannZeta boundary‖ := by
        exact dlog_riemannZeta_bdd_on_vertical_lines_generalized boundary σ₀ t
          (boundary_geq_one) (by linarith)
      _ = ‖- (deriv riemannZeta) boundary / riemannZeta boundary‖ := by simp only [Complex.norm_div, norm_neg]
      _ = ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) + (boundary - 1)⁻¹‖ := by
        simp only [Complex.norm_div, norm_neg, ofReal_inv, ofReal_sub, ofReal_one, sub_add_cancel]
      _ ≤ ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹)‖ + ‖(boundary - 1)⁻¹‖ := by
        have Z := norm_add_le (- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) ((boundary - 1)⁻¹)
        norm_cast at Z
      _ ≤ const + ‖(boundary - 1)⁻¹‖ := by
        have U9 := add_le_add_left bdd ‖(boundary - 1)⁻¹‖
        ring_nf at U9
        ring_nf
        norm_cast at U9
        norm_cast
        simpa [*] using! U9
      _ ≤ const + (boundary - 1)⁻¹ := by
        simp [norm_inv]
        have pos : 0 ≤ boundary - 1 := by
          linarith
        simp [abs_of_nonneg pos]
      _ = (boundary - 1)⁻¹ + const := by
        rw [add_comm]
      _ = final_const := by rfl
      _ ≤ _ := by bound
def LogDerivZetaBndUnifGenProp (n₁ n₂ : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2))
  (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
      C * Real.log |t| ^ n₂
lemma LogDerivZetaBndUnif99 : LogDerivZetaBndUnifGenProp 9 9 := by
  let ⟨A, pf_A, C, C_pos, ζbd_in⟩ := LogDerivZetaBnd
  let ⟨C_triv, ⟨pf_C_triv, ζbd_out⟩⟩ := triv_bound_zeta
  have T0 : A > 0 := pf_A.1
  have ha : 1 ≤ A⁻¹ := by
    simp only [one_div, mem_Ioc, true_and, T0] at pf_A
    have U := (inv_le_inv₀ (by positivity) (by positivity)).mpr pf_A
    simp only [inv_inv] at U
    linarith
  refine ⟨A, pf_A, ((1 + C + C_triv) * A⁻¹), (by positivity), fun σ t hyp_t hyp_σ ↦ ?_⟩
  have logt_gt' : (1 : ℝ) < Real.log |t| ^ (9 : ℝ) := by
    calc
      1 < Real.log |t| := logt_gt_one hyp_t.le
      _ ≤ (Real.log |t|) ^ (9 : ℝ) := ZetaInvBnd_aux (logt_gt_one hyp_t.le)
  have logt_gt'' : (1 : ℝ) < 1 + A / Real.log |t| ^ (9 : ℝ) := by
    simp only [lt_add_iff_pos_right, div_pos_iff_of_pos_left, T0]
    positivity
  have T1 : ∀⦃σ : ℝ⦄, 1 + A / Real.log |t| ^ (9 : ℝ) ≤ σ → 1 < σ := by
    intros
    linarith
  have T2 : ∀⦃σ : ℝ⦄, 1 + A / Real.log |t| ^ (9 : ℝ) ≤ σ → A / Real.log |t| ^ (9 : ℝ) ≤ σ - 1 := by
    intro σ' hyp_σ'
    calc
      A / Real.log |t| ^ (9 : ℝ) = (1 + A / Real.log |t| ^ (9 : ℝ)) - 1 := by ring_nf
      _ ≤ σ' - 1 := by gcongr
  by_cases h : σ ∈ Ico (1 - A / Real.log |t| ^ (9 : ℝ)) (1 + A / Real.log |t| ^ (9 : ℝ))
  · calc
      ‖(deriv riemannZeta) (↑σ + ↑t * I) / riemannZeta (↑σ + ↑t * I)‖ ≤ C * Real.log |t| ^ 9 := ζbd_in σ t hyp_t h
      _ ≤ ((1 + C + C_triv) * A⁻¹) * Real.log |t| ^ (9 : ℝ) := by
          gcongr
          · calc
              C ≤ 1 + C := by simp only [le_add_iff_nonneg_left, zero_le_one]
              _ ≤ (1 + C + C_triv) * 1 := by simp only [mul_one, le_add_iff_nonneg_right]; positivity
              _ ≤ (1 + C + C_triv) * A⁻¹ := by gcongr
  · simp only [mem_Ico, tsub_le_iff_right, not_and, not_lt, mem_Ici] at h hyp_σ
    replace h := h hyp_σ
    calc
      ‖(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ = ‖-(deriv riemannZeta) (σ + t * I) / riemannZeta (σ + t * I)‖ := by simp only [Complex.norm_div,
        norm_neg]
      _ ≤ (σ - 1)⁻¹ + C_triv := ζbd_out σ t (by exact T1 h)
      _ ≤ (A / Real.log |t| ^ (9 : ℝ))⁻¹ + C_triv := by
          gcongr
          · exact T2 h
      _ ≤ (A / Real.log |t| ^ (9 : ℝ))⁻¹ + C_triv * A⁻¹ := by
          gcongr
          exact le_mul_of_one_le_right pf_C_triv ha
      _ ≤ (1 + C_triv) * A⁻¹ * Real.log |t| ^ (9 : ℝ) := by
          simp only [inv_div]
          ring_nf
          gcongr
          · simp only [inv_pos, le_mul_iff_one_le_left, T0]
            linarith
      _ ≤ (1 + C + C_triv) * A⁻¹ * Real.log |t| ^ (9 : ℝ) := by gcongr; simp only [le_add_iff_nonneg_right]; positivity
end

section
namespace OAI
namespace JointDickman
open Filter Set
open scoped Topology
theorem analyticAt_of_continuousAt_exp {f : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (he : AnalyticAt ℂ (fun y => Complex.exp (f y)) x) :
    AnalyticAt ℂ f x := by
  have hE : AnalyticAt ℂ Complex.exp (f x) := analyticAt_cexp
  have hd : deriv Complex.exp (f x) ≠ 0 := by
    rw [Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  let r := hE.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r (Complex.exp (f x)) := hE.analyticAt_localInverse hd
  have hi : (fun y => r (Complex.exp (f y))) =ᶠ[𝓝 x] f :=
    hf.eventually (hE.hasStrictDerivAt.eventually_left_inverse hd)
  have har : AnalyticAt ℂ (fun y => r (Complex.exp (f y))) x :=
    AnalyticAt.comp (f := fun y => Complex.exp (f y)) hr he
  exact har.congr hi
theorem exists_analytic_log_on {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hne : ∀ x ∈ U, g x ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ ∀ x ∈ U, Complex.exp (f x) = g x := by
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn
    (by rintro ⟨x,hx,heq⟩; exact hne x hx heq)
  refine ⟨f,fun x hx => ?_,he⟩
  apply analyticAt_of_continuousAt_exp (hf.continuousAt (hUo.mem_nhds hx))
  apply (hg x hx).congr
  exact (Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) (fun y hy => he hy)).symm
theorem exists_normalized_analytic_log_on {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (hne : ∀ x ∈ U, g x ≠ 0)
    (hg₀ : g x₀ = 1) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ f x₀ = 0 ∧
      ∀ x ∈ U, Complex.exp (f x) = g x := by
  obtain ⟨f,hf,he⟩ := exists_analytic_log_on hUc hUo hg hne
  refine ⟨fun x => f x-f x₀,fun x hx => (hf x hx).sub analyticAt_const,sub_self _,?_⟩
  intro x hx
  rw [Complex.exp_sub,he x hx,he x₀ hx₀,hg₀,div_one]
theorem normalized_log_eq_principal_near {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (hf₀ : f x = 0)
    (he : (fun y => Complex.exp (f y)) =ᶠ[𝓝 x] g) :
    f =ᶠ[𝓝 x] (fun y => Complex.log (g y)) := by
  have him : Tendsto (fun y => (f y).im) (𝓝 x) (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,hf₀,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp hf
  have hstrip := him.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
  filter_upwards [he,hstrip] with y hy hh
  rw [←hy,Complex.log_exp hh.1 hh.2.le]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Filter
open scoped Topology
theorem analytic_log_unique {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ s ∈ U, Complex.exp (f s) = Complex.exp (g s))
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) (h₀ : f x₀ = g x₀) : EqOn f g U := by
  have hd : ∀ s ∈ U, deriv f s = deriv g s := by
    intro s hs
    have heq : (fun t => Complex.exp (f t)) =ᶠ[𝓝 s] (fun t => Complex.exp (g t)) := by
      filter_upwards [hU.mem_nhds hs] with t ht
      exact he t ht
    have hh := ((hf s hs).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq heq.symm).unique
      (hg s hs).differentiableAt.hasDerivAt.cexp
    rw [he s hs] at hh
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hh
  exact hU.eqOn_of_deriv_eq hc hf.differentiableOn hg.differentiableOn hd hx₀ h₀
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def zetaPoleFactor (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s-1)*riemannZeta s
@[simp] theorem zetaPoleFactor_one : zetaPoleFactor 1 = 1 := by simp [zetaPoleFactor]
 theorem zetaPoleFactor_eq {s : ℂ} (hs : s ≠ 1) : zetaPoleFactor s = (s-1)*riemannZeta s := by
  simp only [zetaPoleFactor,hs,ite_false]
 theorem zetaPoleFactor_continuousAt_one : ContinuousAt zetaPoleFactor 1 := by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,zetaPoleFactor_one]
  apply riemannZeta_residue_one.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (zetaPoleFactor_eq hs).symm
 theorem zetaPoleFactor_differentiableAt {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleFactor s := by
  have heq : zetaPoleFactor =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact zetaPoleFactor_eq ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq heq
 theorem zetaPoleFactor_analyticAt_one : AnalyticAt ℂ zetaPoleFactor 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ zetaPoleFactor_continuousAt_one
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact zetaPoleFactor_differentiableAt hs
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set
theorem zetaPoleFactor_differentiable : Differentiable ℂ zetaPoleFactor := by
  intro s
  by_cases hs : s = 1
  · subst s
    exact zetaPoleFactor_analyticAt_one.differentiableAt
  · exact zetaPoleFactor_differentiableAt hs
theorem exists_zetaPoleLog {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    (h1 : (1:ℂ) ∈ U) (hζ : ∀ s ∈ U, s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ f 1 = 0 ∧
      ∀ s ∈ U, Complex.exp (f s) = zetaPoleFactor s := by
  apply exists_normalized_analytic_log_on hUc hUo h1
    (fun s _ => zetaPoleFactor_differentiable.analyticAt s) _ zetaPoleFactor_one
  intro s hs
  by_cases he : s = 1
  · subst s
    simp only [zetaPoleFactor_one,ne_eq,one_ne_zero,not_false_eq_true]
  · rw [zetaPoleFactor_eq he]
    exact mul_ne_zero (sub_ne_zero.mpr he) (hζ s hs he)
theorem norm_exp_real_mul_of_exp_eq (z : ℝ) {w v : ℂ} (he : Complex.exp w = v) :
    ‖Complex.exp ((z:ℂ)*w)‖ = ‖v‖^z := by
  rw [←he,Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,←Real.exp_mul]
  congr 1
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set
noncomputable def zetaContourWidth (A T : ℝ) : ℝ := A/(1+Real.log (T+3))^9
theorem zeta_contour_zero_free : ∃ A : ℝ, 0 < A ∧ A ≤ 1/4 ∧
    ∀ T : ℝ, 0 ≤ T → 0 < zetaContourWidth A T ∧ zetaContourWidth A T ≤ 1/4 ∧
      ∀ s : ℂ, 1-zetaContourWidth A T ≤ s.re → |s.im| ≤ T → riemannZeta s ≠ 0 := by
  obtain ⟨σ₀,hσ₀,hsmall⟩ := ZetaNoZerosInBox 3
  obtain ⟨A₀,hA₀,hlarge⟩ := ZetaZeroFree9
  let A := min (1/4:ℝ) (min (1-σ₀) A₀)
  have hA : 0 < A := lt_min (by norm_num) (lt_min (by linarith) hA₀.1)
  have hA4 : A ≤ 1/4 := min_le_left _ _
  have hAσ : A ≤ 1-σ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hAA : A ≤ A₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A,hA,hA4,fun T hT => ?_⟩
  have hlog : 0 < Real.log (T+3) := Real.log_pos (by linarith)
  have hd : 0 < (1+Real.log (T+3))^9 := by positivity
  have hd1 : 1 ≤ (1+Real.log (T+3))^9 := one_le_pow₀ (by linarith)
  have hwA : zetaContourWidth A T ≤ A := by
    unfold zetaContourWidth
    exact div_le_self hA.le hd1
  refine ⟨div_pos hA hd,hwA.trans hA4,fun s hs ht => ?_⟩
  have hs0 : σ₀ ≤ s.re := by linarith
  have heq : (s.re:ℂ)+(s.im:ℂ)*Complex.I = s := Complex.re_add_im s
  rcases le_or_gt |s.im| 3 with ht3 | ht3
  · rw [←heq]
    exact hsmall s.im ht3 s.re hs0
  · rcases lt_or_ge s.re 1 with hs1 | hs1
    · have hltlog : 0 < Real.log |s.im| := Real.log_pos (by linarith)
      have hl : Real.log |s.im| ≤ 1+Real.log (T+3) := by
        have hh := Real.log_le_log (by positivity : 0 < |s.im|) (show |s.im| ≤ T+3 by linarith)
        linarith
      have hwidth : zetaContourWidth A T ≤ A₀/(Real.log |s.im|)^9 := by
        unfold zetaContourWidth
        exact div_le_div₀ hA₀.1.le hAA (by positivity) (pow_le_pow_left₀ hltlog.le hl 9)
      rw [←heq]
      apply hlarge s.re s.im ht3
      constructor
      · simpa only [show (9:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast] using
          (show 1-A₀/(Real.log |s.im|)^9 ≤ s.re by linarith)
      · exact hs1
    · rcases hs1.eq_or_lt with hs1 | hs1
      · rw [←heq,←hs1]
        exact ZetaNoZerosOn1Line s.im
      · exact riemannZeta_ne_zero_of_one_lt_re hs1
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set
def zetaOpenRectangle (δ T : ℝ) : Set ℂ :=
  (Complex.re ⁻¹' Ioo (1-δ) 2) ∩ (Complex.im ⁻¹' Ioo (-T) T)
theorem zetaOpenRectangle_isOpen (δ T : ℝ) : IsOpen (zetaOpenRectangle δ T) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
theorem zetaOpenRectangle_convex (δ T : ℝ) : Convex ℝ (zetaOpenRectangle δ T) :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
theorem zetaOpenRectangle_one {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    (1:ℂ) ∈ zetaOpenRectangle δ T := by
  change ((1:ℝ) ∈ Ioo (1-δ) 2) ∧ (0:ℝ) ∈ Ioo (-T) T
  constructor <;> constructor <;> linarith
theorem zeta_rectangle_log : ∃ A : ℝ, 0 < A ∧ A ≤ 1/4 ∧ ∀ T : ℝ, 0 < T →
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (zetaOpenRectangle (zetaContourWidth A T) T) ∧
      f 1 = 0 ∧ ∀ s ∈ zetaOpenRectangle (zetaContourWidth A T) T,
        Complex.exp (f s) = zetaPoleFactor s := by
  obtain ⟨A,hA,hA4,hzero⟩ := zeta_contour_zero_free
  refine ⟨A,hA,hA4,fun T hT => ?_⟩
  obtain ⟨hδ,_,hzeta⟩ := hzero T hT.le
  have h1 := zetaOpenRectangle_one hδ hT
  let : ContractibleSpace (zetaOpenRectangle (zetaContourWidth A T) T) :=
    (zetaOpenRectangle_convex _ _).contractibleSpace ⟨1,h1⟩
  have hsimp : IsSimplyConnected (zetaOpenRectangle (zetaContourWidth A T) T) := by
    change SimplyConnectedSpace _
    infer_instance
  apply exists_zetaPoleLog hsimp (zetaOpenRectangle_isOpen _ _) h1
  intro s hs _
  exact hzeta s hs.1.1.le (abs_le.mpr ⟨hs.2.1.le,hs.2.2.le⟩)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
noncomputable def squarefreeEulerLog (z : ℝ) (w : ℂ) : ℂ :=
  Complex.log (1+(z:ℂ)*w)+(z:ℂ)*Complex.log (1-w)
 theorem complex_log_error_bound {v : ℂ} {r : ℝ} (hr : r < 1) (hv : ‖v‖ ≤ r) :
    ‖Complex.log (1+v)-v‖ ≤ ‖v‖^2/(1-r) := by
  have hv1 : ‖v‖ < 1 := hv.trans_lt hr
  have hinv : (1-‖v‖)⁻¹ ≤ (1-r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹/2 := Complex.norm_log_one_add_sub_self_le hv1
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹ := div_le_self (by positivity) (by norm_num)
    _ ≤ ‖v‖^2*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = _ := rfl
 theorem squarefreeEulerLog_norm_bound {z r : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hr : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖squarefreeEulerLog z w‖ ≤ 2*‖w‖^2/(1-r) := by
  have hzw : ‖(z:ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact mul_le_of_le_one_left (norm_nonneg _) hz1
  have hv := complex_log_error_bound hr (hzw.trans hw)
  have hm := complex_log_error_bound hr (show ‖-w‖ ≤ r by simpa only [norm_neg] using hw)
  have heq : squarefreeEulerLog z w = (Complex.log (1+(z:ℂ)*w)-(z:ℂ)*w)+
      (z:ℂ)*(Complex.log (1-w)+w) := by unfold squarefreeEulerLog; ring
  rw [heq]
  have hq : 0 ≤ ‖w‖^2/(1-r) := by positivity
  calc
    _ ≤ ‖Complex.log (1+(z:ℂ)*w)-(z:ℂ)*w‖+
        ‖(z:ℂ)*(Complex.log (1-w)+w)‖ := norm_add_le _ _
    _ ≤ ‖w‖^2/(1-r)+‖w‖^2/(1-r) := by
      apply add_le_add
      · exact hv.trans (div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hzw) (by linarith))
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
        have hm' : ‖Complex.log (1-w)+w‖ ≤ ‖w‖^2/(1-r) := by
          simpa only [norm_neg,sub_neg_eq_add,← sub_eq_add_neg] using hm
        exact (mul_le_mul_of_nonneg_left hm' hz).trans (mul_le_of_le_one_left hq hz1)
    _ = _ := by ring
 theorem squarefreeEulerLog_zero (z : ℝ) : squarefreeEulerLog z 0 = 0 := by
  simp [squarefreeEulerLog]
 theorem squarefreeEulerLog_exp {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (squarefreeEulerLog z w) = (1+(z:ℂ)*w)*Complex.exp ((z:ℂ)*Complex.log (1-w)) := by
  have hzw : ‖(z:ℂ)*w‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt hw
  have hn : 1+(z:ℂ)*w ≠ 0 := by
    intro he
    have hv : (z:ℂ)*w = -1 := by linear_combination he
    rw [hv,norm_neg,norm_one] at hzw
    exact (lt_irrefl _ hzw)
  rw [squarefreeEulerLog,Complex.exp_add,Complex.exp_log hn]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def squarefreeWeight (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then z ^ cardFactors n else 0, by simp⟩
@[simp] theorem squarefreeWeight_one (z : ℝ) : squarefreeWeight z 1 = 1 := by
  simp [squarefreeWeight]
theorem squarefreeWeight_isMultiplicative (z : ℝ) :
    (squarefreeWeight z).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨squarefreeWeight_one z, fun {m n} hm hn hmn => ?_⟩
  simp only [squarefreeWeight, coe_mk, Nat.squarefree_mul hmn,
    ite_zero_mul_ite_zero, cardFactors_mul hm hn, pow_add]
noncomputable def smoothCorrection (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else
    if n.primeFactors ⊆ E then (-z) ^ cardFactors n else 0, by simp⟩
@[simp] theorem smoothCorrection_one (E : Finset ℕ) (z : ℝ) :
    smoothCorrection E z 1 = 1 := by simp [smoothCorrection]
theorem smoothCorrection_isMultiplicative (E : Finset ℕ) (z : ℝ) :
    (smoothCorrection E z).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨smoothCorrection_one E z, fun {m n} hm hn _ => ?_⟩
  simp only [smoothCorrection, coe_mk, hm, hn, mul_ne_zero hm hn,
    ↓reduceIte, Nat.primeFactors_mul hm hn, union_subset_iff,
    cardFactors_mul hm hn, pow_add, ite_zero_mul_ite_zero]
noncomputable def roughSquarefreeWeight (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Disjoint n.primeFactors E then squarefreeWeight z n else 0, by simp⟩
@[simp] theorem roughSquarefreeWeight_one (E : Finset ℕ) (z : ℝ) :
    roughSquarefreeWeight E z 1 = 1 := by simp [roughSquarefreeWeight]
theorem roughSquarefreeWeight_isMultiplicative (E : Finset ℕ) (z : ℝ) :
    (roughSquarefreeWeight E z).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨roughSquarefreeWeight_one E z, fun {m n} hm hn hmn => ?_⟩
  simp only [roughSquarefreeWeight, coe_mk, Nat.primeFactors_mul hm hn,
    disjoint_union_left, (squarefreeWeight_isMultiplicative z).2 hmn,
    ite_zero_mul_ite_zero]
theorem squarefreeWeight_prime_pow (z : ℝ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    squarefreeWeight z (p ^ k) = if k = 1 then z else 0 := by
  by_cases hk1 : k = 1
  · simp [hk1, squarefreeWeight, hp.squarefree, cardFactors_apply_prime hp]
  · have hsq : ¬Squarefree (p ^ k) := by
      rw [Nat.squarefree_pow_iff hp.ne_one hk]
      simp [hk1]
    simp [squarefreeWeight, hsq, hk1]
theorem smoothCorrection_prime_pow (E : Finset ℕ) (z : ℝ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    smoothCorrection E z (p ^ k) = if p ∈ E then (-z) ^ k else 0 := by
  rw [smoothCorrection, coe_mk, if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk, hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
theorem roughSquarefreeWeight_prime_pow (E : Finset ℕ) (z : ℝ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    roughSquarefreeWeight E z (p ^ k) =
      if p ∈ E then 0 else if k = 1 then z else 0 := by
  simp [roughSquarefreeWeight, Nat.primeFactors_pow p hk, hp.primeFactors,
    squarefreeWeight_prime_pow z hp hk]
theorem squarefreeWeight_convolution_prime_pow (z : ℝ) (h : ArithmeticFunction ℝ)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (squarefreeWeight z * h) (p ^ k) = h (p ^ k) + z * h (p ^ (k - 1)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => squarefreeWeight z a * h b),
    Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ']
  simp only [pow_zero, squarefreeWeight_one, one_mul, Nat.div_one]
  have hpdiv : p ^ k / p = p ^ (k - 1) := by
    have hh := Nat.pow_div (m := k) (n := 1) (by omega : 1 ≤ k) hp.pos
    simpa only [pow_one] using hh
  simp_rw [squarefreeWeight_prime_pow z hp (Nat.succ_ne_zero _)]
  simp [hk, hpdiv, add_comm]
theorem squarefreeWeight_mul_smoothCorrection (E : Finset ℕ) (z : ℝ) :
    squarefreeWeight z * smoothCorrection E z = roughSquarefreeWeight E z := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((squarefreeWeight_isMultiplicative z).mul (smoothCorrection_isMultiplicative E z))
    _ (roughSquarefreeWeight_isMultiplicative E z)).mpr
  intro p k hp
  by_cases hk : k = 0
  · simp [hk]
  rw [squarefreeWeight_convolution_prime_pow z _ hp hk,
    smoothCorrection_prime_pow E z hp hk, roughSquarefreeWeight_prime_pow E z hp hk]
  by_cases hpE : p ∈ E
  · simp only [hpE, if_pos]
    by_cases hk1 : k = 1
    · simp [hk1]
    · rw [smoothCorrection_prime_pow E z hp (by omega)]
      simp only [hpE, if_pos]
      have hpow : k = (k - 1) + 1 := by omega
      nth_rw 1 [hpow]
      rw [pow_succ]
      ring
  · simp only [hpE, ↓reduceIte, zero_add]
    by_cases hk1 : k = 1
    · simp [hk1]
    · rw [smoothCorrection_prime_pow E z hp (by omega)]
      simp [hpE, hk1]
theorem roughSquarefreeWeight_summatory (E : Finset ℕ) (z : ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, roughSquarefreeWeight E z n) =
      ∑ v ∈ Ioc 0 N, smoothCorrection E z v *
        ∑ m ∈ Ioc 0 (N / v), squarefreeWeight z m := by
  rw [← squarefreeWeight_mul_smoothCorrection, mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def squarefreeSummatory (z Y : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, squarefreeWeight z n
noncomputable def squarefreeLeadingConstant (z : ℝ) : ℝ :=
  (∏' p : {p : ℕ // p.Prime},
    (1 + z / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ z) / Real.Gamma z
namespace PublishedInputs
def SquarefreeSelbergDelangeInput : Prop :=
  ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 2 →
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y →
        |squarefreeSummatory z Y -
          Y * ∑ j ∈ range (H + 1), c j * (Real.log Y) ^ (z - 1 - j)| ≤
            C * Y * (Real.log Y) ^ (z - 2 - H)
def PrimeReciprocalMertensInput : Prop :=
  ∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
      Real.log (Real.log x) - M| ≤ C / Real.log x
def PrimeProductMertensInput : Prop :=
  Tendsto (fun x : ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PublishedInputs
theorem squarefreeSummatory_one_term
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y →
      |squarefreeSummatory z Y -
        Y * squarefreeLeadingConstant z * (Real.log Y) ^ (z - 1)| ≤
          C * Y * (Real.log Y) ^ (z - 2) := by
  obtain ⟨c, hc, _, horders⟩ := hSD z hz
  obtain ⟨C, hC, hbound⟩ := horders 0
  refine ⟨C, hC, fun Y hY => ?_⟩
  simpa [hc, mul_assoc] using hbound Y hY
theorem squarefreeSummatory_normalized_tendsto
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    Tendsto (fun Y : ℝ => squarefreeSummatory z Y /
      (Y * (Real.log Y) ^ (z - 1))) atTop (𝓝 (squarefreeLeadingConstant z)) := by
  obtain ⟨C, _, hbound⟩ := squarefreeSummatory_one_term hSD hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun Y : ℝ => C / Real.log Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with Y hY
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hp : 0 < (Real.log Y) ^ (z - 1) := Real.rpow_pos_of_pos hlog _
  have hden : 0 < Y * (Real.log Y) ^ (z - 1) := mul_pos hY0 hp
  have hexp : (Real.log Y) ^ (z - 2) = (Real.log Y) ^ (z - 1) / Real.log Y := by
    rw [show z - 2 = (z - 1) - 1 by ring, Real.rpow_sub_one hlog.ne']
  rw [Real.norm_eq_abs]
  have heq : |squarefreeSummatory z Y / (Y * (Real.log Y) ^ (z - 1)) -
      squarefreeLeadingConstant z| =
      |squarefreeSummatory z Y - Y * squarefreeLeadingConstant z * (Real.log Y) ^ (z - 1)| /
        (Y * (Real.log Y) ^ (z - 1)) := by
    calc
      _ = |(squarefreeSummatory z Y - Y * squarefreeLeadingConstant z *
          (Real.log Y) ^ (z - 1)) / (Y * (Real.log Y) ^ (z - 1))| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hden]
  rw [heq]
  calc
    _ ≤ (C * Y * (Real.log Y) ^ (z - 2)) / (Y * (Real.log Y) ^ (z - 1)) :=
      div_le_div_of_nonneg_right (hbound Y hY) hden.le
    _ = C / Real.log Y := by
      rw [hexp]
      field_simp
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
noncomputable def weightBaseExponent : ℝ := (1 - Real.log 2) / 2
noncomputable def weightExponent (τ : ℝ) : ℝ := weightBaseExponent + τ * Real.log 2
noncomputable def samplingTau : ℝ := 1 / 1000
noncomputable def amplificationExponent : ℝ := (8 / 5) * Real.log 2
theorem samplingTau_pos : 0 < samplingTau := by norm_num [samplingTau]
theorem weightBaseExponent_pos : 0 < weightBaseExponent := by
  have h := Real.log_two_lt_d9
  unfold weightBaseExponent
  linarith
theorem amplificationExponent_gt_one : 1 < amplificationExponent := by
  have h := Real.log_two_gt_d9
  unfold amplificationExponent
  linarith
theorem weightExponent_mono : Monotone weightExponent := by
  intro a b hab
  unfold weightExponent
  have hmul := mul_le_mul_of_nonneg_right hab
    (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  linarith
theorem samplingTau_weight_margins :
    2 * weightExponent samplingTau < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * weightExponent samplingTau ∧
      (229 / 1000 : ℝ) < 1 - 5 * weightExponent samplingTau := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  unfold weightExponent weightBaseExponent samplingTau
  constructor
  · linarith
  constructor <;> linarith
theorem weight_margins_of_le_samplingTau {τ : ℝ} (hτ : τ ≤ samplingTau) :
    2 * weightExponent τ < (32 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < 1 - 6 * weightExponent τ ∧
      (229 / 1000 : ℝ) < 1 - 5 * weightExponent τ := by
  have hm := weightExponent_mono hτ
  obtain ⟨h₂, h₆, h₅⟩ := samplingTau_weight_margins
  constructor
  · linarith
  constructor <;> linarith
theorem power_mul_log_isLittleO {a b : ℝ} (hab : a < b) :
    (fun B : ℝ => B ^ a * Real.log B) =o[atTop] (fun B => B ^ b) := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).mul_isBigO
    (isBigO_refl (fun B : ℝ => B ^ a) atTop)
  apply h.congr'
  · exact Eventually.of_forall (fun B => mul_comm _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [← Real.rpow_add hB]
    congr 1
    ring
theorem power_mul_log_div_power_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => (B ^ a * Real.log B) / B ^ b)
      atTop (𝓝 0) :=
  (power_mul_log_isLittleO hab).tendsto_div_nhds_zero
theorem sampling_entropy_isLittleO :
    (fun B : ℝ => B ^ (14 / 100 : ℝ) * Real.log B) =o[atTop]
      (fun B => B ^ (18 / 100 : ℝ)) :=
  power_mul_log_isLittleO (by norm_num)
theorem exp_power_log_sub_power_tendsto_zero {a b c : ℝ}
    (hab : a < b) (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun B : ℝ => Real.exp (C * (B ^ a * Real.log B) - c * B ^ b))
      atTop (𝓝 0) := by
  have hquot : Tendsto (fun B : ℝ => C * ((B ^ a * Real.log B) / B ^ b) - c)
      atTop (𝓝 (-c)) := by
    simpa using ((power_mul_log_div_power_tendsto_zero hab).const_mul C).sub_const c
  have hexponent := hquot.neg_mul_atTop (by linarith) (tendsto_rpow_atTop hb)
  have heq : (fun B : ℝ => (C * ((B ^ a * Real.log B) / B ^ b) - c) * B ^ b)
      =ᶠ[atTop] (fun B => C * (B ^ a * Real.log B) - c * B ^ b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    have hpow := (Real.rpow_pos_of_pos hB b).ne'
    field_simp
  exact Real.tendsto_exp_atBot.comp (hexponent.congr' heq)
theorem sampling_union_bound_tendsto_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun B : ℝ => Real.exp
      (C * (B ^ (14 / 100 : ℝ) * Real.log B) - c * B ^ (18 / 100 : ℝ)))
      atTop (𝓝 0) :=
  exp_power_log_sub_power_tendsto_zero (by norm_num) (by norm_num) hc C
theorem power_div_power_tendsto_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun B : ℝ => B ^ a / B ^ b) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem polynomial_div_primeCutoff_tendsto_zero {k : ℕ} (hk : k < 1000) :
    Tendsto (fun B : ℝ => B ^ k / B ^ (1000 : ℕ)) atTop (𝓝 0) := by
  have h : (k : ℝ) < (1000 : ℝ) := by exact_mod_cast hk
  have hlim := power_div_power_tendsto_zero h
  change Tendsto (fun B : ℝ => B ^ (k : ℝ) / B ^ ((1000 : ℕ) : ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
theorem log_power_div_power_tendsto_zero (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun B : ℝ => (Real.log B) ^ r / B ^ s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
theorem amplification_log_loss_tendsto_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun B : ℝ => B * (1000 * Real.log B) ^ α / B ^ α)
      atTop (𝓝 0) := by
  have h := (log_power_div_power_tendsto_zero α (sub_pos.mpr hα)).const_mul
    ((1000 : ℝ) ^ α)
  have heq : (fun B : ℝ => (1000 : ℝ) ^ α * ((Real.log B) ^ α / B ^ (α - 1)))
      =ᶠ[atTop] (fun B => B * (1000 * Real.log B) ^ α / B ^ α) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hB0 : 0 < B := lt_trans zero_lt_one hB
    have hpow : B ^ α ≠ 0 := (Real.rpow_pos_of_pos hB0 α).ne'
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) (Real.log_nonneg hB.le),
      Real.rpow_sub hB0, Real.rpow_one]
    field_simp
  simpa only [mul_zero] using h.congr' heq
theorem amplification_log_loss :
    Tendsto (fun B : ℝ => B * (1000 * Real.log B) ^ amplificationExponent /
      B ^ amplificationExponent) atTop (𝓝 0) :=
  amplification_log_loss_tendsto_zero amplificationExponent_gt_one
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
def PrimeCountingUpperBound (C y : ℝ) : Prop :=
  ∀ t : ℝ, y ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t
noncomputable def largePrimeSet (N y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
noncomputable def primeTupleCount (P : Finset ℕ) (h : ℕ) (N : ℝ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin h => P).filter
    (fun f => (∏ i, (f i : ℝ)) ≤ N)).card
private theorem card_filter_product_real {α β : Type*}
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (Q : α → β → Prop) [∀ a, DecidablePred (Q a)] :
    (((A.product B).filter (fun ab => Q ab.1 ab.2)).card : ℝ) =
      ∑ a ∈ A, ((B.filter (Q a)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_product' A B (fun a b => ((if Q a b then 1 else 0 : ℕ) : ℝ))
theorem prime_product_fiber_bound {P : Finset ℕ} {C y N r : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < (p : ℝ)) (hC : 0 ≤ C)
    (hy : 1 < y) (hN : 0 ≤ N) (hr : 0 < r)
    (hcount : PrimeCountingUpperBound C y) :
    ((P.filter (fun p : ℕ => r * (p : ℝ) ≤ N)).card : ℝ) ≤
      (C * N / Real.log y) * (1 / r) := by
  classical
  have hlogy : 0 < Real.log y := Real.log_pos hy
  by_cases ht : y ≤ N / r
  · have hsub : P.filter (fun p : ℕ => r * (p : ℝ) ≤ N) ⊆ Nat.primesLE ⌊N / r⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpN⟩ := Finset.mem_filter.mp hp
      apply Nat.mem_primesLE.mpr
      refine ⟨?_, (hP p hpP).1⟩
      apply Nat.le_floor
      exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hpN)
    have hcard : ((P.filter (fun p : ℕ => r * (p : ℝ) ≤ N)).card : ℝ) ≤
        Nat.primeCounting ⌊N / r⌋₊ := by
      have hc := Finset.card_le_card hsub
      rw [Nat.primesLE_card_eq_primeCounting] at hc
      exact_mod_cast hc
    have hlog : Real.log y ≤ Real.log (N / r) :=
      Real.log_le_log (lt_trans zero_lt_one hy) ht
    calc
      _ ≤ (Nat.primeCounting ⌊N / r⌋₊ : ℝ) := hcard
      _ ≤ C * (N / r) / Real.log (N / r) := hcount _ ht
      _ ≤ C * (N / r) / Real.log y :=
        div_le_div_of_nonneg_left (mul_nonneg hC (div_nonneg hN hr.le)) hlogy hlog
      _ = _ := by ring
  · have hemp : P.filter (fun p : ℕ => r * (p : ℝ) ≤ N) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpP, hpN⟩ := Finset.mem_filter.mp hp
      have hpupper : (p : ℝ) ≤ N / r :=
        (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hpN)
      exact ht ((hP p hpP).2.le.trans hpupper)
    rw [hemp]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
private theorem primeTupleCount_le_fibers (P : Finset ℕ) (h : ℕ) (N : ℝ) :
    (primeTupleCount P (h + 1) N : ℝ) ≤
      ∑ f ∈ Fintype.piFinset (fun _ : Fin h => P),
        ((P.filter (fun p : ℕ => (∏ i, (f i : ℝ)) * (p : ℝ) ≤ N)).card : ℝ) := by
  classical
  let A : Finset (Fin (h + 1) → ℕ) := (Fintype.piFinset fun _ : Fin (h + 1) => P).filter
    (fun f : Fin (h + 1) → ℕ => (∏ i, (f i : ℝ)) ≤ N)
  let B : Finset ((Fin h → ℕ) × ℕ) :=
    ((Fintype.piFinset fun _ : Fin h => P).product P).filter
      (fun fp : (Fin h → ℕ) × ℕ => (∏ i, (fp.1 i : ℝ)) * (fp.2 : ℝ) ≤ N)
  have hmap : Set.MapsTo (fun f : Fin (h + 1) → ℕ => (Fin.tail f, f 0)) A B := by
    intro f hf
    obtain ⟨hfP, hfN⟩ := Finset.mem_filter.mp hf
    have hall := Fintype.mem_piFinset.mp hfP
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hall i.succ), hall 0⟩, ?_⟩
    change (∏ i : Fin h, (f i.succ : ℝ)) * (f 0 : ℝ) ≤ N
    have hprod := Fin.prod_univ_succ (fun i : Fin (h + 1) => (f i : ℝ))
    rw [hprod] at hfN
    simpa only [mul_comm] using hfN
  have hinj : (↑A : Set (Fin (h + 1) → ℕ)).InjOn
      (fun f => (Fin.tail f, f 0)) := by
    intro f hf g hg heq
    have htail := congrArg Prod.fst heq
    have hzero := congrArg Prod.snd heq
    ext i
    exact Fin.cases hzero (fun j => congrFun htail j) i
  have hc : (A.card : ℝ) ≤ B.card := by
    exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ hmap hinj)
  calc
    _ = (A.card : ℝ) := rfl
    _ ≤ (B.card : ℝ) := hc
    _ = _ := card_filter_product_real (Fintype.piFinset fun _ : Fin h => P) P
      (fun (f : Fin h → ℕ) (p : ℕ) => (∏ i, (f i : ℝ)) * (p : ℝ) ≤ N)
theorem primeTupleCount_bound {P : Finset ℕ} {C y N : ℝ} (h : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ y < (p : ℝ)) (hC : 0 ≤ C)
    (hy : 1 < y) (hN : 0 ≤ N) (hcount : PrimeCountingUpperBound C y) :
    (primeTupleCount P (h + 1) N : ℝ) ≤
      (C * N / Real.log y) * (∑ p ∈ P, 1 / (p : ℝ)) ^ h := by
  classical
  calc
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin h => P),
        ((P.filter (fun p : ℕ => (∏ i, (f i : ℝ)) * (p : ℝ) ≤ N)).card : ℝ) :=
      primeTupleCount_le_fibers P h N
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin h => P),
        (C * N / Real.log y) * (1 / ∏ i, (f i : ℝ)) := by
      apply Finset.sum_le_sum
      intro f hf
      apply prime_product_fiber_bound hP hC hy hN _ hcount
      apply Finset.prod_pos
      intro i _
      exact lt_trans (lt_trans zero_lt_one hy)
        (hP (f i) (Fintype.mem_piFinset.mp hf i)).2
    _ = (C * N / Real.log y) * (∑ p ∈ P, 1 / (p : ℝ)) ^ h := by
      rw [← Finset.mul_sum, Finset.sum_pow']
      congr 1
      apply Finset.sum_congr rfl
      intro f _
      simp only [one_div, Finset.prod_inv_distrib]
theorem largePrimeTupleCount_bound {C y N : ℝ} (h : ℕ) (hC : 0 ≤ C)
    (hy : 1 < y) (hN : 0 ≤ N) (hcount : PrimeCountingUpperBound C y) :
    (primeTupleCount (largePrimeSet N y) (h + 1) N : ℝ) ≤
      (C * N / Real.log y) * (∑ p ∈ largePrimeSet N y, 1 / (p : ℝ)) ^ h := by
  apply primeTupleCount_bound h _ hC hy hN hcount
  intro p hp
  obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp hpP).2, hpy⟩
theorem largePrimeTupleCount_density_tendsto_zero (h : ℕ) {c C K : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hcount : ∀ᶠ N : ℝ in atTop, PrimeCountingUpperBound C (N ^ c))
    (hrecip : ∀ᶠ N : ℝ in atTop,
      (∑ p ∈ largePrimeSet N (N ^ c), 1 / (p : ℝ)) ≤ K) :
    Tendsto (fun N : ℝ =>
      (primeTupleCount (largePrimeSet N (N ^ c)) (h + 1) N : ℝ) / N)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℝ => Real.log (N ^ c)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hc)
  have hlim : Tendsto (fun N : ℝ => C * K ^ h / Real.log (N ^ c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [hcount, hrecip, eventually_gt_atTop (1 : ℝ)] with N hCN hKN hN
    have hN0 : 0 < N := lt_trans zero_lt_one hN
    have hy : 1 < N ^ c := Real.one_lt_rpow hN hc
    have hlogpos : 0 < Real.log (N ^ c) := Real.log_pos hy
    have hsum0 : 0 ≤ ∑ p ∈ largePrimeSet N (N ^ c), 1 / (p : ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      positivity
    have hpowers := pow_le_pow_left₀ hsum0 hKN h
    have hbound := (largePrimeTupleCount_bound h hC hy hN0.le hCN).trans
      (mul_le_mul_of_nonneg_left hpowers (by positivity))
    calc
      _ ≤ ((C * N / Real.log (N ^ c)) * K ^ h) / N :=
        div_le_div_of_nonneg_right hbound hN0.le
      _ = C * K ^ h / Real.log (N ^ c) := by field_simp
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def primeReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)
theorem primesLE_eq_filter (N : ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime := by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.two_le, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩
theorem primeReciprocalSum_remainder_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ M : ℝ, Tendsto (fun x : ℝ => primeReciprocalSum x - Real.log (Real.log x))
      atTop (𝓝 M) := by
  obtain ⟨M, C, _, hC⟩ := hM
  refine ⟨M, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simpa [Real.norm_eq_abs, primeReciprocalSum, primesLE_eq_filter] using hC x hx
theorem largePrimeSet_eq_sdiff {N y : ℝ} (hy : 0 ≤ y) :
    largePrimeSet N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊ := by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [largePrimeSet, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN, hp⟩, hpy⟩
    refine ⟨⟨hpN, hp⟩, ?_⟩
    rintro ⟨hpy', _⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN, hp⟩, hnot⟩
    refine ⟨⟨hpN, hp⟩, ?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h), hp⟩
theorem largePrimeSet_reciprocal_eq {N y : ℝ} (hy : 0 ≤ y) (hyN : y ≤ N) :
    (∑ p ∈ largePrimeSet N y, 1 / (p : ℝ)) = primeReciprocalSum N - primeReciprocalSum y := by
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊ := by
    intro p hp
    obtain ⟨hpy, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN), hp⟩
  rw [largePrimeSet_eq_sdiff hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
theorem largePrimeSet_reciprocal_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℝ => ∑ p ∈ largePrimeSet N (N ^ c), 1 / (p : ℝ))
      atTop (𝓝 (-Real.log c)) := by
  obtain ⟨M, hrem⟩ := primeReciprocalSum_remainder_tendsto hM
  have hpower : Tendsto (fun N : ℝ => N ^ c) atTop atTop := tendsto_rpow_atTop hc
  have hlim := (hrem.sub (hrem.comp hpower)).sub_const (Real.log c)
  have heq : (fun N : ℝ =>
      (primeReciprocalSum N - Real.log (Real.log N)) -
      (primeReciprocalSum (N ^ c) - Real.log (Real.log (N ^ c))) - Real.log c) =ᶠ[atTop]
      (fun N : ℝ => ∑ p ∈ largePrimeSet N (N ^ c), 1 / (p : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    have hN0 : 0 < N := lt_trans zero_lt_one hN
    have hlog : 0 < Real.log N := Real.log_pos hN
    have hpN : N ^ c ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN.le hc1
    rw [largePrimeSet_reciprocal_eq (Real.rpow_nonneg hN0.le c) hpN,
      Real.log_rpow hN0, Real.log_mul hc.ne' hlog.ne']
    ring
  simpa using hlim.congr' heq
namespace PublishedInputs
def ChebyshevPrimeCountingInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
    (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t
end PublishedInputs
theorem largePrimeTupleCount_tendsto_of_published
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hCheb : PublishedInputs.ChebyshevPrimeCountingInput)
    (h : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℝ =>
      (primeTupleCount (largePrimeSet N (N ^ c)) (h + 1) N : ℝ) / N)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hcount⟩ := hCheb
  have hrecip := largePrimeSet_reciprocal_tendsto hM hc hc1
  apply largePrimeTupleCount_density_tendsto_zero h hc hC
  · filter_upwards [(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (2 : ℝ))] with N hN
    intro t ht
    exact hcount t (hN.trans ht)
  · have hb := hrecip.eventually (Iio_mem_nhds (lt_add_one (-Real.log c)))
    exact hb.mono (fun _ hh => hh.le)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def bernoulliSubsetMass {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (∏ p ∈ S, q p) * ∏ p ∈ P \ S, (1 - q p)
theorem bernoulliSubsetMass_nonneg {α : Type*} [DecidableEq α]
    {P S : Finset α} {q : α → ℝ} (hS : S ⊆ P)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    0 ≤ bernoulliSubsetMass P q S := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem bernoulliSubsetMass_sum {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    ∑ S ∈ P.powerset, bernoulliSubsetMass P q S = 1 := by
  simp only [bernoulliSubsetMass]
  rw [← Finset.prod_add]
  simp
theorem bernoulliSubsetMass_tilt {α : Type*} [DecidableEq α]
    (P : Finset α) (q v : α → ℝ) :
    ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * (∏ p ∈ S, v p) =
      ∏ p ∈ P, (1 - q p + q p * v p) := by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S, q p * v p) * ∏ p ∈ P \ S, (1 - q p) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold bernoulliSubsetMass
      ring
    _ = _ := by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem bernoulliSubsetMass_complement_formula {α : Type*} [DecidableEq α]
    {P S : Finset α} (q : α → ℝ) (hS : S ⊆ P)
    (hq : ∀ p ∈ P, 1 - q p ≠ 0) :
    bernoulliSubsetMass P q S =
      (∏ p ∈ P, (1 - q p)) * ∏ p ∈ S, (q p / (1 - q p)) := by
  have hne : (∏ p ∈ S, (1 - q p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => hq p (hS hp))
  rw [Finset.prod_div_distrib]
  have hsplit := Finset.prod_sdiff hS (f := fun p => 1 - q p)
  rw [← hsplit]
  unfold bernoulliSubsetMass
  field_simp
theorem primeProduct_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S T : Finset ℕ} (hS : S ⊆ P) (hT : T ⊆ P)
    (heq : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  have hSF := Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF := Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF, ← hTF, heq]
noncomputable def primeProductMass (P : Finset ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, if (∏ p ∈ S, p) = n then
    bernoulliSubsetMass P (fun p => z / p) S else 0
theorem primeProductMass_at_product {P S : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) :
    primeProductMass P z (∏ p ∈ S, p) =
      bernoulliSubsetMass P (fun p => z / p) S := by
  classical
  unfold primeProductMass
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne : (∏ p ∈ T, p) ≠ ∏ p ∈ S, p :=
      fun heq => hTS (primeProduct_injective hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem primeProductMass_exact {P S : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P)
    (hz : ∀ p ∈ P, 1 - z / (p : ℝ) ≠ 0) :
    primeProductMass P z (∏ p ∈ S, p) =
      (∏ p ∈ P, (1 - z / (p : ℝ))) *
        ∏ p ∈ S, ((z / (p : ℝ)) / (1 - z / (p : ℝ))) := by
  rw [primeProductMass_at_product z hP hS]
  exact bernoulliSubsetMass_complement_formula _ hS hz
theorem primeProductMass_eq_zero {P : Finset ℕ} (z : ℝ) (n : ℕ)
    (hn : n ∉ P.powerset.image (fun S => ∏ p ∈ S, p)) :
    primeProductMass P z n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne : (∏ p ∈ S, p) ≠ n := fun heq =>
    hn (Finset.mem_image.mpr ⟨S, hS, heq⟩)
  simp [hne]
theorem primeProductMass_sum {P : Finset ℕ} (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ P.powerset.image (fun S => ∏ p ∈ S, p), primeProductMass P z n = 1 := by
  classical
  rw [Finset.sum_image]
  · calc
      _ = ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => z / (p : ℝ)) S := by
        apply Finset.sum_congr rfl
        intro S hS
        exact primeProductMass_at_product z hP (Finset.mem_powerset.mp hS)
      _ = 1 := bernoulliSubsetMass_sum P _
  · intro S hS T hT heq
    exact primeProduct_injective hP (Finset.mem_powerset.mp hS)
      (Finset.mem_powerset.mp hT) heq
theorem bernoulliSubsetMass_half {α : Type*} [DecidableEq α]
    {S T : Finset α} (hT : T ⊆ S) :
    bernoulliSubsetMass S (fun _ => (1 / 2 : ℝ)) T = (1 / 2 : ℝ) ^ S.card := by
  unfold bernoulliSubsetMass
  simp only [Finset.prod_const]
  norm_num only [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
  rw [← pow_add, add_comm T.card, Finset.card_sdiff_add_card_eq_card hT]
theorem fairSplit_weight_identity {α : Type*} [DecidableEq α]
    {S T : Finset α} (hT : T ⊆ S) (L R : ℝ) (hR : 0 ≤ R) :
    (L * Real.sqrt R * (1 / 2 : ℝ) ^ T.card) *
        (Real.sqrt R * (1 / 2 : ℝ) ^ (S \ T).card) =
      L * R * (1 / 2 : ℝ) ^ S.card := by
  calc
    _ = L * (Real.sqrt R * Real.sqrt R) *
        ((1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ (S \ T).card) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt hR, ← pow_add, add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]
theorem bernoulliSubsetMass_tilt_tail {α : Type*} [DecidableEq α]
    (P : Finset α) (q v : α → ℝ) (r : ℝ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1)
    (hv : ∀ p ∈ P, 0 ≤ v p) :
    r * (∑ S ∈ P.powerset, if r ≤ ∏ p ∈ S, v p then
      bernoulliSubsetMass P q S else 0) ≤
      ∏ p ∈ P, (1 - q p + q p * v p) := by
  classical
  rw [← bernoulliSubsetMass_tilt, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hSP := Finset.mem_powerset.mp hS
  have hmass := bernoulliSubsetMass_nonneg hSP hq
  split_ifs with h
  · nlinarith
  · simpa using mul_nonneg hmass (Finset.prod_nonneg (fun p hp => hv p (hSP hp)))
theorem bernoulliSubsetMass_count_exp {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (t : ℝ) :
    ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * Real.exp (t * S.card) =
      ∏ p ∈ P, (1 - q p + q p * Real.exp t) := by
  have hprod (S : Finset α) : (∏ _p ∈ S, Real.exp t) = Real.exp (t * S.card) := by
    rw [Finset.prod_const, ← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [hprod] using bernoulliSubsetMass_tilt P q (fun _ => Real.exp t)
theorem bernoulliSubsetMass_count_tail {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset, if k ≤ S.card then bernoulliSubsetMass P q S else 0) ≤
      Real.exp (-t * k) * ∏ p ∈ P, (1 - q p + q p * Real.exp t) := by
  classical
  have hbound : Real.exp (t * k) *
      (∑ S ∈ P.powerset, if k ≤ S.card then bernoulliSubsetMass P q S else 0) ≤
      ∏ p ∈ P, (1 - q p + q p * Real.exp t) := by
    rw [← bernoulliSubsetMass_count_exp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    have hmass := bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp hS) hq
    split_ifs with h
    · have hcast : (k : ℝ) ≤ S.card := by exact_mod_cast h
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcast ht)
      nlinarith
    · simpa using mul_nonneg hmass (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-t * k)).le
  have he : Real.exp (-t * k) * Real.exp (t * k) = 1 := by
    rw [← Real.exp_add]
    rw [show -t * (k : ℝ) + t * k = 0 by ring, Real.exp_zero]
  simpa only [← mul_assoc, he, one_mul] using hmul
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def categoricalSubsetMass {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (if S = ∅ then 1 - ∑ i ∈ P, q i else 0) +
    ∑ i ∈ P, if S = {i} then q i else 0
private theorem sum_singleton_kernel {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) :
    (∑ S ∈ P.powerset, ∑ i ∈ P, if S = {i} then w i else 0) = ∑ i ∈ P, w i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_powerset, Finset.singleton_subset_iff, hi]
@[simp] theorem categoricalSubsetMass_empty {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    categoricalSubsetMass P q ∅ = 1 - ∑ i ∈ P, q i := by
  simp [categoricalSubsetMass]
theorem categoricalSubsetMass_singleton {α : Type*} [DecidableEq α]
    {P : Finset α} (q : α → ℝ) {i : α} (hi : i ∈ P) :
    categoricalSubsetMass P q {i} = q i := by
  classical
  simp [categoricalSubsetMass, Finset.singleton_inj, hi]
theorem categoricalSubsetMass_sum {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    ∑ S ∈ P.powerset, categoricalSubsetMass P q S = 1 := by
  classical
  unfold categoricalSubsetMass
  rw [Finset.sum_add_distrib, sum_singleton_kernel]
  simp
theorem categoricalSubsetMass_nonneg {α : Type*} [DecidableEq α]
    {P S : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i)
    (hsum : ∑ i ∈ P, q i ≤ 1) : 0 ≤ categoricalSubsetMass P q S := by
  unfold categoricalSubsetMass
  apply add_nonneg
  · split_ifs <;> linarith
  · exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
private theorem complement_product_lower {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    1 - ∑ i ∈ P, q i ≤ ∏ i ∈ P, (1 - q i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hqP : ∀ j ∈ P, 0 ≤ q j ∧ q j ≤ 1 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hmul := mul_le_mul_of_nonneg_left (ih hqP) (sub_nonneg.mpr hqi.2)
    have hsum0 : 0 ≤ ∑ j ∈ P, q j := Finset.sum_nonneg (fun j hj => (hqP j hj).1)
    nlinarith
private theorem bernoulli_singleton_le {α : Type*} [DecidableEq α]
    {P : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    {i : α} (hi : i ∈ P) : bernoulliSubsetMass P q {i} ≤ q i := by
  have hp : (∏ j ∈ P \ {i}, (1 - q j)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j hj
      exact sub_nonneg.mpr (hq j (Finset.mem_sdiff.mp hj).1).2
    · intro j hj
      linarith [(hq j (Finset.mem_sdiff.mp hj).1).1]
  simpa [bernoulliSubsetMass] using mul_le_mul_of_nonneg_left hp (hq i hi).1
private theorem singleton_deficit_le {α : Type*} [DecidableEq α]
    {P : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    {i : α} (hi : i ∈ P) :
    q i - bernoulliSubsetMass P q {i} ≤ q i * (∑ j ∈ P, q j) := by
  have hqsub : ∀ j ∈ P \ {i}, 0 ≤ q j ∧ q j ≤ 1 :=
    fun j hj => hq j (Finset.mem_sdiff.mp hj).1
  have hprod := complement_product_lower (P \ {i}) q hqsub
  have hsum : (∑ j ∈ P \ {i}, q j) ≤ ∑ j ∈ P, q j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j hj _ => (hq j hj).1)
  have hmul := mul_le_mul_of_nonneg_left hprod (hq i hi).1
  have hmul' := mul_le_mul_of_nonneg_left hsum (hq i hi).1
  simp only [bernoulliSubsetMass, Finset.prod_singleton] at *
  nlinarith
theorem categorical_bernoulli_l1_eq {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset, |categoricalSubsetMass P q S - bernoulliSubsetMass P q S|) =
      2 * ∑ i ∈ P, (q i - bernoulliSubsetMass P q {i}) := by
  classical
  have hpoint (S : Finset α) (hS : S ∈ P.powerset) :
      |categoricalSubsetMass P q S - bernoulliSubsetMass P q S| =
      2 * (∑ i ∈ P, if S = {i} then q i - bernoulliSubsetMass P q {i} else 0) -
        (categoricalSubsetMass P q S - bernoulliSubsetMass P q S) := by
    by_cases hS0 : S = ∅
    · subst S
      have he := complement_product_lower P q hq
      simp only [categoricalSubsetMass_empty, bernoulliSubsetMass, Finset.prod_empty,
        Finset.sdiff_empty, one_mul] at *
      rw [abs_of_nonpos (by linarith)]
      simp
    · by_cases hs : ∃ i ∈ P, S = {i}
      · obtain ⟨i, hi, rfl⟩ := hs
        rw [categoricalSubsetMass_singleton q hi,
          abs_of_nonneg (sub_nonneg.mpr (bernoulli_singleton_le hq hi))]
        simp only [Finset.singleton_inj]
        simp [hi]
        ring
      · have hne (i : α) (hi : i ∈ P) : S ≠ {i} := fun heq => hs ⟨i, hi, heq⟩
        have hcat : categoricalSubsetMass P q S = 0 := by
          simp only [categoricalSubsetMass, if_neg hS0, zero_add]
          exact Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        have hd : (∑ i ∈ P, if S = {i} then q i - bernoulliSubsetMass P q {i} else 0) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        rw [hcat, hd, zero_sub, abs_neg,
          abs_of_nonneg (bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp hS) hq)]
        ring
  calc
    _ = ∑ S ∈ P.powerset,
        (2 * (∑ i ∈ P, if S = {i} then q i - bernoulliSubsetMass P q {i} else 0) -
          (categoricalSubsetMass P q S - bernoulliSubsetMass P q S)) :=
      Finset.sum_congr rfl hpoint
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_singleton_kernel]
      simp only [Finset.sum_sub_distrib, categoricalSubsetMass_sum, bernoulliSubsetMass_sum]
      ring
theorem categorical_bernoulli_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset, |categoricalSubsetMass P q S - bernoulliSubsetMass P q S|) ≤
      2 * (∑ i ∈ P, q i) ^ 2 := by
  rw [categorical_bernoulli_l1_eq P q hq]
  have h := Finset.sum_le_sum (s := P) (fun i hi => singleton_deficit_le hq hi)
  rw [← Finset.sum_mul] at h
  nlinarith
theorem categorical_bernoulli_test_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    (F : Finset α → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ S ∈ P.powerset, ‖F S‖ ≤ L) :
    ‖(∑ S ∈ P.powerset, (categoricalSubsetMass P q S : ℂ) * F S) -
      (∑ S ∈ P.powerset, (bernoulliSubsetMass P q S : ℂ) * F S)‖ ≤
      2 * L * (∑ i ∈ P, q i) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hnorm := norm_sum_le P.powerset
    (fun S => (categoricalSubsetMass P q S : ℂ) * F S -
      (bernoulliSubsetMass P q S : ℂ) * F S)
  refine hnorm.trans ?_
  calc
    _ ≤ ∑ S ∈ P.powerset,
        |categoricalSubsetMass P q S - bernoulliSubsetMass P q S| * L := by
      apply Finset.sum_le_sum
      intro S hS
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF S hS) (abs_nonneg _)
    _ = (∑ S ∈ P.powerset,
        |categoricalSubsetMass P q S - bernoulliSubsetMass P q S|) * L := by
      rw [Finset.sum_mul]
    _ ≤ (2 * (∑ i ∈ P, q i) ^ 2) * L :=
      mul_le_mul_of_nonneg_right (categorical_bernoulli_l1_le P q hq) hL
    _ = _ := by ring
theorem categorical_bernoulli_uniform_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ S ∈ P.powerset,
      |categoricalSubsetMass P (fun _ => u) S - bernoulliSubsetMass P (fun _ => u) S|) ≤
      2 * (P.card : ℝ) ^ 2 * u ^ 2 := by
  have h := categorical_bernoulli_l1_le P (fun _ => u) (fun _ _ => ⟨hu0, hu1⟩)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc] using h
theorem categorical_bernoulli_prime_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) {p : ℕ} (hp : p.Prime) :
    (∑ S ∈ P.powerset,
      |categoricalSubsetMass P (fun _ => 1 / (p : ℝ)) S -
        bernoulliSubsetMass P (fun _ => 1 / (p : ℝ)) S|) ≤
      2 * (P.card : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h := categorical_bernoulli_uniform_l1_le P
    (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    ((div_le_one (by positivity : (0 : ℝ) < p)).mpr hpR)
  simpa only [div_pow, one_pow, mul_one_div] using h
theorem categorical_prime_mass_nonneg {α : Type*} [DecidableEq α]
    (P S : Finset α) {p : ℕ} (hp : p.Prime) (hcard : P.card ≤ p) :
    0 ≤ categoricalSubsetMass P (fun _ => 1 / (p : ℝ)) S := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply categoricalSubsetMass_nonneg
  · intro i hi
    positivity
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hpR).mpr (by exact_mod_cast hcard)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def finiteProductMass {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)
theorem finiteProductMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (ha : ∀ i x, 0 ≤ a i x) (x : ∀ i, Ω i) :
    0 ≤ finiteProductMass a x :=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem finiteProductMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a : ∀ i, Ω i → ℝ)
    (ha : ∀ i, ∑ x, a i x = 1) : ∑ x, finiteProductMass a x = 1 := by
  classical
  unfold finiteProductMass
  rw [← Fintype.prod_sum]
  simp only [ha, Finset.prod_const_one]
private theorem finiteProductMass_coordinate_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (a b : ∀ i, Ω i → ℝ) (i : ι)
    (ha : ∀ j x, 0 ≤ a j x) (ha1 : ∀ j, ∑ x, a j x = 1)
    (hab : ∀ j, j ≠ i → ∀ x, a j x = b j x) :
    (∑ x, |finiteProductMass a x - finiteProductMass b x|) =
      ∑ y, |a i y - b i y| := by
  classical
  let c : ∀ j, Ω j → ℝ := fun j y => if j = i then |a j y - b j y| else a j y
  have hp (x : ∀ j, Ω j) :
      |finiteProductMass a x - finiteProductMass b x| = finiteProductMass c x := by
    have hr : (∏ j ∈ Finset.univ.erase i, a j (x j)) =
        ∏ j ∈ Finset.univ.erase i, b j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hab j (Finset.ne_of_mem_erase hj) (x j)
    have hcr : (∏ j ∈ Finset.univ.erase i, c j (x j)) =
        ∏ j ∈ Finset.univ.erase i, a j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c, Finset.ne_of_mem_erase hj]
    unfold finiteProductMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i), ← hr,
      ← sub_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i), hcr]
    simp [c]
  simp_rw [hp]
  unfold finiteProductMass
  rw [← Fintype.prod_sum]
  have hc (j : ι) : (∑ y, c j y) = if j = i then (∑ y, |a j y - b j y|) else 1 := by
    by_cases hj : j = i
    · simp [c, hj]
    · simp [c, hj, ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y, |a j y - b j y|)
theorem finiteProductMass_l1_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a b : ∀ i, Ω i → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (ha1 : ∀ i, ∑ x, a i x = 1) (hb1 : ∀ i, ∑ x, b i x = 1) :
    (∑ x, |finiteProductMass a x - finiteProductMass b x|) ≤
      ∑ i, ∑ y, |a i y - b i y| := by
  classical
  let mix (s : Finset ι) : ∀ i, Ω i → ℝ := fun i y => if i ∈ s then a i y else b i y
  have hm (s : Finset ι) (i : ι) (y : Ω i) : 0 ≤ mix s i y := by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s : Finset ι) (i : ι) : ∑ y, mix s i y = 1 := by
    by_cases hi : i ∈ s <;> simp [mix, hi, ha1, hb1]
  have h (s : Finset ι) :
      (∑ x, |finiteProductMass (mix s) x - finiteProductMass b x|) ≤
        ∑ i ∈ s, ∑ y, |a i y - b i y| := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq := finiteProductMass_coordinate_l1 (mix (insert i s)) (mix s) i
        (hm _) (hm1 _) (by
          intro j hji y
          simp [mix, hji])
      have ht : (∑ x, |finiteProductMass (mix (insert i s)) x - finiteProductMass b x|) ≤
          (∑ x, |finiteProductMass (mix (insert i s)) x - finiteProductMass (mix s) x|) +
            ∑ x, |finiteProductMass (mix s) x - finiteProductMass b x| := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        exact abs_sub_le _ _ _
      rw [heq] at ht
      simp only [mix, Finset.mem_insert_self, ↓reduceIte, hi] at ht
      rw [Finset.sum_insert hi]
      linarith
  simpa [mix] using h Finset.univ
theorem finiteProductMass_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a b : ∀ i, Ω i → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (ha1 : ∀ i, ∑ x, a i x = 1) (hb1 : ∀ i, ∑ x, b i x = 1)
    (F : (∀ i, Ω i) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (finiteProductMass a x : ℂ) * F x) -
      (∑ x, (finiteProductMass b x : ℂ) * F x)‖ ≤
      L * ∑ i, ∑ y, |a i y - b i y| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ‖(finiteProductMass a x : ℂ) * F x -
        (finiteProductMass b x : ℂ) * F x‖ := norm_sum_le _ _
    _ ≤ ∑ x, |finiteProductMass a x - finiteProductMass b x| * L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x, |finiteProductMass a x - finiteProductMass b x| := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finiteProductMass_l1_le a b ha hb ha1 hb1) hL
noncomputable def categoricalProductMass {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ) (x : ι → P.powerset) : ℝ :=
  finiteProductMass (fun i S => categoricalSubsetMass P (q i) S.val) x
noncomputable def bernoulliProductMass {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ) (x : ι → P.powerset) : ℝ :=
  finiteProductMass (fun i S => bernoulliSubsetMass P (q i) S.val) x
theorem categoricalProduct_l1_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1) :
    (∑ x, |categoricalProductMass P q x - bernoulliProductMass P q x|) ≤
      2 * ∑ i, (∑ j ∈ P, q i j) ^ 2 := by
  classical
  have h := finiteProductMass_l1_le
    (fun i (S : P.powerset) => categoricalSubsetMass P (q i) S.val)
    (fun i (S : P.powerset) => bernoulliSubsetMass P (q i) S.val)
    (fun i _ => categoricalSubsetMass_nonneg (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using categoricalSubsetMass_sum P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (q i))
  refine h.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ∑ S ∈ P.powerset, |categoricalSubsetMass P (q i) S -
        bernoulliSubsetMass P (q i) S| := Finset.sum_coe_sort _ _
    _ ≤ _ := categorical_bernoulli_l1_le P (q i) (hq i)
theorem categoricalProduct_test_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1)
    (F : (ι → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (categoricalProductMass P q x : ℂ) * F x) -
      (∑ x, (bernoulliProductMass P q x : ℂ) * F x)‖ ≤
      2 * L * ∑ i, (∑ j ∈ P, q i j) ^ 2 := by
  classical
  have h := finiteProductMass_test_bound
    (fun i (S : P.powerset) => categoricalSubsetMass P (q i) S.val)
    (fun i (S : P.powerset) => bernoulliSubsetMass P (q i) S.val)
    (fun i _ => categoricalSubsetMass_nonneg (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using categoricalSubsetMass_sum P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (q i))
    F hL hF
  refine h.trans ?_
  calc
    _ ≤ L * ∑ i, 2 * (∑ j ∈ P, q i j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ S ∈ P.powerset, |categoricalSubsetMass P (q i) S -
            bernoulliSubsetMass P (q i) S| := Finset.sum_coe_sort _ _
        _ ≤ _ := categorical_bernoulli_l1_le P (q i) (hq i)
    _ = _ := by rw [← Finset.mul_sum]; ring
private theorem prime_site_probability_square_sum {α : Type*}
    (P : Finset α) (Q : Finset ℕ) :
    (∑ p : Q, (∑ _j ∈ P, 1 / (p.val : ℝ)) ^ 2) =
      (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  rw [show (∑ p : Q, (∑ _j ∈ P, 1 / (p.val : ℝ)) ^ 2) =
    ∑ p ∈ Q, (∑ _j ∈ P, 1 / (p : ℝ)) ^ 2 from
      Finset.sum_coe_sort Q (fun p => (∑ _j ∈ P, 1 / (p : ℝ)) ^ 2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_pow]
theorem categoricalPrimeProduct_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hcard : ∀ p ∈ Q, P.card ≤ p) :
    (∑ x, |categoricalProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x -
      bernoulliProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x|) ≤
      2 * (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  have hq (p : Q) (j : α) (_hj : j ∈ P) :
      0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have hs (p : Q) : (∑ _j ∈ P, 1 / (p.val : ℝ)) ≤ 1 := by
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h := categoricalProduct_l1_le P (fun (p : Q) _ => 1 / (p.val : ℝ)) hq hs
  rw [prime_site_probability_square_sum] at h
  simpa only [mul_assoc] using h
theorem categoricalPrimeProduct_test_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hcard : ∀ p ∈ Q, P.card ≤ p)
    (F : (Q → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (categoricalProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x : ℂ) * F x) -
      (∑ x, (bernoulliProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x : ℂ) * F x)‖ ≤
      2 * L * (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  have hq (p : Q) (j : α) (_hj : j ∈ P) :
      0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have hs (p : Q) : (∑ _j ∈ P, 1 / (p.val : ℝ)) ≤ 1 := by
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h := categoricalProduct_test_bound P (fun (p : Q) _ => 1 / (p.val : ℝ)) hq hs F hL hF
  rw [prime_site_probability_square_sum] at h
  simpa only [mul_assoc] using h
noncomputable def bernoulliBitMass (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
theorem bernoulliBitMass_sum (q : ℝ) : ∑ b, bernoulliBitMass q b = 1 := by
  simp [bernoulliBitMass]
theorem bernoulliBitMass_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool) :
    0 ≤ bernoulliBitMass q b := by
  cases b <;> simp only [bernoulliBitMass, Bool.false_eq_true, ↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1
theorem bernoulliBitMass_l1 (q r : ℝ) :
    (∑ b, |bernoulliBitMass q b - bernoulliBitMass r b|) = 2 * |q - r| := by
  simp only [Fintype.sum_bool, bernoulliBitMass, Bool.false_eq_true, ↓reduceIte]
  rw [show 1 - q - (1 - r) = -(q - r) by ring, abs_neg]
  ring
noncomputable def subsetHitEquiv {α : Type*} [DecidableEq α] (P : Finset α) :
    P.powerset ≃ (P → Bool) where
  toFun S i := decide (i.val ∈ S.val)
  invFun f := ⟨P.filter (fun i => ∃ hi : i ∈ P, f ⟨i, hi⟩ = true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hi⟩
      exact hi
    · intro hi
      have hiP := Finset.mem_powerset.mp S.property hi
      exact ⟨hiP, hiP, hi⟩
  right_inv f := by
    funext i
    change decide (i.val ∈ P.filter (fun j => ∃ hj : j ∈ P, f ⟨j, hj⟩ = true)) = f i
    cases hf : f i <;> simp [Finset.mem_filter, i.property, hf]
theorem bernoulliSubsetMass_eq_product {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : P.powerset) :
    finiteProductMass (fun (i : P) => bernoulliBitMass (q i.val)) (subsetHitEquiv P S) =
      bernoulliSubsetMass P q S.val := by
  classical
  have hp : finiteProductMass (fun (i : P) => bernoulliBitMass (q i.val))
      (subsetHitEquiv P S) = ∏ i : P, if i.val ∈ S.val then q i.val else 1 - q i.val := by
    unfold finiteProductMass
    apply Finset.prod_congr rfl
    intro i _
    simp [bernoulliBitMass, subsetHitEquiv]
  rw [hp, show (∏ i : P, if i.val ∈ S.val then q i.val else 1 - q i.val) =
    ∏ i ∈ P, if i ∈ S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i ∈ S.val then q i else 1 - q i), Finset.prod_ite]
  have hs : P.filter (fun i => i ∈ S.val) = S.val := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc : P.filter (fun i => i ∉ S.val) = P \ S.val := by
    ext i
    simp
  rw [hs, hc]
  rfl
theorem bernoulliSubsetMass_l1_perturb {α : Type*} [DecidableEq α]
    (P : Finset α) (q r : α → ℝ)
    (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i ∈ P, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ S ∈ P.powerset, |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S|) ≤
      2 * ∑ i ∈ P, |q i - r i| := by
  classical
  have h := finiteProductMass_l1_le
    (fun (i : P) => bernoulliBitMass (q i.val))
    (fun (i : P) => bernoulliBitMass (r i.val))
    (fun i b => bernoulliBitMass_nonneg (hq i.val i.property) b)
    (fun i b => bernoulliBitMass_nonneg (hr i.val i.property) b)
    (fun i => bernoulliBitMass_sum (q i.val)) (fun i => bernoulliBitMass_sum (r i.val))
  rw [← (subsetHitEquiv P).sum_comp
    (fun x => |finiteProductMass (fun (i : P) => bernoulliBitMass (q i.val)) x -
      finiteProductMass (fun (i : P) => bernoulliBitMass (r i.val)) x|)] at h
  simp_rw [bernoulliSubsetMass_eq_product, bernoulliBitMass_l1] at h
  have hl : (∑ S : P.powerset, |bernoulliSubsetMass P q S.val - bernoulliSubsetMass P r S.val|) =
      ∑ S ∈ P.powerset, |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S| :=
    Finset.sum_coe_sort P.powerset (fun S => |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S|)
  rw [hl, show (∑ i : P, 2 * |q i.val - r i.val|) = ∑ i ∈ P, 2 * |q i - r i| from
    Finset.sum_coe_sort P (fun i => 2 * |q i - r i|), ← Finset.mul_sum] at h
  exact h
theorem bernoulliProduct_l1_perturb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (P : Finset α) (q r : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hr : ∀ i j, j ∈ P → 0 ≤ r i j ∧ r i j ≤ 1) :
    (∑ x, |bernoulliProductMass P q x - bernoulliProductMass P r x|) ≤
      2 * ∑ i, ∑ j ∈ P, |q i j - r i j| := by
  classical
  have h := finiteProductMass_l1_le
    (fun i (S : P.powerset) => bernoulliSubsetMass P (q i) S.val)
    (fun i (S : P.powerset) => bernoulliSubsetMass P (r i) S.val)
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hq i))
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hr i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (r i))
  refine h.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ∑ S ∈ P.powerset, |bernoulliSubsetMass P (q i) S -
        bernoulliSubsetMass P (r i) S| := Finset.sum_coe_sort _ _
    _ ≤ _ := bernoulliSubsetMass_l1_perturb P (q i) (r i) (hq i) (hr i)
theorem finiteMass_test_bound_of_l1 {Ω : Type*} [Fintype Ω]
    (a b : Ω → ℝ) (F : Ω → ℂ) {L ε : ℝ} (hL : 0 ≤ L)
    (hF : ∀ x, ‖F x‖ ≤ L) (hε : (∑ x, |a x - b x|) ≤ ε) :
    ‖(∑ x, (a x : ℂ) * F x) - (∑ x, (b x : ℂ) * F x)‖ ≤ L * ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ‖(a x : ℂ) * F x - (b x : ℂ) * F x‖ := norm_sum_le _ _
    _ ≤ ∑ x, |a x - b x| * L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x, |a x - b x| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hε hL
theorem bernoulliProduct_test_perturb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (P : Finset α) (q r : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hr : ∀ i j, j ∈ P → 0 ≤ r i j ∧ r i j ≤ 1)
    (F : (ι → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (bernoulliProductMass P q x : ℂ) * F x) -
      (∑ x, (bernoulliProductMass P r x : ℂ) * F x)‖ ≤
      2 * L * ∑ i, ∑ j ∈ P, |q i j - r i j| := by
  have h := finiteMass_test_bound_of_l1 _ _ F hL hF (bernoulliProduct_l1_perturb P q r hq hr)
  simpa only [mul_left_comm, mul_assoc] using h
theorem categoricalProduct_l1_perturb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (P : Finset α) (q r : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hr : ∀ i j, j ∈ P → 0 ≤ r i j ∧ r i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1) :
    (∑ x, |categoricalProductMass P q x - bernoulliProductMass P r x|) ≤
      2 * (∑ i, (∑ j ∈ P, q i j) ^ 2) + 2 * ∑ i, ∑ j ∈ P, |q i j - r i j| := by
  have ht : (∑ x, |categoricalProductMass P q x - bernoulliProductMass P r x|) ≤
      (∑ x, |categoricalProductMass P q x - bernoulliProductMass P q x|) +
        ∑ x, |bernoulliProductMass P q x - bernoulliProductMass P r x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x _ => abs_sub_le _ _ _)
  exact ht.trans (add_le_add (categoricalProduct_l1_le P q hq hsum)
    (bernoulliProduct_l1_perturb P q r hq hr))
theorem reciprocal_exclusion_perturb {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hMp : 2 * M ≤ p) : |1 / (p - M) - 1 / p| ≤ 2 * M / p ^ 2 := by
  have hd : 0 < p - M := by linarith
  have he : 1 / (p - M) - 1 / p = M / (p * (p - M)) := by
    field_simp
    ring
  rw [he, abs_of_nonneg (div_nonneg hM (mul_pos hp hd).le)]
  apply (div_le_div_iff₀ (mul_pos hp hd) (sq_pos_of_pos hp)).mpr
  have h := mul_nonneg (mul_nonneg hM hp.le) (sub_nonneg.mpr hMp)
  nlinarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def finitePushMass {A B : Type*} [Fintype A]
    (a : A → ℝ) (f : A → B) (y : B) : ℝ := by
  classical
  exact ∑ x, if f x = y then a x else 0
theorem finitePushMass_test {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (f : A → B) (F : B → ℂ) :
    (∑ y, (finitePushMass a f y : ℂ) * F y) = ∑ x, (a x : ℂ) * F (f x) := by
  classical
  calc
    _ = ∑ y, ∑ x, if f x = y then (a x : ℂ) * F y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [finitePushMass, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x, ∑ y, if f x = y then (a x : ℂ) * F y else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp
theorem finiteProductMass_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (y : ∀ i, B i) :
    finiteProductMass (fun i => finitePushMass (a i) (f i)) y =
      finitePushMass (finiteProductMass a) (fun x i => f i (x i)) y := by
  classical
  unfold finiteProductMass finitePushMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f i (x i)) = y
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hne : ∃ i, f i (x i) ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem finiteProductMass_pushforward_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (F : (∀ i, B i) → ℂ) :
    (∑ y, (finiteProductMass (fun i => finitePushMass (a i) (f i)) y : ℂ) * F y) =
      ∑ x, (finiteProductMass a x : ℂ) * F (fun i => f i (x i)) := by
  simp_rw [finiteProductMass_pushforward]
  exact finitePushMass_test _ _ _
noncomputable def conditionalFairSplitMass (hit : Bool) (b : Bool × Bool) : ℝ :=
  if hit then bernoulliBitMass (1 / 2) b.1 * bernoulliBitMass (1 / 2) b.2
  else if b = (false, false) then 1 else 0
noncomputable def sameSiteTwoSplitMass (q : ℝ) (b : Bool × Bool) : ℝ :=
  ∑ hit, bernoulliBitMass q hit * conditionalFairSplitMass hit b
theorem conditionalFairSplitMass_sum (hit : Bool) : ∑ b, conditionalFairSplitMass hit b = 1 := by
  cases hit <;> norm_num [conditionalFairSplitMass, bernoulliBitMass,
    Fintype.sum_prod_type, Fintype.sum_bool]
theorem sameSiteTwoSplitMass_formula (q : ℝ) (b : Bool × Bool) :
    sameSiteTwoSplitMass q b = if b = (false, false) then 1 - 3 * q / 4 else q / 4 := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [sameSiteTwoSplitMass, conditionalFairSplitMass, bernoulliBitMass] <;> ring
theorem sameSiteTwoSplitMass_sum (q : ℝ) : ∑ b, sameSiteTwoSplitMass q b = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sameSiteTwoSplitMass_formula]
  norm_num
  ring
theorem sameSiteTwoSplitMass_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool × Bool) :
    0 ≤ sameSiteTwoSplitMass q b := by
  rw [sameSiteTwoSplitMass_formula]
  split_ifs <;> linarith [hq.1, hq.2]
abbrev SplitCategories := ((Finset.univ : Finset (Fin 3)).powerset : Type)
def splitCategory (b : Bool × Bool) : SplitCategories :=
  ⟨match b with
    | (true, true) => {0}
    | (true, false) => {1}
    | (false, true) => {2}
    | (false, false) => ∅,
    Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
theorem sameSiteTwoSplitMass_categories (q : ℝ) (S : SplitCategories) :
    finitePushMass (sameSiteTwoSplitMass q) splitCategory S =
      categoricalSubsetMass Finset.univ (fun _ : Fin 3 => q / 4) S.val := by
  simp [finitePushMass, sameSiteTwoSplitMass_formula, splitCategory,
    categoricalSubsetMass, Fintype.sum_prod_type, Fin.sum_univ_succ, Subtype.ext_iff, eq_comm]
  ring_nf
theorem threeCategoryBernoulli_factor (q : ℝ) (S : SplitCategories) :
    bernoulliSubsetMass Finset.univ (fun _ : Fin 3 => q) S.val =
      bernoulliBitMass q (decide ((0 : Fin 3) ∈ S.val)) *
      bernoulliBitMass q (decide ((1 : Fin 3) ∈ S.val)) *
      bernoulliBitMass q (decide ((2 : Fin 3) ∈ S.val)) := by
  have h := bernoulliSubsetMass_eq_product (Finset.univ : Finset (Fin 3)) (fun _ => q) S
  change (∏ i : (Finset.univ : Finset (Fin 3)),
    bernoulliBitMass q (decide (i.val ∈ S.val))) = _ at h
  rw [show (∏ i : (Finset.univ : Finset (Fin 3)),
      bernoulliBitMass q (decide (i.val ∈ S.val))) =
        ∏ i : Fin 3, bernoulliBitMass q (decide (i ∈ S.val)) from
          Finset.prod_coe_sort (Finset.univ : Finset (Fin 3))
            (fun i => bernoulliBitMass q (decide (i ∈ S.val))), Fin.prod_univ_three] at h
  exact h.symm
theorem independentCategoryProductMass_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y : ι → SplitCategories) :
    bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i) y =
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((0 : Fin 3) ∈ (y i).val)) *
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((1 : Fin 3) ∈ (y i).val)) *
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((2 : Fin 3) ∈ (y i).val)) := by
  unfold bernoulliProductMass finiteProductMass
  simp_rw [threeCategoryBernoulli_factor]
  simp only [Finset.prod_mul_distrib]
noncomputable def sameSiteTwoSplitProductMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Bool × Bool) : ℝ :=
  finiteProductMass (fun i => sameSiteTwoSplitMass (q i)) x
theorem sameSiteTwoSplitProductMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) : ∑ x, sameSiteTwoSplitProductMass q x = 1 :=
  finiteProductMass_sum _ (fun i => sameSiteTwoSplitMass_sum (q i))
theorem sameSiteTwoSplitProductMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ι → Bool × Bool) :
    0 ≤ sameSiteTwoSplitProductMass q x :=
  finiteProductMass_nonneg _ (fun i b => sameSiteTwoSplitMass_nonneg (hq i) b) x
theorem sameSiteTwoSplitProduct_categories {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (F : (ι → SplitCategories) → ℂ) :
    (∑ x, (sameSiteTwoSplitProductMass q x : ℂ) * F (fun i => splitCategory (x i))) =
      ∑ y, (categoricalProductMass Finset.univ (fun i (_ : Fin 3) => q i / 4) y : ℂ) * F y := by
  have h := finiteProductMass_pushforward_test (fun i => sameSiteTwoSplitMass (q i))
    (fun _ => splitCategory) F
  unfold finiteProductMass at h
  simp_rw [sameSiteTwoSplitMass_categories] at h
  exact h.symm
theorem sameSiteTwoSplitProduct_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (F : (ι → SplitCategories) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass q x : ℂ) * F (fun i => splitCategory (x i))) -
      (∑ y, (bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i / 4) y : ℂ) * F y)‖ ≤
      (9 / 8 : ℝ) * L * ∑ i, (q i) ^ 2 := by
  rw [sameSiteTwoSplitProduct_categories]
  have hq' (i : ι) (j : Fin 3) (_hj : j ∈ (Finset.univ : Finset (Fin 3))) :
      0 ≤ q i / 4 ∧ q i / 4 ≤ 1 := by
    constructor <;> linarith [(hq i).1, (hq i).2]
  have hs (i : ι) : (∑ _j ∈ (Finset.univ : Finset (Fin 3)), q i / 4) ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith [(hq i).2]
  have h := categoricalProduct_test_bound Finset.univ (fun i (_ : Fin 3) => q i / 4)
    hq' hs F hL hF
  have he (i : ι) : (∑ _j ∈ (Finset.univ : Finset (Fin 3)), q i / 4) ^ 2 =
      (9 / 16 : ℝ) * (q i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  convert h using 1
  ring
theorem sameSiteTwoSplitPrime_test_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (F : (Q → SplitCategories) → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x : ℂ) *
        F (fun p => splitCategory (x p))) -
      (∑ y, (bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y : ℂ) * F y)‖ ≤
      (9 / 8 : ℝ) * L * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  have hq (p : Q) : 0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have h := sameSiteTwoSplitProduct_test_bound (fun p : Q => 1 / (p.val : ℝ)) hq F hL hF
  have hs : (∑ p : Q, (1 / (p.val : ℝ)) ^ 2) = ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
    simp only [div_pow, one_pow]
    exact Finset.sum_coe_sort Q (fun p => 1 / (p : ℝ) ^ 2)
  rw [hs] at h
  simpa only [div_div, mul_comm _ (4 : ℝ)] using h
noncomputable def categoryPrimeProduct (Q : Finset ℕ) (k : Fin 3)
    (y : Q → SplitCategories) : ℕ :=
  ∏ p, if k ∈ (y p).val then p.val else 1
noncomputable def independentSplitProducts (Q : Finset ℕ) (y : Q → SplitCategories) : ℕ × ℕ :=
  (categoryPrimeProduct Q 0 y * categoryPrimeProduct Q 1 y,
    categoryPrimeProduct Q 0 y * categoryPrimeProduct Q 2 y)
noncomputable def actualSplitProducts (Q : Finset ℕ) (x : Q → Bool × Bool) : ℕ × ℕ :=
  (∏ p, if (x p).1 then p.val else 1, ∏ p, if (x p).2 then p.val else 1)
theorem independentSplitProducts_of_actual (Q : Finset ℕ) (x : Q → Bool × Bool) :
    independentSplitProducts Q (fun p => splitCategory (x p)) = actualSplitProducts Q x := by
  apply Prod.ext
  · change (∏ p : Q, if (0 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) *
        (∏ p : Q, if (1 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a, b⟩
    cases a <;> cases b <;> simp [splitCategory]
  · change (∏ p : Q, if (0 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) *
        (∏ p : Q, if (2 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a, b⟩
    cases a <;> cases b <;> simp [splitCategory]
theorem twoSplitPrimeProducts_test_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : ℕ × ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ z, ‖F z‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x : ℂ) *
        F (actualSplitProducts Q x)) -
      (∑ y, (bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y : ℂ) *
          F (independentSplitProducts Q y))‖ ≤
      (9 / 8 : ℝ) * L * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  have h := sameSiteTwoSplitPrime_test_bound Q hQ (fun y => F (independentSplitProducts Q y))
    hL (fun y => hF _)
  simpa only [independentSplitProducts_of_actual] using h
open Classical in
theorem twoSplitPrimeProducts_cell_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (A B : Set ℕ) :
    |(∑ x, if (actualSplitProducts Q x).1 ∈ A ∧ (actualSplitProducts Q x).2 ∈ B then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) -
      (∑ y, if (independentSplitProducts Q y).1 ∈ A ∧ (independentSplitProducts Q y).2 ∈ B then
        bernoulliProductMass Finset.univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0)| ≤
      (9 / 8 : ℝ) * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  let F : ℕ × ℕ → ℂ := fun z => if z.1 ∈ A ∧ z.2 ∈ B then 1 else 0
  have hF (z : ℕ × ℕ) : ‖F z‖ ≤ (1 : ℝ) := by
    dsimp [F]
    split_ifs <;> norm_num
  have h := twoSplitPrimeProducts_test_bound Q hQ F (by norm_num : (0 : ℝ) ≤ 1) hF
  simp only [F, mul_ite, mul_one, mul_zero] at h
  have hc (P : Prop) [Decidable P] (a : ℝ) :
      (if P then (a : ℂ) else 0) = ((if P then a else 0 : ℝ) : ℂ) := by
    split_ifs <;> rfl
  simp_rw [hc] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [mul_one] using h
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset
theorem sum_reciprocal_square_tail (Q : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hQ : ∀ q ∈ Q, N < q) : (∑ q ∈ Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let M := max N (Q.sup id)
  have hsub : Q ⊆ Ioc N M := by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M, 1 / (q : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hN (le_max_left _ _))
    _ ≤ _ := sub_le_self _ (by positivity)
open Classical in
theorem twoSplitPrimeProducts_cell_tail_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (A B : Set ℕ) :
    |(∑ x, if (actualSplitProducts Q x).1 ∈ A ∧ (actualSplitProducts Q x).2 ∈ B then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) -
      (∑ y, if (independentSplitProducts Q y).1 ∈ A ∧ (independentSplitProducts Q y).2 ∈ B then
        bernoulliProductMass univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0)| ≤
      9 / (8 * N : ℝ) := by
  calc
    _ ≤ (9 / 8 : ℝ) * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 :=
      twoSplitPrimeProducts_cell_bound Q hQ A B
    _ ≤ (9 / 8 : ℝ) * (1 / N) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail Q hN hcut) (by norm_num)
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset
theorem log_one_sub_add_error {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x) + x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_of_nonneg hx, add_comm] using h
  have hden : 0 < 1 - x := by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
theorem finite_log_product_error {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    |Real.log (∏ i ∈ P, (1 - x i)) + ∑ i ∈ P, x i| ≤ 2 * ∑ i ∈ P, (x i) ^ 2 := by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]), ← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ P, |Real.log (1 - x i) + x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P, 2 * (x i) ^ 2 := sum_le_sum fun i hi =>
      log_one_sub_add_error (hx i hi).1 (hx i hi).2
    _ = _ := (mul_sum _ _ _).symm
theorem prime_log_product_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ P, N < p) :
    |Real.log (∏ p ∈ P, (1 - z / (p : ℝ))) + z * ∑ p ∈ P, 1 / (p : ℝ)| ≤
      2 * z ^ 2 / (N : ℝ) := by
  have hx (p : ℕ) (hp : p ∈ P) : 0 ≤ z / (p : ℝ) ∧ z / (p : ℝ) ≤ 1 / 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le, (div_le_iff₀ hp0).mpr (by linarith)⟩
  have h := finite_log_product_error P (fun p => z / (p : ℝ)) hx
  have heq : (∑ p ∈ P, (z / (p : ℝ)) ^ 2) = z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow, mul_one_div]
  rw [heq] at h
  have hlin : (∑ p ∈ P, z / (p : ℝ)) = z * ∑ p ∈ P, 1 / (p : ℝ) := by
    simp only [mul_sum, mul_one_div]
  rw [hlin] at h
  calc
    _ ≤ 2 * (z ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := h
    _ ≤ 2 * (z ^ 2 * (1 / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _ := by ring
theorem inverse_product_le_exp {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    (∏ i ∈ P, (1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P, x i) := by
  have hpoint (i : ι) (hi : i ∈ P) : (1 - x i)⁻¹ ≤ Real.exp (2 * x i) := by
    have hpos : 0 < 1 - x i := by linarith [(hx i hi).2]
    have herr := log_one_sub_add_error (hx i hi).1 (hx i hi).2
    have hlog : Real.log ((1 - x i)⁻¹) ≤ 2 * x i := by
      rw [Real.log_inv]
      have hmul := mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2 * x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)) := (Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P, Real.exp (2 * x i) := prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P, 2 * x i) := (Real.exp_sum P (fun i => 2 * x i)).symm
    _ = _ := by rw [← mul_sum]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def squarefreeEulerFactor (z : ℝ) (p : ℕ) : ℝ :=
  (1 + z / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ z
noncomputable def primeEulerFactor (z : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then squarefreeEulerFactor z n else 1
theorem log_one_add_sub_error {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg, abs_of_nonneg hx]; linarith) 1
  have hbase : |Real.log (1 + x) - x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_neg, abs_of_nonneg hx, sub_neg_eq_add, sub_eq_add_neg, add_comm] using h
  apply hbase.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
theorem squarefreeEulerFactor_pos {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p.Prime) :
    0 < squarefreeEulerFactor z p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h := div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h := (div_lt_one hp0).mpr hp1
    linarith
theorem squarefreeEulerFactor_log_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {p : ℕ} (hp : p.Prime) :
    |Real.log (squarefreeEulerFactor z p)| ≤ 4 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : 0 < 1 - 1 / (p : ℝ) := by
    have h := (div_lt_one hp0).mpr hp1
    linarith
  have hadd : 0 < 1 + z / (p : ℝ) := by positivity
  have hfrac : z / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hrec : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have h₁ := log_one_add_sub_error (div_nonneg hz hp0.le) hfrac
  have h₂ := log_one_sub_add_error (by positivity : (0 : ℝ) ≤ 1 / p) hrec
  have heq : Real.log (squarefreeEulerFactor z p) =
      (Real.log (1 + z / (p : ℝ)) - z / p) + z *
        (Real.log (1 - 1 / (p : ℝ)) + 1 / p) := by
    rw [squarefreeEulerFactor, Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
      Real.log_rpow hsub]
    ring
  rw [heq]
  calc
    _ ≤ |Real.log (1 + z / (p : ℝ)) - z / p| +
        |z * (Real.log (1 - 1 / (p : ℝ)) + 1 / p)| := abs_add_le _ _
    _ ≤ 2 * (z / (p : ℝ)) ^ 2 + z * (2 * (1 / (p : ℝ)) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hz]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hz)
    _ ≤ 4 / (p : ℝ) ^ 2 := by
      have hzsq : z ^ 2 ≤ 1 := by nlinarith
      field_simp
      nlinarith
theorem primeEulerFactor_pos {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    0 < primeEulerFactor z n := by
  by_cases hn : n.Prime
  · simpa only [primeEulerFactor, if_pos hn] using squarefreeEulerFactor_pos hz hn
  · simp [primeEulerFactor, hn]
theorem primeEulerFactor_log_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun n => Real.log (primeEulerFactor z n)) := by
  have hsum := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn : n.Prime
  · simpa only [primeEulerFactor, if_pos hn, mul_one_div] using squarefreeEulerFactor_log_bound hz hz1 hn
  · simp [primeEulerFactor, hn]
theorem primeEulerFactor_multipliable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Multipliable (primeEulerFactor z) :=
  Real.multipliable_of_summable_log (primeEulerFactor_pos hz) (primeEulerFactor_log_summable hz hz1)
theorem squarefreeEulerProduct_pos {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < ∏' n : ℕ, primeEulerFactor z n := by
  rw [← Real.rexp_tsum_eq_tprod (primeEulerFactor_pos hz) (primeEulerFactor_log_summable hz hz1)]
  exact Real.exp_pos _
theorem squarefreeEulerProduct_eq (z : ℝ) :
    (∏' n : ℕ, primeEulerFactor z n) =
      ∏' p : {p : ℕ // p.Prime}, squarefreeEulerFactor z p := by
  calc
    _ = ∏' n : ℕ, ({p : ℕ | p.Prime}.mulIndicator (squarefreeEulerFactor z)) n := by
      apply tprod_congr
      intro n
      by_cases hn : n.Prime <;> simp [primeEulerFactor, Set.mulIndicator, hn]
    _ = _ := (tprod_subtype {p : ℕ | p.Prime} (squarefreeEulerFactor z)).symm
theorem squarefreeEulerProduct_partial (z : ℝ) (N : ℕ) :
    (∏ n ∈ range (N + 1), primeEulerFactor z n) =
      ∏ p ∈ Nat.primesLE N, squarefreeEulerFactor z p := by
  have hset : (range (N + 1)).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [mem_filter, mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpN, hp⟩
      exact ⟨by omega, hp⟩
  simp only [primeEulerFactor]
  rw [← prod_filter, hset]
theorem squarefreeEulerProduct_partial_tendsto {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N, squarefreeEulerFactor z p)
      atTop (𝓝 (∏' p : {p : ℕ // p.Prime}, squarefreeEulerFactor z p)) := by
  have h := (primeEulerFactor_multipliable hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, squarefreeEulerProduct_partial, squarefreeEulerProduct_eq] using h
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
 theorem squarefreeLeadingConstant_pos {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < squarefreeLeadingConstant z := by
  unfold squarefreeLeadingConstant
  apply div_pos _ (Real.Gamma_pos_of_pos hz)
  change 0 < ∏' p : {p : ℕ // p.Prime}, squarefreeEulerFactor z p
  rw [← squarefreeEulerProduct_eq]
  exact squarefreeEulerProduct_pos hz.le hz1
 theorem squarefreeWeight_abs_le_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    |squarefreeWeight z n| ≤ 1 := by
  simp only [squarefreeWeight,coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num
noncomputable def squarefreeDirichletSummand (z : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (squarefreeWeight z n : ℂ)*(n:ℂ)^(-s)
 theorem squarefreeDirichletSummand_term (z : ℝ) (s : ℂ) (n : ℕ) :
    squarefreeDirichletSummand z s n = LSeries.term (fun n => (squarefreeWeight z n : ℂ)) s n := by
  rw [LSeries.term_def₀ (by simp : (squarefreeWeight z 0 : ℂ) = 0)]
  rfl
 theorem squarefreeDirichletSummand_zero (z : ℝ) (s : ℂ) : squarefreeDirichletSummand z s 0 = 0 := by
  simp [squarefreeDirichletSummand]
 theorem squarefreeDirichletSummand_one (z : ℝ) (s : ℂ) : squarefreeDirichletSummand z s 1 = 1 := by
  simp [squarefreeDirichletSummand]
 theorem squarefreeDirichletSummand_mul (z : ℝ) (s : ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    squarefreeDirichletSummand z s (m*n) =
      squarefreeDirichletSummand z s m * squarefreeDirichletSummand z s n := by
  unfold squarefreeDirichletSummand
  rw [(squarefreeWeight_isMultiplicative z).2 hmn]
  push_cast
  rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
 theorem squarefreeDirichletSummand_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖squarefreeDirichletSummand z s n‖) := by
  have h : LSeriesSummable (fun n => (squarefreeWeight z n : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n) hs
  simpa only [squarefreeDirichletSummand_term] using h.norm
 theorem squarefreeDirichletSummand_prime_tsum (z : ℝ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, squarefreeDirichletSummand z s (p^e)) = 1+(z:ℂ)*(p:ℂ)^(-s) := by
  have hpw : squarefreeWeight z p = z := by
    simpa only [pow_one,ite_true] using squarefreeWeight_prime_pow z hp (by omega : (1:ℕ) ≠ 0)
  rw [tsum_eq_sum (s := {0,1})]
  · simp [squarefreeDirichletSummand,hpw]
  · intro e he
    have he0 : e ≠ 0 := by intro h; apply he; simp [h]
    have he1 : e ≠ 1 := by intro h; apply he; simp [h]
    simp [squarefreeDirichletSummand,squarefreeWeight_prime_pow z hp he0,he1]
 theorem squarefreeDirichletSeries_eulerProduct {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1+(z:ℂ)*(p:ℂ)^(-s))
      (LSeries (fun n => (squarefreeWeight z n : ℂ)) s) := by
  have h := EulerProduct.eulerProduct_hasProd (squarefreeDirichletSummand_one z s)
    (fun {m n} hmn => squarefreeDirichletSummand_mul z s hmn)
    (squarefreeDirichletSummand_summable hz hz1 hs) (squarefreeDirichletSummand_zero z s)
  have he (p : Nat.Primes) : (∑' e : ℕ, squarefreeDirichletSummand z s (p.val^e)) =
      1+(z:ℂ)*(p:ℂ)^(-s) := squarefreeDirichletSummand_prime_tsum z s p.property
  have heq : (fun p : Nat.Primes => ∑' e : ℕ, squarefreeDirichletSummand z s (p.val^e)) =
      (fun p : Nat.Primes => 1+(z:ℂ)*(p:ℂ)^(-s)) := funext he
  rw [heq] at h
  simpa only [squarefreeDirichletSummand_term,LSeries] using h
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open scoped Topology
noncomputable def squarefreePrimeLog (z : ℝ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  squarefreeEulerLog z ((p.val:ℂ)^(-s))
noncomputable def squarefreeLogFactor (z : ℝ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, squarefreePrimeLog z s p
noncomputable def squarefreeAnalyticFactor (z : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (squarefreeLogFactor z s)
 theorem prime_negative_cpow_norm_le {σ : ℝ} (hσ : 0 ≤ σ) {s : ℂ} (hs : σ ≤ s.re)
    (p : Nat.Primes) : ‖(p.val:ℂ)^(-s)‖ ≤ (2:ℝ)^(-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  calc
    _ ≤ (p.val:ℝ)^(-σ) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast p.property.one_le) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast p.property.two_le) (by linarith)
 theorem squarefreePrimeLog_uniform_bound {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) (p : Nat.Primes) :
    ‖squarefreePrimeLog z s p‖ ≤ (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ) := by
  have hr : (2:ℝ)^(-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : ‖(p.val:ℂ)^(-s)‖ ≤ (p.val:ℝ)^(-σ) := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)
  calc
    _ ≤ 2*‖(p.val:ℂ)^(-s)‖^2/(1-(2:ℝ)^(-σ)) :=
      squarefreeEulerLog_norm_bound hz hz1 hr (prime_negative_cpow_norm_le hσ.le hs p)
    _ ≤ 2*((p.val:ℝ)^(-σ))^2/(1-(2:ℝ)^(-σ)) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr hn) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg p.val)]
      norm_num only [Nat.cast_ofNat]
      rw [show -σ*(2:ℝ) = -2*σ by ring]
      ring
 theorem squarefreePrimeLog_bound_summable {σ : ℝ} (hσ : 1/2 < σ) :
    Summable (fun p : Nat.Primes => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)) := by
  have hsum : Summable (fun n : ℕ => (n:ℝ)^(-2*σ)) := Real.summable_nat_rpow.mpr (by linarith)
  exact (hsum.subtype Nat.Prime).mul_left _
 theorem squarefreePrimeLog_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1/2 < s.re) : Summable (fun p : Nat.Primes => squarefreePrimeLog z s p) := by
  apply Summable.of_norm
  exact (squarefreePrimeLog_bound_summable hs).of_nonneg_of_le (fun p => norm_nonneg _)
    (fun p => squarefreePrimeLog_uniform_bound hz hz1 (by linarith) le_rfl p)
 theorem squarefreePrimeLog_differentiableAt {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    DifferentiableAt ℂ (fun t => squarefreePrimeLog z t p) s := by
  have hw : ‖(p.val:ℂ)^(-s)‖ < 1 :=
    (prime_negative_cpow_norm_le hs.le le_rfl p).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hzw : ‖(z:ℂ)*(p.val:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt hw
  have hp0 : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hf : DifferentiableAt ℂ (fun t : ℂ => (p.val:ℂ)^(-t)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  have h₁ := ((differentiableAt_const (1:ℂ)).add ((differentiableAt_const (z:ℂ)).mul hf)).clog
    (Complex.mem_slitPlane_of_norm_lt_one hzw)
  have hslit : 1-(p.val:ℂ)^(-s) ∈ Complex.slitPlane := by
    have hh : ‖-((p.val:ℂ)^(-s))‖ < 1 := by simpa only [norm_neg] using hw
    simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hh
  have h₂ := ((differentiableAt_const (1:ℂ)).sub hf).clog hslit
  exact h₁.add ((differentiableAt_const (z:ℂ)).mul h₂)
 theorem squarefreeLogFactor_differentiableOn {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 1/2 < σ) : DifferentiableOn ℂ (squarefreeLogFactor z) {s : ℂ | σ < s.re} := by
  apply Complex.differentiableOn_tsum_of_summable_norm (squarefreePrimeLog_bound_summable hσ)
  · intro p s hs
    exact (squarefreePrimeLog_differentiableAt hz hz1 (by dsimp at hs; linarith) p).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact squarefreePrimeLog_uniform_bound hz hz1 (by linarith) hs.le p
 theorem squarefreeLogFactor_analyticOnNhd {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticOnNhd ℂ (squarefreeLogFactor z) {s : ℂ | 1/2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hσ : 1/2 < (s.re+1/2)/2 := by dsimp at hs; linarith
  have hmem : s ∈ {t : ℂ | (s.re+1/2)/2 < t.re} := by dsimp at hs ⊢; linarith
  have hopen : IsOpen {t : ℂ | (s.re+1/2)/2 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((squarefreeLogFactor_differentiableOn hz hz1 hσ).differentiableAt (hopen.mem_nhds hmem)).differentiableWithinAt
 theorem squarefreeAnalyticFactor_analyticOnNhd {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticOnNhd ℂ (squarefreeAnalyticFactor z) {s : ℂ | 1/2 < s.re} :=
  (squarefreeLogFactor_analyticOnNhd hz hz1).cexp
 theorem squarefreeAnalyticFactor_ne_zero (z : ℝ) (s : ℂ) : squarefreeAnalyticFactor z s ≠ 0 :=
  Complex.exp_ne_zero _
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
 theorem squarefreePrimeLog_one {z : ℝ} (hz : 0 ≤ z) (p : Nat.Primes) :
    squarefreePrimeLog z 1 p = (Real.log (squarefreeEulerFactor z p.val) : ℂ) := by
  have hp0 : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hp1 : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hsub : 0 < 1-1/(p.val:ℝ) := by
    have := (div_lt_one hp0).mpr hp1
    linarith
  have hadd : 0 < 1+z/(p.val:ℝ) := by positivity
  rw [squarefreeEulerFactor,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',Real.log_rpow hsub]
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_log hadd.le,Complex.ofReal_log hsub.le]
  simp only [squarefreePrimeLog,squarefreeEulerLog,Complex.cpow_neg_one]
  push_cast
  simp only [div_eq_mul_inv,one_mul]
 theorem squarefreeEuler_log_summable {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun p : Nat.Primes => Real.log (squarefreeEulerFactor z p.val)) := by
  convert! (primeEulerFactor_log_summable hz hz1).subtype Nat.Prime using 1
  ext p
  simp only [Function.comp_def,primeEulerFactor,p.property,ite_true]
 theorem squarefreeAnalyticFactor_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    squarefreeAnalyticFactor z 1 = (∏' p : Nat.Primes, squarefreeEulerFactor z p.val : ℝ) := by
  have heq : squarefreeLogFactor z 1 = (∑' p : Nat.Primes, Real.log (squarefreeEulerFactor z p.val) : ℝ) := by
    rw [squarefreeLogFactor,Complex.ofReal_tsum]
    exact tsum_congr (squarefreePrimeLog_one hz)
  rw [squarefreeAnalyticFactor,heq,← Complex.ofReal_exp,
    Real.rexp_tsum_eq_tprod (fun p : Nat.Primes => squarefreeEulerFactor_pos hz p.property)
      (squarefreeEuler_log_summable hz hz1)]
 theorem squarefreeAnalyticFactor_one_gamma {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    squarefreeAnalyticFactor z 1 = (squarefreeLeadingConstant z * Real.Gamma z : ℝ) := by
  rw [squarefreeAnalyticFactor_one hz.le hz1,squarefreeLeadingConstant,
    div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hz).ne']
  rfl
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
noncomputable def squarefreeSingularFactor (z : ℝ) (s : ℂ) : ℂ :=
  squarefreeAnalyticFactor z s * Complex.exp ((z:ℂ)*Complex.log (zetaPoleFactor s)) / s
 theorem squarefreeSingularFactor_analyticAt_one {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticAt ℂ (squarefreeSingularFactor z) 1 := by
  have hG := squarefreeAnalyticFactor_analyticOnNhd hz hz1 (1:ℂ) (by norm_num)
  have hH : AnalyticAt ℂ (fun s => Complex.log (zetaPoleFactor s)) 1 :=
    zetaPoleFactor_analyticAt_one.clog (by simp only [zetaPoleFactor_one]; exact Complex.one_mem_slitPlane)
  exact (hG.mul ((analyticAt_const.mul hH).cexp')).div analyticAt_id (by norm_num)
 theorem squarefreeSingularFactor_one {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    squarefreeSingularFactor z 1 = (squarefreeLeadingConstant z * Real.Gamma z : ℝ) := by
  simpa only [squarefreeSingularFactor,zetaPoleFactor_one,Complex.log_one,mul_zero,Complex.exp_zero,
    mul_one,div_one] using squarefreeAnalyticFactor_one_gamma hz hz1
 theorem squarefreeSingularFactor_hasPowerSeries {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (squarefreeSingularFactor z) p 1 :=
  squarefreeSingularFactor_analyticAt_one hz hz1
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Finset Asymptotics
open scoped Topology
noncomputable def squarefreeRieszSingularFactor (z : ℝ) (s : ℂ) : ℂ :=
  squarefreeSingularFactor z s / (s+1)
theorem squarefreeRieszSingularFactor_analyticAt_one {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    AnalyticAt ℂ (squarefreeRieszSingularFactor z) 1 := by
  exact (squarefreeSingularFactor_analyticAt_one hz hz1).div
    (analyticAt_id.add analyticAt_const) (by norm_num)
theorem squarefreeRieszSingularFactor_one {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    squarefreeRieszSingularFactor z 1 =
      (squarefreeLeadingConstant z * Real.Gamma z / 2 : ℝ) := by
  rw [squarefreeRieszSingularFactor,squarefreeSingularFactor_one hz hz1]
  push_cast
  norm_num
theorem squarefreeRieszSingularFactor_taylor {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z * Real.Gamma z / 2 : ℝ) ∧
      ∀ H : ℕ, (fun w : ℂ => squarefreeRieszSingularFactor z (1+w) -
        ∑ j ∈ range (H+1), a j*w^j) =O[𝓝 0] (fun w : ℂ => ‖w‖^(H+1)) := by
  obtain ⟨p,hp⟩ := squarefreeRieszSingularFactor_analyticAt_one hz.le hz1
  refine ⟨p.coeff,?_,?_⟩
  · exact (hp.coeff_zero (fun _ => 1)).trans (squarefreeRieszSingularFactor_one hz hz1)
  · intro H
    simpa only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul,mul_comm] using hp.isBigO_sub_partialSum_pow (H+1)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
theorem squarefreeAnalyticFactor_uniform_bound {z σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hσ : 1/2 < σ) : ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, σ ≤ s.re → ‖squarefreeAnalyticFactor z s‖ ≤ C := by
  let b : Nat.Primes → ℝ := fun p => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)
  have hb : Summable b := squarefreePrimeLog_bound_summable hσ
  refine ⟨Real.exp (∑' p, b p),Real.exp_pos _,fun s hs => ?_⟩
  have hf := squarefreePrimeLog_summable hz hz1 (hσ.trans_le hs)
  have hl : ‖squarefreeLogFactor z s‖ ≤ ∑' p, b p := by
    calc
      _ ≤ ∑' p, ‖squarefreePrimeLog z s p‖ := norm_tsum_le_tsum_norm hf.norm
      _ ≤ _ := hf.norm.tsum_le_tsum
        (fun p => squarefreePrimeLog_uniform_bound hz hz1 (by linarith) hs p) hb
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hl)
theorem squarefree_branch_norm_bound {z σ C : ℝ} {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, σ ≤ s.re → ‖squarefreeAnalyticFactor z s‖ ≤ C)
    {s : ℂ} (hs : σ ≤ s.re) (hbranch : Complex.exp (G s) = riemannZeta s) :
    ‖squarefreeAnalyticFactor z s*Complex.exp ((z:ℂ)*G s)‖ ≤ C*‖riemannZeta s‖^z := by
  rw [norm_mul,norm_exp_real_mul_of_exp_eq z hbranch]
  exact mul_le_mul_of_nonneg_right (hG s hs) (Real.rpow_nonneg (norm_nonneg _) _)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Filter
open scoped Topology
noncomputable def squarefreeContourSeries (z : ℝ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  squarefreeAnalyticFactor z s * Complex.exp ((z:ℂ)*(f s-Complex.log (s-1)))
theorem squarefreeContourSeries_analyticAt {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s) (hs : 1/2 < s.re)
    (hslit : s-1 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (squarefreeContourSeries z f) s := by
  have hl := (analyticAt_id.sub analyticAt_const).clog hslit
  exact (squarefreeAnalyticFactor_analyticOnNhd hz hz1 s hs).mul
    ((analyticAt_const.mul (hf.sub hl)).cexp')
theorem squarefreeContourSeries_norm {z : ℝ} {f : ℂ → ℂ} {s : ℂ}
    (hs : s ≠ 1) (hf : Complex.exp (f s) = zetaPoleFactor s) :
    ‖squarefreeContourSeries z f s‖ = ‖squarefreeAnalyticFactor z s‖*‖riemannZeta s‖^z := by
  have he : Complex.exp (f s-Complex.log (s-1)) = riemannZeta s := by
    rw [Complex.exp_sub,hf,Complex.exp_log (sub_ne_zero.mpr hs),zetaPoleFactor_eq hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)
  rw [squarefreeContourSeries,norm_mul,norm_exp_real_mul_of_exp_eq z he]
theorem squarefreeContourSeries_local {z : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f 1) (h0 : f 1 = 0)
    (he : (fun s => Complex.exp (f s)) =ᶠ[𝓝 1] zetaPoleFactor) :
    (fun s => squarefreeContourSeries z f s / s) =ᶠ[𝓝 1]
      (fun s => squarefreeSingularFactor z s * Complex.exp (-(z:ℂ)*Complex.log (s-1))) := by
  filter_upwards [normalized_log_eq_principal_near hf h0 he] with s hs
  simp only [squarefreeContourSeries,hs,squarefreeSingularFactor,mul_sub,Complex.exp_sub,
    Complex.exp_neg,neg_mul]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set
open scoped Topology
noncomputable def fractionalPowerKernel (z : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(z:ℂ)*Complex.log w)
theorem fractionalPower_boundary_value (z θ : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-(z:ℂ)*((Real.log t:ℂ)+(θ:ℂ)*Complex.I)) =
      (t^(-z):ℝ)*Complex.exp ((-(z*θ):ℝ)*Complex.I) := by
  rw [Real.rpow_def_of_pos ht,Complex.ofReal_exp]
  push_cast
  rw [show -(z:ℂ)*((Real.log t:ℂ)+(θ:ℂ)*Complex.I) =
    (Real.log t:ℂ)*(-z) + -(z*θ)*Complex.I by ring,Complex.exp_add]
theorem fractionalPower_upper_cut (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fractionalPowerKernel z)
      (𝓝[{w : ℂ | 0 ≤ w.im}] (-(t:ℂ)))
      (𝓝 ((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I))) := by
  change Tendsto (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _ _
  have hh := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := -(t:ℂ)) (by simpa using neg_neg_of_pos ht) (by simp)
  have h := (hh.const_mul (-(z:ℂ))).cexp
  have hn : ‖-(t:ℂ)‖ = t := by simp [abs_of_pos ht]
  simpa only [hn,fractionalPower_boundary_value z Real.pi ht] using h
theorem fractionalPower_lower_cut (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fractionalPowerKernel z)
      (𝓝[{w : ℂ | w.im < 0}] (-(t:ℂ)))
      (𝓝 ((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I))) := by
  change Tendsto (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _ _
  have hh := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := -(t:ℂ)) (by simpa using neg_neg_of_pos ht) (by simp)
  have h := (hh.const_mul (-(z:ℂ))).cexp
  have hn : ‖-(t:ℂ)‖ = t := by simp [abs_of_pos ht]
  rw [hn,show (Real.log t:ℂ)-(Real.pi:ℂ)*Complex.I =
    (Real.log t:ℂ)+(-Real.pi:ℝ)*Complex.I by push_cast; ring] at h
  simpa only [fractionalPower_boundary_value z (-Real.pi) ht,
    mul_neg,neg_neg] using h
theorem fractionalPower_jump (z t : ℝ) :
    (t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I) -
      (t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I) =
      (2:ℂ)*Complex.I*(Real.sin (Real.pi*z):ℂ)*(t^(-z):ℝ) := by
  rw [←mul_sub,Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  rw [←Complex.ofReal_sin]
  rw [mul_comm Real.pi z]
  ring
theorem fractionalPower_norm (z : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ‖fractionalPowerKernel z w‖ = ‖w‖^(-z) := by
  unfold fractionalPowerKernel
  rw [show -(z:ℂ) = ((-z:ℝ):ℂ) by simp]
  exact norm_exp_real_mul_of_exp_eq (-z) (Complex.exp_log hw)
theorem fractionalPower_horizontal_bound {z : ℝ} (hz : 0 ≤ z) {u v : ℝ} (hu : u ≠ 0) :
    ‖fractionalPowerKernel z ((u:ℂ)+(v:ℂ)*Complex.I)‖ ≤ |u|^(-z) := by
  have hn : |u| ≤ ‖(u:ℂ)+(v:ℂ)*Complex.I‖ := by
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using
      Complex.abs_re_le_norm ((u:ℂ)+(v:ℂ)*Complex.I)
  have hw : (u:ℂ)+(v:ℂ)*Complex.I ≠ 0 := by
    intro he
    rw [he,norm_zero] at hn
    exact hu (abs_eq_zero.mp (le_antisymm hn (abs_nonneg u)))
  rw [fractionalPower_norm z hw]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hu) hn (neg_nonpos.mpr hz)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory
open scoped Topology
theorem fractionalPower_upper_horizontal (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I)) (𝓝[>] 0)
      (𝓝 ((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I))) := by
  apply (fractionalPower_upper_cut z ht).comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using he.mul_const Complex.I |>.const_add (-(t:ℂ))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [Complex.add_im,Complex.neg_im,Complex.ofReal_im,neg_zero,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      add_zero,zero_add] using hε.le
theorem fractionalPower_lower_horizontal (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ => fractionalPowerKernel z (-(t:ℂ)-(ε:ℂ)*Complex.I)) (𝓝[>] 0)
      (𝓝 ((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I))) := by
  apply (fractionalPower_lower_cut z ht).comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,sub_zero] using tendsto_const_nhds.sub (he.mul_const Complex.I)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [Complex.sub_im,Complex.neg_im,Complex.ofReal_im,neg_zero,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      add_zero,zero_sub,neg_lt_zero] using (show 0 < ε from hε)
theorem fractionalPower_positive (z : ℝ) {t : ℝ} (ht : 0 < t) :
    fractionalPowerKernel z (t:ℂ) = (t^(-z):ℝ) := by
  rw [fractionalPowerKernel,←Complex.ofReal_log ht.le,Real.rpow_def_of_pos ht,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring
theorem fractionalPower_continuousAt_positive (z : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fractionalPowerKernel z) (t:ℂ) := by
  change ContinuousAt (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) (t:ℂ)
  have hl := continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr ht)
  exact (continuousAt_const.mul hl).cexp
theorem integrable_abs_rpow_on_bounded_interval {z a b : ℝ} (hz : z < 1) :
    IntegrableOn (fun u : ℝ => |u|^(-z)) (Icc a b) := by
  have hm : AEStronglyMeasurable (fun u : ℝ => |u|^(-z)) volume := by
    exact (continuous_abs.measurable.pow_const (-z)).aestronglyMeasurable
  have hb : IntegrableOn (fun u : ℝ => |u|^(-z)) (Metric.ball 0 (|a|+|b|+1)) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := z) (by simp : 1 ≤ Module.finrank ℝ ℝ)
      (by simpa using hz) _ hm
    filter_upwards with u
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),one_mul]
    exact le_rfl
  apply hb.mono_set
  intro u hu
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  have hua : -(|a|+|b|+1) < u := by linarith [neg_abs_le a,abs_nonneg b,hu.1]
  have hub : u < |a|+|b|+1 := by linarith [le_abs_self b,abs_nonneg a,hu.2]
  exact abs_lt.mpr ⟨hua,hub⟩
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory
open scoped Topology
theorem fractionalCut_upper_integral {z η R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hη : 0 < η) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ in Ioc 0 η,
      F (-(t:ℂ)+(ε:ℂ)*Complex.I)*fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioc 0 η,
        F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I)))) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hF
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hpath (ε : ℝ) : Continuous (fun t : ℝ => -(t:ℂ)+(ε:ℂ)*Complex.I) := by fun_prop
  have hmap (ε : ℝ) (hε : 0 < ε) (hεη : ε < η) (t : ℝ) (ht : t ∈ Ioc 0 η) :
      -(t:ℂ)+(ε:ℂ)*Complex.I ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖-(t:ℂ)‖+‖(ε:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = t+ε := by simp [abs_of_pos ht.1,abs_of_pos hε]
      _ ≤ R := by linarith [ht.2]
  have hpow : IntegrableOn (fun t : ℝ => t^(-z)) (Ioc 0 η) := by
    apply ((integrable_abs_rpow_on_bounded_interval (a := 0) (b := η) hz1).mono_set
      Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [abs_of_pos ht.1]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => B*t^(-z))
  · filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    have hFε : ContinuousOn (fun t : ℝ => F (-(t:ℂ)+(ε:ℂ)*Complex.I)) (Ioc 0 η) :=
      hF.comp' (hpath ε).continuousOn (hmap ε hε.1 hε.2)
    have hKε : ContinuousOn (fun t : ℝ => fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I))
        (Ioc 0 η) := by
      intro t _
      have hslit : -(t:ℂ)+(ε:ℂ)*Complex.I ∈ Complex.slitPlane := by
        right
        simpa using hε.1.ne'
      have hk : ContinuousAt (fractionalPowerKernel z) (-(t:ℂ)+(ε:ℂ)*Complex.I) := by
        change ContinuousAt (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _
        exact (continuousAt_const.mul (continuousAt_clog hslit)).cexp
      exact (ContinuousAt.comp (f := fun t : ℝ => -(t:ℂ)+(ε:ℂ)*Complex.I)
        hk (hpath ε).continuousAt).continuousWithinAt
    exact (hFε.mul hKε).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    apply mul_le_mul (le_trans (hC _ (hmap ε hε.1 hε.2 t ht)) (le_max_left _ _))
      _ (norm_nonneg _) hB
    simpa only [Complex.ofReal_neg,abs_neg,abs_of_pos ht.1] using
      (fractionalPower_horizontal_bound hz (u := -t) (v := ε) (neg_ne_zero.mpr ht.1.ne'))
  · exact hpow.const_mul B
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htR : -(t:ℂ) ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos ht.1]
      linarith [ht.2]
    have hc := hF.continuousAt (Metric.closedBall_mem_nhds_of_mem htR)
    have he : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun ε : ℝ => -(t:ℂ)+(ε:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 (-(t:ℂ))) := by
      simpa only [zero_mul,add_zero] using he.mul_const Complex.I |>.const_add (-(t:ℂ))
    exact (hc.tendsto.comp hp).mul (fractionalPower_upper_horizontal z ht.1)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory ComplexConjugate
open scoped Topology
theorem fractionalPower_conj (z : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    conj (fractionalPowerKernel z w) = fractionalPowerKernel z (conj w) := by
  have ha : w.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Or.inr hw)
  rw [fractionalPowerKernel,fractionalPowerKernel,Complex.log_conj w ha,←Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_ofReal]
theorem fractionalCut_lower_integral {z η R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hη : 0 < η) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ in Ioc 0 η,
      F (-(t:ℂ)-(ε:ℂ)*Complex.I)*fractionalPowerKernel z (-(t:ℂ)-(ε:ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (∫ t : ℝ in Ioc 0 η,
        F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I)))) := by
  let G : ℂ → ℂ := fun w => conj (F (conj w))
  have hG : ContinuousOn G (Metric.closedBall 0 R) := by
    apply Complex.continuous_conj.comp_continuousOn
    apply hF.comp Complex.continuous_conj.continuousOn
    intro w hw
    simpa only [Metric.mem_closedBall,dist_zero_right,Complex.norm_conj] using hw
  have h := (Complex.continuous_conj.tendsto _).comp (fractionalCut_upper_integral hz hz1 hη hR hG)
  have hvalue : conj (∫ t : ℝ in Ioc 0 η,
      G (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I))) =
      ∫ t : ℝ in Ioc 0 η,
        F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I)) := by
    rw [←integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    simp only [G,map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply,←Complex.exp_conj,
      Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg,neg_neg]
  rw [hvalue] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp only [Function.comp_apply]
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  have him : (-(t:ℂ)+(ε:ℂ)*Complex.I).im ≠ 0 := by
    simpa using (show 0 < ε from hε).ne'
  rw [map_mul,fractionalPower_conj z him]
  simp only [G,map_add,map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply,
    Complex.conj_I,sub_eq_add_neg,mul_neg]
theorem fractionalCut_boundary_integral_phase (z η θ : ℝ) (F : ℂ → ℂ) :
    (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((θ:ℂ)*Complex.I))) =
      (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ)))*Complex.exp ((θ:ℂ)*Complex.I) := by
  rw [←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.real_smul]
  ring
theorem fractionalCut_boundary_difference (z η : ℝ) (F : ℂ → ℂ) :
    (1/(2*(Real.pi:ℂ)*Complex.I)) *
      ((∫ t : ℝ in Ioc 0 η, F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp (((z*Real.pi):ℝ)*Complex.I))) -
       (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ))*((t^(-z):ℝ)*Complex.exp ((-(z*Real.pi):ℝ)*Complex.I)))) =
      (Real.sin (Real.pi*z)/Real.pi) • (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))) := by
  rw [fractionalCut_boundary_integral_phase,fractionalCut_boundary_integral_phase,←mul_sub]
  have hp : Complex.exp (((z*Real.pi):ℝ)*Complex.I) -
      Complex.exp ((-(z*Real.pi):ℝ)*Complex.I) = (2:ℂ)*Complex.I*(Real.sin (Real.pi*z):ℂ) := by
    simpa only [Real.one_rpow,Complex.ofReal_one,one_mul,mul_one] using fractionalPower_jump z 1
  rw [hp,Complex.real_smul,Complex.ofReal_div]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
theorem fractionalCut_jump_integral {z η R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hη : 0 < η) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*Complex.I)) *
      ((∫ t : ℝ in Ioc 0 η, F (-(t:ℂ)-(ε:ℂ)*Complex.I)*
        fractionalPowerKernel z (-(t:ℂ)-(ε:ℂ)*Complex.I)) -
       (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ)+(ε:ℂ)*Complex.I)*
        fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*Complex.I))))
      (𝓝[>] 0) (𝓝 ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))))) := by
  have h := ((fractionalCut_lower_integral hz hz1 hη hR hF).sub
    (fractionalCut_upper_integral hz hz1 hη hR hF)).const_mul (1/(2*(Real.pi:ℂ)*Complex.I))
  rwa [fractionalCut_boundary_difference] at h
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set
noncomputable def fractionalContourIntegrand (z : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  F w * fractionalPowerKernel z w
theorem fractionalPower_differentiableAt (z : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (fractionalPowerKernel z) w := by
  change DifferentiableAt ℂ (fun w : ℂ => exp (-(z:ℂ)*log w)) w
  exact ((differentiableAt_const _).mul (Complex.differentiableAt_log hw)).cexp
theorem fractionalContour_rectangles {z η c T ε : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hε : 0 < ε) (hεT : ε < T)
    {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I))) :
    (VIntegral (fractionalContourIntegrand z F) c ε T +
       VIntegral (fractionalContourIntegrand z F) c (-T) (-ε)) -
      (VIntegral (fractionalContourIntegrand z F) (-η) ε T +
       VIntegral (fractionalContourIntegrand z F) (-η) (-T) (-ε)) =
      HIntegral (fractionalContourIntegrand z F) (-η) c T -
      HIntegral (fractionalContourIntegrand z F) (-η) c (-T) +
      HIntegral (fractionalContourIntegrand z F) (-η) c (-ε) -
      HIntegral (fractionalContourIntegrand z F) (-η) c ε := by
  have hηc : -η ≤ c := by linarith
  have hT : 0 < T := lt_trans hε hεT
  have hupper : Rectangle (-(η:ℂ)+(ε:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) ⊆
      Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) := by
    simpa only [Complex.ofReal_neg,sub_eq_add_neg,neg_mul] using
      (RectSubRect (x₀ := -η) (x₁ := -η) (x₂ := c) (x₃ := c)
        (y₀ := -T) (y₁ := ε) (y₂ := T) (y₃ := T)
        le_rfl hηc le_rfl (by linarith) hεT.le le_rfl)
  have hlower : Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)-(ε:ℂ)*I) ⊆
      Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) := by
    simpa only [Complex.ofReal_neg,sub_eq_add_neg,neg_mul] using
      (RectSubRect (x₀ := -η) (x₁ := -η) (x₂ := c) (x₃ := c)
        (y₀ := -T) (y₁ := -T) (y₂ := -ε) (y₃ := T)
        le_rfl hηc le_rfl le_rfl (by linarith) (by linarith))
  have hu : RectangleIntegral (fractionalContourIntegrand z F)
      (-(η:ℂ)+(ε:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ subset_rfl
    apply (hF.mono hupper).mul
    intro w hw
    apply (fractionalPower_differentiableAt z (Or.inr ?_)).differentiableWithinAt
    have him := (mem_Rect (by simpa using hηc) (by simpa using hεT.le) w).mp hw
    have : ε ≤ w.im := by simpa using him.2.2.1
    linarith
  have hl : RectangleIntegral (fractionalContourIntegrand z F)
      (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)-(ε:ℂ)*I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ subset_rfl
    apply (hF.mono hlower).mul
    intro w hw
    apply (fractionalPower_differentiableAt z (Or.inr ?_)).differentiableWithinAt
    have him := (mem_Rect (by simpa using hηc) (by simpa using neg_le_neg hεT.le) w).mp hw
    have : w.im ≤ -ε := by simpa using him.2.2.2
    linarith
  simp only [RectangleIntegral,add_re,sub_re,neg_re,ofReal_re,ofReal_im,
    I_re,I_im,mul_re,mul_im,neg_zero,mul_zero,mul_one,zero_add,
    add_zero,sub_zero,zero_sub,add_im,sub_im,neg_im] at hu hl
  linear_combination hu + hl
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory
open scoped Topology
theorem fractionalPositive_integral {z c R : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hc : 0 < c) (hR : 2*c < R) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ in Ioc 0 c,
      F ((t:ℂ)+(ε:ℂ)*Complex.I)*fractionalPowerKernel z ((t:ℂ)+(ε:ℂ)*Complex.I))
      (𝓝 0) (𝓝 (∫ t : ℝ in Ioc 0 c, F (t:ℂ)*(t^(-z):ℝ))) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hF
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hpath (ε : ℝ) : Continuous (fun t : ℝ => (t:ℂ)+(ε:ℂ)*Complex.I) := by fun_prop
  have hmap (ε : ℝ) (hε : |ε| < c) (t : ℝ) (ht : t ∈ Ioc 0 c) :
      (t:ℂ)+(ε:ℂ)*Complex.I ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖(t:ℂ)‖+‖(ε:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = t+|ε| := by simp [abs_of_pos ht.1]
      _ ≤ R := by linarith [ht.2]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < c := by
    filter_upwards [Ioo_mem_nhds (by linarith : -c < 0) hc] with ε hε
    exact abs_lt.mpr hε
  have hpow : IntegrableOn (fun t : ℝ => t^(-z)) (Ioc 0 c) := by
    apply ((integrable_abs_rpow_on_bounded_interval (a := 0) (b := c) hz1).mono_set
      Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [abs_of_pos ht.1]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => B*t^(-z))
  · filter_upwards [hsmall] with ε hε
    have hFε : ContinuousOn (fun t : ℝ => F ((t:ℂ)+(ε:ℂ)*Complex.I)) (Ioc 0 c) :=
      hF.comp' (hpath ε).continuousOn (hmap ε hε)
    have hKε : ContinuousOn (fun t : ℝ => fractionalPowerKernel z ((t:ℂ)+(ε:ℂ)*Complex.I))
        (Ioc 0 c) := by
      intro t ht
      have hslit : (t:ℂ)+(ε:ℂ)*Complex.I ∈ Complex.slitPlane := by
        left
        simpa using ht.1
      have hk : ContinuousAt (fractionalPowerKernel z) ((t:ℂ)+(ε:ℂ)*Complex.I) := by
        change ContinuousAt (fun w : ℂ => Complex.exp (-(z:ℂ)*Complex.log w)) _
        exact (continuousAt_const.mul (continuousAt_clog hslit)).cexp
      exact (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ)+(ε:ℂ)*Complex.I)
        hk (hpath ε).continuousAt).continuousWithinAt
    exact (hFε.mul hKε).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hsmall] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    apply mul_le_mul (le_trans (hC _ (hmap ε hε t ht)) (le_max_left _ _))
      _ (norm_nonneg _) hB
    simpa only [abs_of_pos ht.1] using fractionalPower_horizontal_bound hz (v := ε) ht.1.ne'
  · exact hpow.const_mul B
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htR : (t:ℂ) ∈ Metric.ball 0 R := by
      simp only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      linarith [ht.2]
    have hp : Tendsto (fun ε : ℝ => (t:ℂ)+(ε:ℂ)*Complex.I) (𝓝 0) (𝓝 (t:ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        ((Complex.continuous_ofReal.tendsto 0).mul_const Complex.I).const_add (t:ℂ)
    have hlim := ((hF.continuousAt (Metric.closedBall_mem_nhds_of_mem htR)).tendsto.comp hp).mul
      ((fractionalPower_continuousAt_positive z ht.1).tendsto.comp hp)
    rwa [fractionalPower_positive z ht.1] at hlim
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory Complex
open scoped Topology
theorem fractionalContour_horizontal_split {z η c R ε : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hcη : c ≤ η) (hR : 2*η < R)
    (hε : ε ≠ 0) (hεη : |ε| < η) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    HIntegral (fractionalContourIntegrand z F) (-η) c ε =
      (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ)+(ε:ℂ)*I)*fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*I)) +
      (∫ t : ℝ in Ioc 0 c, F ((t:ℂ)+(ε:ℂ)*I)*fractionalPowerKernel z ((t:ℂ)+(ε:ℂ)*I)) := by
  have hηc : -η ≤ c := by linarith
  have hpath : Continuous (fun t : ℝ => (t:ℂ)+(ε:ℂ)*I) := by fun_prop
  have hmap (t : ℝ) (ht : t ∈ Icc (-η) c) :
      (t:ℂ)+(ε:ℂ)*I ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have htη : |t| ≤ η := abs_le.mpr ⟨ht.1,ht.2.trans hcη⟩
    calc
      _ ≤ ‖(t:ℂ)‖+‖(ε:ℂ)*I‖ := norm_add_le _ _
      _ = |t|+|ε| := by simp
      _ ≤ R := by linarith
  have hcon : ContinuousOn (fun t : ℝ => fractionalContourIntegrand z F ((t:ℂ)+(ε:ℂ)*I))
      (Icc (-η) c) := by
    apply (hF.comp' hpath.continuousOn hmap).mul
    intro t _
    apply (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ)+(ε:ℂ)*I)
      (fractionalPower_differentiableAt z (Or.inr (by simpa using hε))).continuousAt
      hpath.continuousAt).continuousWithinAt
  have hi := hcon.intervalIntegrable_of_Icc (μ := volume) hηc
  have h0 : (0:ℝ) ∈ uIcc (-η) c := by rw [uIcc_of_le hηc]; exact ⟨by linarith,hc.le⟩
  have his := (IntervalIntegrable.trans_iff h0).mp hi
  rw [HIntegral,←intervalIntegral.integral_add_adjacent_intervals his.1 his.2]
  congr 1
  · have hn := intervalIntegral.integral_comp_neg (fun t : ℝ =>
        fractionalContourIntegrand z F ((t:ℂ)+(ε:ℂ)*I)) (a := 0) (b := η)
    simp only [neg_zero] at hn
    rw [←hn]
    simp only [intervalIntegral.integral_of_le hη.le,Complex.ofReal_neg,
      fractionalContourIntegrand]
  · rw [intervalIntegral.integral_of_le hc.le]
    rfl
theorem fractionalContour_horizontal_jump {z η c R : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hη : 0 < η) (hc : 0 < c) (hcη : c ≤ η)
    (hR : 2*η < R) {F : ℂ → ℂ} (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*I)) *
      (HIntegral (fractionalContourIntegrand z F) (-η) c (-ε) -
       HIntegral (fractionalContourIntegrand z F) (-η) c ε))
      (𝓝[>] 0) (𝓝 ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))))) := by
  have hp := fractionalPositive_integral hz hz1 hc (lt_of_le_of_lt (by linarith) hR) hF
  have hpu := hp.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hpl := hp.comp hneg
  have hzero := ((hpl.sub hpu).const_mul (1/(2*(Real.pi:ℂ)*I)))
  simp only [sub_self,mul_zero] at hzero
  have hsum := (fractionalCut_jump_integral hz hz1 hη hR hF).add hzero
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
  rw [fractionalContour_horizontal_split hη hc hcη hR (neg_ne_zero.mpr hε.1.ne')
      (by simpa [abs_of_pos hε.1] using hε.2) hF,
    fractionalContour_horizontal_split hη hc hcη hR hε.1.ne'
      (by simpa [abs_of_pos hε.1] using hε.2) hF]
  simp only [Complex.ofReal_neg,Function.comp_apply]
  simp only [sub_eq_add_neg]
  ring_nf
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory Complex
open scoped Topology
theorem fractionalContour_vertical_integrable {z x a b : ℝ}
    (hz : 0 ≤ z) (hx : x ≠ 0) {F : ℂ → ℂ}
    (hF : ContinuousOn (fun t : ℝ => F ((x:ℂ)+(t:ℂ)*I)) (Icc a b)) :
    IntegrableOn (fun t : ℝ => fractionalContourIntegrand z F ((x:ℂ)+(t:ℂ)*I)) (Icc a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hK : Measurable (fun t : ℝ => fractionalPowerKernel z ((x:ℂ)+(t:ℂ)*I)) := by
    apply Complex.continuous_exp.measurable.comp
    apply measurable_const.mul
    apply Complex.measurable_log.comp
    fun_prop
  apply (integrableOn_const (C := max C 0 * |x|^(-z)) (s := Icc a b) (μ := volume) (by simp)).mono'
    ((hF.aestronglyMeasurable measurableSet_Icc).mul hK.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖F _ * fractionalPowerKernel z _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((hC t ht).trans (le_max_left _ _))
    (fractionalPower_horizontal_bound hz hx) (norm_nonneg _) (le_max_right _ _)
theorem VIntegral_remove_middle_gap {f : ℂ → ℂ} {x T : ℝ} (hT : 0 < T)
    (hf : IntervalIntegrable (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) volume (-T) T) :
    Tendsto (fun ε : ℝ => VIntegral f x ε T + VIntegral f x (-T) (-ε))
      (𝓝[>] 0) (𝓝 (VIntegral f x (-T) T)) := by
  have h0 : (0:ℝ) ∈ uIcc (-T) T := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith,hT.le⟩
  have hnhds : uIcc (-T) T ∈ 𝓝 (0:ℝ) := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) hT
  have hu : ContinuousAt (fun ε : ℝ => ∫ t in ε..T, f ((x:ℂ)+(t:ℂ)*I)) 0 :=
    (intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp hf)).continuousAt hnhds
  have hl : ContinuousAt (fun ε : ℝ => ∫ t in (-T)..ε, f ((x:ℂ)+(t:ℂ)*I)) 0 :=
    (intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff').mp hf)).continuousAt hnhds
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ)
  have h := (hu.tendsto.const_smul I).add ((hl.tendsto.comp hneg).const_smul I)
  have hs := (IntervalIntegrable.trans_iff h0).mp hf
  have heq : VIntegral f x 0 T + VIntegral f x (-T) 0 = VIntegral f x (-T) T := by
    simp only [VIntegral,←smul_add]
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals hs.1 hs.2]
  change Tendsto (fun ε : ℝ => VIntegral f x ε T + VIntegral f x (-T) (-ε))
    (𝓝 0) (𝓝 (VIntegral f x 0 T + VIntegral f x (-T) 0)) at h
  rw [heq] at h
  exact h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Set MeasureTheory Complex
open scoped Topology
theorem fractionalContourShift_of_integrable {z η c T R : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hη : 0 < η) (hc : 0 < c)
    (hcη : c ≤ η) (hT : 0 < T) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)))
    (hFlocal : ContinuousOn F (Metric.closedBall 0 R))
    (hleft : IntervalIntegrable (fun t : ℝ => fractionalContourIntegrand z F (-(η:ℂ)+(t:ℂ)*I)) volume (-T) T)
    (hright : IntervalIntegrable (fun t : ℝ => fractionalContourIntegrand z F ((c:ℂ)+(t:ℂ)*I)) volume (-T) T) :
    (1/(2*(Real.pi:ℂ)*I)) * VIntegral (fractionalContourIntegrand z F) c (-T) T =
      (1/(2*(Real.pi:ℂ)*I)) *
        (VIntegral (fractionalContourIntegrand z F) (-η) (-T) T +
         HIntegral (fractionalContourIntegrand z F) (-η) c T -
         HIntegral (fractionalContourIntegrand z F) (-η) c (-T)) +
      (Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))) := by
  have hvl := VIntegral_remove_middle_gap (x := -η) hT (by simpa only [ofReal_neg] using hleft)
  have hvr := VIntegral_remove_middle_gap hT hright
  have hlim := (((hvr.sub hvl).sub_const
    (HIntegral (fractionalContourIntegrand z F) (-η) c T -
      HIntegral (fractionalContourIntegrand z F) (-η) c (-T))).const_mul (1/(2*(Real.pi:ℂ)*I)))
  have hj := fractionalContour_horizontal_jump hz hz1 hη hc hcη hR hFlocal
  have he : (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*I)) *
      ((VIntegral (fractionalContourIntegrand z F) c ε T +
        VIntegral (fractionalContourIntegrand z F) c (-T) (-ε)) -
       (VIntegral (fractionalContourIntegrand z F) (-η) ε T +
        VIntegral (fractionalContourIntegrand z F) (-η) (-T) (-ε)) -
       (HIntegral (fractionalContourIntegrand z F) (-η) c T -
        HIntegral (fractionalContourIntegrand z F) (-η) c (-T)))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*I)) *
        (HIntegral (fractionalContourIntegrand z F) (-η) c (-ε) -
         HIntegral (fractionalContourIntegrand z F) (-η) c ε)) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
    have heq := fractionalContour_rectangles (z := z) hη hc hε.1 hε.2 hF
    rw [heq]
    ring
  have hv := tendsto_nhds_unique hlim (hj.congr' he.symm)
  calc
    _ = (1/(2*(Real.pi:ℂ)*I)) *
          (VIntegral (fractionalContourIntegrand z F) (-η) (-T) T +
           HIntegral (fractionalContourIntegrand z F) (-η) c T -
           HIntegral (fractionalContourIntegrand z F) (-η) c (-T)) +
        (1/(2*(Real.pi:ℂ)*I)) *
          (VIntegral (fractionalContourIntegrand z F) c (-T) T -
           VIntegral (fractionalContourIntegrand z F) (-η) (-T) T -
           (HIntegral (fractionalContourIntegrand z F) (-η) c T -
            HIntegral (fractionalContourIntegrand z F) (-η) c (-T))) := by ring
    _ = _ := by rw [hv]
theorem fractionalContourShift {z η c T R : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hη : 0 < η) (hc : 0 < c)
    (hcη : c ≤ η) (hT : 0 < T) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)))
    (hFlocal : ContinuousOn F (Metric.closedBall 0 R)) :
    (1/(2*(Real.pi:ℂ)*I)) * VIntegral (fractionalContourIntegrand z F) c (-T) T =
      (1/(2*(Real.pi:ℂ)*I)) *
        (VIntegral (fractionalContourIntegrand z F) (-η) (-T) T +
         HIntegral (fractionalContourIntegrand z F) (-η) c T -
         HIntegral (fractionalContourIntegrand z F) (-η) c (-T)) +
      (Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))) := by
  have hline (x : ℝ) (hx : -η ≤ x ∧ x ≤ c) :
      ContinuousOn (fun t : ℝ => F ((x:ℂ)+(t:ℂ)*I)) (Icc (-T) T) := by
    have hp : Continuous (fun t : ℝ => (x:ℂ)+(t:ℂ)*I) := by fun_prop
    apply hF.continuousOn.comp' hp.continuousOn
    intro t ht
    have hRe : (-(η:ℂ)-(T:ℂ)*I).re ≤ ((c:ℂ)+(T:ℂ)*I).re := by
      simp only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_re,add_zero]
      linarith
    have hIm : (-(η:ℂ)-(T:ℂ)*I).im ≤ ((c:ℂ)+(T:ℂ)*I).im := by
      simp only [sub_im,neg_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,
        zero_add,zero_sub,neg_zero,add_im]
      linarith
    apply (mem_Rect hRe hIm _).mpr
    simpa only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_re,add_zero,sub_im,neg_im,mul_im,mul_one,zero_add,zero_sub,neg_zero,add_im]
      using And.intro hx.1 (And.intro hx.2 (And.intro ht.1 ht.2))
  have hleft : IntervalIntegrable
      (fun t : ℝ => fractionalContourIntegrand z F ((-η:ℝ)+(t:ℂ)*I)) volume (-T) T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T ≤ T)).mpr
    exact fractionalContour_vertical_integrable hz (neg_ne_zero.mpr hη.ne')
      (hline (-η) ⟨le_rfl,by linarith⟩)
  have hright : IntervalIntegrable
      (fun t : ℝ => fractionalContourIntegrand z F ((c:ℂ)+(t:ℂ)*I)) volume (-T) T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T ≤ T)).mpr
    exact fractionalContour_vertical_integrable hz hc.ne' (hline c ⟨by linarith,le_rfl⟩)
  apply fractionalContourShift_of_integrable hz hz1 hη hc hcη hT hR hF hFlocal
  · simpa only [Complex.ofReal_neg] using hleft
  · exact hright
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
noncomputable def squarefreeRieszKernel (z L : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  squarefreeAnalyticFactor z (1+w) * exp ((z:ℂ)*f (1+w)) * exp ((L:ℂ)*w) /
    ((1+w)*(2+w))
theorem squarefreeRieszKernel_factorization (z L : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    fractionalContourIntegrand z (squarefreeRieszKernel z L f) w =
      squarefreeContourSeries z f (1+w) * exp ((L:ℂ)*w) / ((1+w)*(2+w)) := by
  simp only [fractionalContourIntegrand,squarefreeRieszKernel,fractionalPowerKernel,
    squarefreeContourSeries,add_sub_cancel_left,mul_sub,Complex.exp_sub,Complex.exp_neg,neg_mul]
  ring
theorem squarefreeRieszKernel_analyticAt {z L : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f (1+w)) (hw : 1/2 < (1+w).re) :
    AnalyticAt ℂ (squarefreeRieszKernel z L f) w := by
  have hw1 : (1+w) ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have hw2 : (2+w) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
    simp only [add_re,one_re] at hw
    linarith
  have ha : AnalyticAt ℂ (fun w : ℂ => 1+w) w := analyticAt_const.add analyticAt_id
  have hb : AnalyticAt ℂ (fun w : ℂ => 2+w) w := analyticAt_const.add analyticAt_id
  have hG := (squarefreeAnalyticFactor_analyticOnNhd hz hz1 (1+w) hw).comp ha
  have hlog := hf.comp ha
  exact (((hG.mul (analyticAt_const.mul hlog).cexp').mul
    (analyticAt_const.mul analyticAt_id).cexp').div (ha.mul hb) (mul_ne_zero hw1 hw2))
theorem squarefreeRieszKernel_norm {z L : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hw : w ≠ 0) (hf : exp (f (1+w)) = zetaPoleFactor (1+w)) :
    ‖fractionalContourIntegrand z (squarefreeRieszKernel z L f) w‖ =
      ‖squarefreeAnalyticFactor z (1+w)‖ * ‖riemannZeta (1+w)‖^z *
        Real.exp (L*w.re) / (‖1+w‖*‖2+w‖) := by
  have hw1 : (1+w) ≠ 1 := by intro h; apply hw; linear_combination h
  rw [squarefreeRieszKernel_factorization,norm_div,norm_mul,
    squarefreeContourSeries_norm hw1 hf,norm_mul,Complex.norm_exp]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
theorem squarefreeRieszKernel_local {z L : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f 1) (h0 : f 1 = 0)
    (he : (fun s => exp (f s)) =ᶠ[𝓝 1] zetaPoleFactor) :
    (fun w => squarefreeRieszKernel z L f w) =ᶠ[𝓝 0]
      (fun w => exp ((L:ℂ)*w) * (squarefreeSingularFactor z (1+w)/(2+w))) := by
  have hshift : Tendsto (fun w : ℂ => 1+w) (𝓝 0) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add tendsto_id : Tendsto (fun w : ℂ => 1+w) (𝓝 0) (𝓝 (1+(0:ℂ))))
  filter_upwards [(normalized_log_eq_principal_near hf h0 he).comp_tendsto hshift] with w hw
  change f (1+w) = log (zetaPoleFactor (1+w)) at hw
  simp only [squarefreeRieszKernel,squarefreeSingularFactor,hw,div_eq_mul_inv,mul_inv_rev]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set
theorem zeta_rectangle_principal_local : ∃ r : ℝ, 0 < r ∧
    ∀ {δ T : ℝ}, 0 < δ → 0 < T → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (zetaOpenRectangle δ T) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s) →
      ∀ s ∈ Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T,
        f s = log (zetaPoleFactor s) := by
  have hopen : IsOpen (zetaPoleFactor ⁻¹' slitPlane) :=
    isOpen_slitPlane.preimage zetaPoleFactor_differentiable.continuous
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds
    (show (1:ℂ) ∈ zetaPoleFactor ⁻¹' slitPlane by
      simpa only [mem_preimage,zetaPoleFactor_one] using one_mem_slitPlane))
  refine ⟨r,hr,?_⟩
  intro δ T hδ hT f hf hf1 he s hs
  let U := Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T
  have hU : IsOpen U := Metric.isOpen_ball.inter (zetaOpenRectangle_isOpen δ T)
  have hconv : Convex ℝ U := (convex_ball (1:ℂ) r).inter (zetaOpenRectangle_convex δ T)
  have h1 : (1:ℂ) ∈ U := ⟨Metric.mem_ball_self hr,zetaOpenRectangle_one hδ hT⟩
  have hg : AnalyticOnNhd ℂ (fun s => log (zetaPoleFactor s)) U := by
    intro s hs
    exact (zetaPoleFactor_differentiable.analyticAt s).clog (hsub hs.1)
  have hh := analytic_log_unique hU hconv.isPreconnected
    (hf.mono inter_subset_right) hg
    (fun s hs => (he s hs.2).trans (Complex.exp_log (slitPlane_ne_zero (hsub hs.1))).symm)
    h1 (by simp only [hf1,zetaPoleFactor_one,log_one])
  exact hh hs
theorem squarefreeRieszKernel_local_uniform : ∃ r : ℝ, 0 < r ∧
    ∀ {δ T : ℝ}, 0 < δ → 0 < T → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (zetaOpenRectangle δ T) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s) →
      ∀ (z L : ℝ) (w : ℂ), 1+w ∈ Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T →
        squarefreeRieszKernel z L f w =
          exp ((L:ℂ)*w)*squarefreeRieszSingularFactor z (1+w) := by
  obtain ⟨r,hr,hprincipal⟩ := zeta_rectangle_principal_local
  refine ⟨r,hr,?_⟩
  intro δ T hδ hT f hf hf1 he z L w hw
  have h := hprincipal hδ hT hf hf1 he (1+w) hw
  simp only [squarefreeRieszKernel,squarefreeRieszSingularFactor,squarefreeSingularFactor,h]
  have heq : (1:ℂ)+w+1 = 2+w := by ring
  rw [heq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Finset Asymptotics
open scoped Topology
 theorem squarefreeSingularFactor_taylor {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z * Real.Gamma z : ℝ) ∧
      ∀ H : ℕ, (fun w : ℂ => squarefreeSingularFactor z (1+w) -
        ∑ j ∈ range (H+1), a j*w^j) =O[𝓝 0] (fun w : ℂ => ‖w‖^(H+1)) := by
  obtain ⟨p,hp⟩ := squarefreeSingularFactor_hasPowerSeries hz.le hz1
  refine ⟨p.coeff,?_,?_⟩
  · exact (hp.coeff_zero (fun _ => 1)).trans (squarefreeSingularFactor_one hz hz1)
  · intro H
    simpa only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul,mul_comm] using hp.isBigO_sub_partialSum_pow (H+1)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set
 theorem gamma_sub_nat_ne_zero {z : ℝ} (hz : 0 < z) (hz1 : z < 1) (j : ℕ) :
    Real.Gamma (z-j) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m he
  rcases lt_or_ge m j with hmj | hjm
  · have hh : (m:ℝ)+1 ≤ j := by exact_mod_cast hmj
    linarith
  · have hh : (j:ℝ) ≤ m := by exact_mod_cast hjm
    linarith
 theorem gamma_reflection_coefficient {z : ℝ} (hz : 0 < z) (hz1 : z < 1) (j : ℕ) :
    Real.sin (Real.pi*(z-j))/Real.pi * Real.Gamma ((j:ℝ)+1-z) = 1/Real.Gamma (z-j) := by
  have ha := gamma_sub_nat_ne_zero hz hz1 j
  have hb : 0 < Real.Gamma ((j:ℝ)+1-z) := Real.Gamma_pos_of_pos (by have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  have hr := Real.Gamma_mul_Gamma_one_sub (z-j)
  rw [show 1-(z-j) = (j:ℝ)+1-z by ring] at hr
  have hs : Real.sin (Real.pi*(z-j)) ≠ 0 := by
    intro he
    rw [he,div_zero] at hr
    exact (mul_ne_zero ha hb.ne') hr
  apply (eq_div_iff ha).mpr
  calc
    _ = (Real.Gamma (z-j)*Real.Gamma ((j:ℝ)+1-z))*Real.sin (Real.pi*(z-j))/Real.pi := by ring
    _ = 1 := by rw [hr]; field_simp
 theorem fractional_laplace_integrable {z L : ℝ} (hz1 : z < 1) (hL : 0 < L) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t^((j:ℝ)-z)*Real.exp (-(L*t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j:ℝ)-z)
    (by have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith) (by norm_num) hL
  simpa only [Real.rpow_one,neg_mul] using h
 theorem fractional_laplace_gamma {z L : ℝ} (hz1 : z < 1) (hL : 0 < L) (j : ℕ) :
    (∫ t : ℝ in Ioi 0, t^((j:ℝ)-z)*Real.exp (-(L*t))) =
      L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j:ℝ)+1-z)
    (by have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith) hL
  have hp : (1/L)^((j:ℝ)+1-z) = L^(z-j-1) := by
    rw [one_div,Real.inv_rpow hL.le,← Real.rpow_neg hL.le]
    congr 1
    ring
  simpa only [show (j:ℝ)+1-z-1 = j-z by ring,hp] using h
 theorem hankel_gamma_coefficient {z L : ℝ} (hz : 0 < z) (hz1 : z < 1) (hL : 0 < L) (j : ℕ) :
    Real.sin (Real.pi*(z-j))/Real.pi *
      (∫ t : ℝ in Ioi 0, t^((j:ℝ)-z)*Real.exp (-(L*t))) =
      L^(z-j-1)/Real.Gamma (z-j) := by
  rw [fractional_laplace_gamma hz1 hL j]
  calc
    _ = L^(z-j-1)*(Real.sin (Real.pi*(z-j))/Real.pi*Real.Gamma ((j:ℝ)+1-z)) := by ring
    _ = _ := by rw [gamma_reflection_coefficient hz hz1 j]; ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set
 theorem laplace_monomial_eq {z L t : ℝ} (ht : 0 < t) (j : ℕ) (a : ℂ) :
    (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j) =
      (t^((j:ℝ)-z)*Real.exp (-(L*t))) • a := by
  have he : t^((j:ℝ)-z)*Real.exp (-(L*t)) = (t^(-z)*Real.exp (-(L*t)))*t^j := by
    rw [show (j:ℝ)-z = -z+j by ring,Real.rpow_add ht,Real.rpow_natCast]
    ring
  rw [he]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring
 theorem laplace_monomial_integrable {z L : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (j : ℕ) (a : ℂ) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ioi 0) :
    IntegrableOn (fun t : ℝ => (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j)) S := by
  have h := (fractional_laplace_integrable hz1 hL j).smul_const a
  apply (IntegrableOn.mono_set h hS).congr_fun _ hSm
  intro t ht
  exact (laplace_monomial_eq (hS ht) j a).symm
 theorem laplace_monomial_integral {z L : ℝ} (j : ℕ) (a : ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) :
    (∫ t : ℝ in S, (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j)) =
      (∫ t : ℝ in S, t^((j:ℝ)-z)*Real.exp (-(L*t))) • a := by
  calc
    _ = ∫ t : ℝ in S, (t^((j:ℝ)-z)*Real.exp (-(L*t))) • a := by
      apply setIntegral_congr_fun hS
      intro t ht
      exact laplace_monomial_eq (hS0 ht) j a
    _ = _ := integral_smul_const _ _
 theorem laplace_monomial_integral_Ioi {z L : ℝ} (hz1 : z < 1) (hL : 0 < L) (j : ℕ) (a : ℂ) :
    (∫ t : ℝ in Ioi 0, (t^(-z)*Real.exp (-(L*t))) • (a*(t:ℂ)^j)) =
      (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a := by
  rw [laplace_monomial_integral j a measurableSet_Ioi (fun _ h => h),fractional_laplace_gamma hz1 hL j]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter
 theorem laplace_remainder_bound {z L C η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (hC : 0 ≤ C) (k : ℕ) (f : ℝ → ℂ)
    (hf : ∀ t ∈ Ioc 0 η, ‖f t‖ ≤ C*t^k) :
    ‖∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • f t‖ ≤
      C*L^(z-k-1)*Real.Gamma ((k:ℝ)+1-z) := by
  have hg := (fractional_laplace_integrable hz1 hL k).const_mul C
  have hnorm (t : ℝ) (ht : t ∈ Ioc 0 η) :
      ‖(t^(-z)*Real.exp (-(L*t))) • f t‖ ≤ C*(t^((k:ℝ)-z)*Real.exp (-(L*t))) := by
    have ht0 : 0 < t := ht.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (t^(-z)*Real.exp (-(L*t)))*(C*t^k) :=
        mul_le_mul_of_nonneg_left (hf t ht) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast,show (k:ℝ)-z = -z+k by ring,Real.rpow_add ht0]
        ring
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 η, C*(t^((k:ℝ)-z)*Real.exp (-(L*t))) := by
      apply norm_integral_le_of_norm_le (IntegrableOn.mono_set hg Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hnorm t ht
    _ ≤ ∫ t : ℝ in Ioi 0, C*(t^((k:ℝ)-z)*Real.exp (-(L*t))) := by
      apply setIntegral_mono_set hg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      · exact Eventually.of_forall (fun _ ht => Ioc_subset_Ioi_self ht)
    _ = _ := by rw [integral_const_mul,fractional_laplace_gamma hz1 hL k]; ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set
 theorem laplace_weighted_integrable {z L C η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (k : ℕ) (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 η)))
    (hbound : ∀ t ∈ Ioc 0 η, ‖f t‖ ≤ C*t^k) :
    IntegrableOn (fun t => (t^(-z)*Real.exp (-(L*t))) • f t) (Ioc 0 η) := by
  have hg : IntegrableOn (fun t : ℝ => C*(t^((k:ℝ)-z)*Real.exp (-(L*t)))) (Ioc 0 η) :=
    IntegrableOn.mono_set ((fractional_laplace_integrable hz1 hL k).const_mul C) Ioc_subset_Ioi_self
  have hw : Measurable (fun t : ℝ => t^(-z)*Real.exp (-(L*t))) := by fun_prop
  apply hg.mono' (hw.aestronglyMeasurable.smul hf)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  change ‖(t^(-z)*Real.exp (-(L*t))) • f t‖ ≤ C*(t^((k:ℝ)-z)*Real.exp (-(L*t)))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (t^(-z)*Real.exp (-(L*t)))*(C*t^k) :=
      mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast,show (k:ℝ)-z = -z+k by ring,Real.rpow_add ht0]
      ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter
 theorem fractional_laplace_tail_bound {z L η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (hη : 0 ≤ η) (j : ℕ) :
    (∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t))) ≤
      Real.exp (-(L*η/2))*(L/2)^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) := by
  have hL2 : 0 < L/2 := by linarith
  have hg := fractional_laplace_integrable hz1 hL2 j
  have hdom : IntegrableOn
      (fun t : ℝ => Real.exp (-(L*η/2))*(t^((j:ℝ)-z)*Real.exp (-((L/2)*t)))) (Ioi 0) :=
    hg.const_mul _
  have hsub : Ioi η ⊆ Ioi (0:ℝ) := fun t ht => lt_of_le_of_lt hη ht
  calc
    _ ≤ ∫ t : ℝ in Ioi η,
        Real.exp (-(L*η/2))*(t^((j:ℝ)-z)*Real.exp (-((L/2)*t))) := by
      apply integral_mono_ae (IntegrableOn.mono_set (fractional_laplace_integrable hz1 hL j) hsub)
        (IntegrableOn.mono_set hdom hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htt : η < t := ht
      have ht0 : 0 < t := hη.trans_lt htt
      have he : Real.exp (-((L/2)*t)) ≤ Real.exp (-(L*η/2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hsplit : Real.exp (-(L*t)) = Real.exp (-((L/2)*t))*Real.exp (-((L/2)*t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsplit]
      calc
        _ = (t^((j:ℝ)-z)*Real.exp (-((L/2)*t)))*Real.exp (-((L/2)*t)) := by ring
        _ ≤ (t^((j:ℝ)-z)*Real.exp (-((L/2)*t)))*Real.exp (-(L*η/2)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
        _ = _ := by ring
    _ ≤ ∫ t : ℝ in Ioi 0,
        Real.exp (-(L*η/2))*(t^((j:ℝ)-z)*Real.exp (-((L/2)*t))) := by
      apply setIntegral_mono_set hdom
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        positivity
      · exact Eventually.of_forall (fun _ ht => hsub ht)
    _ = _ := by rw [integral_const_mul,fractional_laplace_gamma hz1 hL2 j]; ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology
 theorem fractional_laplace_tail_isBigO {z η : ℝ} (hz1 : z < 1) (hη : 0 ≤ η) (j : ℕ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =O[atTop] (fun L => Real.exp (-(η/2)*L)) := by
  refine isBigO_iff.mpr ⟨Real.Gamma ((j:ℝ)+1-z),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  have hn : 0 ≤ ∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (hη.trans ht.le) _) (Real.exp_pos _).le
  have hg : 0 ≤ Real.Gamma ((j:ℝ)+1-z) :=
    (Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) j; linarith)).le
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(L*η/2))*(L/2)^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) :=
      fractional_laplace_tail_bound hz1 hL0 hη j
    _ ≤ Real.exp (-(L*η/2))*1*Real.Gamma ((j:ℝ)+1-z) := by
      apply mul_le_mul_of_nonneg_right _ hg
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    _ = _ := by rw [show -(L*η/2) = -(η/2)*L by ring]; ring
 theorem fractional_laplace_tail_isLittleO {z η : ℝ} (hz1 : z < 1) (hη : 0 < η) (j : ℕ) (b : ℝ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi η, t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =o[atTop] (fun L => L^b) :=
  (fractional_laplace_tail_isBigO hz1 hη.le j).trans_isLittleO
    (isLittleO_exp_neg_mul_rpow_atTop (by linarith : 0 < η/2) b)
 theorem fractional_laplace_cutoff_error {z η : ℝ} (hz1 : z < 1) (hη : 0 < η) (j : ℕ) (b : ℝ) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, t^((j:ℝ)-z)*Real.exp (-(L*t))) -
      L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) =o[atTop] (fun L => L^b) := by
  apply ((fractional_laplace_tail_isLittleO hz1 hη j b).neg_left).congr' _ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have he := intervalIntegral.integral_Ioi_sub_Ioi (fractional_laplace_integrable hz1 hL j) hη.le
  rw [intervalIntegral.integral_of_le hη.le,fractional_laplace_gamma hz1 hL j] at he
  linarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
theorem laplace_polynomial_integrable {z L η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (a : ℕ → ℂ) (H : ℕ) :
    IntegrableOn (fun t : ℝ => (t^(-z)*Real.exp (-(L*t))) •
      (∑ j ∈ range (H+1), a j*(t:ℂ)^j)) (Ioc 0 η) := by
  have h := integrable_finsetSum (range (H+1)) (fun j _ =>
    laplace_monomial_integrable hz1 hL j (a j) (S := Ioc 0 η) measurableSet_Ioc Ioc_subset_Ioi_self)
  simpa only [IntegrableOn,smul_sum] using h
theorem laplace_polynomial_integral {z L η : ℝ} (hz1 : z < 1) (hL : 0 < L)
    (a : ℕ → ℂ) (H : ℕ) :
    (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      (∑ j ∈ range (H+1), a j*(t:ℂ)^j)) =
      ∑ j ∈ range (H+1), (∫ t : ℝ in Ioc 0 η,
        t^((j:ℝ)-z)*Real.exp (-(L*t))) • a j := by
  simp_rw [smul_sum]
  rw [integral_finsetSum (range (H+1)) (fun j _ =>
    laplace_monomial_integrable hz1 hL j (a j) measurableSet_Ioc Ioc_subset_Ioi_self)]
  exact sum_congr rfl (fun j _ => laplace_monomial_integral j (a j)
    measurableSet_Ioc Ioc_subset_Ioi_self)
theorem laplace_polynomial_cutoff_error {z η : ℝ} (hz1 : z < 1) (hη : 0 < η)
    (a : ℕ → ℂ) (H : ℕ) (b : ℝ) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      (∑ j ∈ range (H+1), a j*(t:ℂ)^j)) -
      ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a j)
      =o[atTop] (fun L => L^b) := by
  have h (j : ℕ) : (fun L : ℝ => ((∫ t : ℝ in Ioc 0 η,
      t^((j:ℝ)-z)*Real.exp (-(L*t))) -
        L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a j) =o[atTop] (fun L => L^b) := by
    have hc := (Complex.isLittleO_ofReal_left.mpr
      (fractional_laplace_cutoff_error hz1 hη j b)).const_mul_left (a j)
    simpa only [Complex.real_smul,mul_comm] using hc
  apply (IsLittleO.sum (s := range (H+1)) (fun j _ => h j)).congr' _
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [laplace_polynomial_integral hz1 hL a H]
  simp only [Finset.sum_apply,sub_smul,sum_sub_distrib]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
theorem laplace_taylor_isBigO {z η C : ℝ} (hz1 : z < 1) (hη : 0 < η) (hC : 0 ≤ C)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 η)))
    (a : ℕ → ℂ) (H : ℕ)
    (hb : ∀ t ∈ Ioc 0 η, ‖f t - ∑ j ∈ range (H+1), a j*(t:ℂ)^j‖ ≤ C*t^(H+1)) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • f t) -
      ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • a j)
      =O[atTop] (fun L => L^(z-H-2)) := by
  let p : ℝ → ℂ := fun t => ∑ j ∈ range (H+1), a j*(t:ℂ)^j
  have hpmeas : AEStronglyMeasurable p (volume.restrict (Ioc 0 η)) := by
    have hpcont : Continuous p := by unfold p; fun_prop
    exact hpcont.aestronglyMeasurable
  have hR : (fun L : ℝ => ∫ t : ℝ in Ioc 0 η,
      (t^(-z)*Real.exp (-(L*t))) • (f t-p t)) =O[atTop] (fun L => L^(z-H-2)) := by
    refine isBigO_iff.mpr ⟨C*Real.Gamma ((H:ℝ)+2-z),?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hh := laplace_remainder_bound hz1 hL hC (H+1) (fun t => f t-p t) hb
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL _)]
    convert hh using 1; push_cast; ring_nf
  have hP := (laplace_polynomial_cutoff_error hz1 hη a H (z-H-2)).isBigO
  apply (hR.add hP).congr' _ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hr := laplace_weighted_integrable hz1 hL (H+1) (fun t => f t-p t)
    (hf.sub hpmeas) hb
  have hp := laplace_polynomial_integrable (η := η) hz1 hL a H
  have he : (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • f t) =
      (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • (f t-p t)) +
      (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) • p t) := by
    rw [← integral_add hr hp]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by dsimp only; rw [smul_sub]; dsimp only [p]; abel)
  rw [he]
  dsimp only [p]
  abel
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
theorem squarefreeSingularFactor_laplace_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z*Real.Gamma z : ℝ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) •
            (a j*(-1:ℂ)^j)) =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,htaylor⟩ := squarefreeSingularFactor_taylor hz hz1.le
  refine ⟨a,ha,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩ := (htaylor H).exists_pos
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp
    (squarefreeSingularFactor_analyticAt_one hz.le hz1.le).eventually_continuousAt
  let η := min ε δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hdist (t : ℝ) (ht : t ∈ Ioc 0 η) : t < min ε δ := by
    have hm : 0 < min ε δ := lt_min hε hδ
    dsimp [η] at ht
    linarith [ht.2]
  have hf : ContinuousOn (fun t : ℝ => squarefreeSingularFactor z (1-(t:ℂ))) (Ioc 0 η) := by
    intro t ht
    have hd : dist (1-(t:ℂ)) 1 < δ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (hdist t ht).trans_le (min_le_right _ _)
    have hK : ContinuousAt (squarefreeSingularFactor z) (1-(t:ℂ)) := hδbound hd
    have hi : ContinuousAt (fun u : ℝ => (1:ℂ)-(u:ℂ)) t :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => (1:ℂ)-(u:ℂ)) hK hi).continuousWithinAt
  refine ⟨η,hη,laplace_taylor_isBigO hz1 hη hC.le _
    (hf.aestronglyMeasurable measurableSet_Ioc) (fun j => a j*(-1:ℂ)^j) H ?_⟩
  intro t ht
  have hd : dist (-(t:ℂ)) 0 < ε := by
    rw [dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (hdist t ht).trans_le (min_le_left _ _)
  have hh := hεbound hd
  have hp : (∑ j ∈ range (H+1), a j*(-(t:ℂ))^j) =
      ∑ j ∈ range (H+1), (a j*(-1:ℂ)^j)*(t:ℂ)^j := by
    apply sum_congr rfl
    intro j _
    rw [neg_eq_neg_one_mul,mul_pow,mul_assoc]
  simpa only [hp,sub_eq_add_neg,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,
    abs_of_nonneg (pow_nonneg ht.1.le _)] using hh
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
theorem hankel_monomial_coefficient {z L : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (j : ℕ) (a : ℂ) :
    (Real.sin (Real.pi*z)/Real.pi) •
      ((L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • (a*(-1:ℂ)^j)) =
        (L^(z-j-1)) • (a/(Real.Gamma (z-j):ℂ)) := by
  have hs := Real.sin_sub_nat_mul_pi (Real.pi*z) j
  rw [show Real.pi*z-(j:ℝ)*Real.pi = Real.pi*(z-j) by ring] at hs
  have hc : Real.sin (Real.pi*z)/Real.pi *
      (Real.Gamma ((j:ℝ)+1-z)*(-1:ℝ)^j) = 1/Real.Gamma (z-j) := by
    rw [← gamma_reflection_coefficient hz hz1 j,hs]
    ring
  have hc' := congrArg (fun x : ℝ => (x:ℂ)) hc
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one] at hc'
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div]
  calc
    _ = (L^(z-j-1):ℝ) * a * ((Real.sin (Real.pi*z):ℂ)/(Real.pi:ℂ) *
        ((Real.Gamma ((j:ℝ)+1-z):ℂ)*(-1:ℂ)^j)) := by ring
    _ = _ := by rw [hc']; ring
theorem squarefree_local_hankel_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℂ, c 0 = (squarefreeLeadingConstant z:ℂ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j)
          =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,h⟩ := squarefreeSingularFactor_laplace_expansion hz hz1
  refine ⟨fun j => a j/(Real.Gamma (z-j):ℂ),?_,fun H => ?_⟩
  · dsimp only
    rw [Nat.cast_zero,sub_zero,ha,Complex.ofReal_mul,mul_div_cancel_right₀]
    exact_mod_cast (Real.Gamma_pos_of_pos hz).ne'
  · obtain ⟨η,hη,he⟩ := h H
    refine ⟨η,hη,?_⟩
    have hh := he.const_smul_left (Real.sin (Real.pi*z)/Real.pi)
    apply hh.congr_left
    intro L
    change (Real.sin (Real.pi*z)/Real.pi) •
      ((∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
        squarefreeSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • (a j*(-1:ℂ)^j)) = _
    rw [smul_sub,smul_sum]
    congr 1
    exact sum_congr rfl (fun j _ => hankel_monomial_coefficient hz hz1 j (a j))
noncomputable def squarefreeLocalHankel (z η L : ℝ) : ℝ :=
  ((Real.sin (Real.pi*z)/Real.pi) •
    (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      squarefreeSingularFactor z (1-(t:ℂ)))).re
theorem squarefree_local_hankel_real_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => squarefreeLocalHankel z η L -
          ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨c,hc,h⟩ := squarefree_local_hankel_expansion hz hz1
  refine ⟨fun j => (c j).re,?_,?_,fun H => ?_⟩
  · dsimp only
    rw [hc,Complex.ofReal_re]
  · dsimp only
    rw [hc,Complex.ofReal_re]
    exact squarefreeLeadingConstant_pos hz hz1.le
  · obtain ⟨η,hη,he⟩ := h H
    refine ⟨η,hη,?_⟩
    have hr : (fun L : ℝ => ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), L^(z-j-1) • c j).re) =O[atTop]
          (fun L => L^(z-H-2)) := by
      apply IsBigO.trans _ he
      apply isBigO_of_le atTop
      intro L
      simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm
        ((Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j))
    have hsum (L : ℝ) : (∑ j ∈ range (H+1), L^(z-j-1) • c j).re =
        ∑ j ∈ range (H+1), L^(z-j-1)*(c j).re := by
      change Complex.reCLM (∑ j ∈ range (H+1), L^(z-j-1) • c j) = _
      rw [map_sum]
      simp only [Complex.reCLM_apply,Complex.smul_re,smul_eq_mul]
    have hr' : (fun L : ℝ => squarefreeLocalHankel z η L -
        ∑ j ∈ range (H+1), (c j).re*L^(z-1-j)) =O[atTop] (fun L => L^(z-H-2)) := by
      apply hr.congr_left
      intro L
      rw [Complex.sub_re,hsum]
      change squarefreeLocalHankel z η L - _ = squarefreeLocalHankel z η L - _
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show z-j-1 = z-1-j by ring,mul_comm]
    simpa only [show z-H-2 = z-2-H by ring] using hr'
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
theorem squarefreeRieszSingularFactor_laplace_expansion_below {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (r : ℝ) (hr : 0 < r) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z*Real.Gamma z / 2 : ℝ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
        (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) •
            (a j*(-1:ℂ)^j)) =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,htaylor⟩ := squarefreeRieszSingularFactor_taylor hz hz1.le
  refine ⟨a,ha,fun H => ?_⟩
  obtain ⟨C,hC,hbound⟩ := (htaylor H).exists_pos
  obtain ⟨ε,hε,hεbound⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp
    (squarefreeRieszSingularFactor_analyticAt_one hz.le hz1.le).eventually_continuousAt
  let η := min (min ε δ) r / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hdist (t : ℝ) (ht : t ∈ Ioc 0 η) : t < min ε δ := by
    have hm : 0 < min ε δ := lt_min hε hδ
    dsimp [η] at ht
    linarith [ht.2, min_le_left (min ε δ) r]
  have hηr : η ≤ r := by
    dsimp [η]
    linarith [min_le_right (min ε δ) r]
  have hf : ContinuousOn (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ))) (Ioc 0 η) := by
    intro t ht
    have hd : dist (1-(t:ℂ)) 1 < δ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (hdist t ht).trans_le (min_le_right _ _)
    have hK : ContinuousAt (squarefreeRieszSingularFactor z) (1-(t:ℂ)) := hδbound hd
    have hi : ContinuousAt (fun u : ℝ => (1:ℂ)-(u:ℂ)) t :=
      continuousAt_const.sub Complex.continuous_ofReal.continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => (1:ℂ)-(u:ℂ)) hK hi).continuousWithinAt
  refine ⟨η,hη,hηr,laplace_taylor_isBigO hz1 hη hC.le _
    (hf.aestronglyMeasurable measurableSet_Ioc) (fun j => a j*(-1:ℂ)^j) H ?_⟩
  intro t ht
  have hd : dist (-(t:ℂ)) 0 < ε := by
    rw [dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (hdist t ht).trans_le (min_le_left _ _)
  have hh := hεbound hd
  have hp : (∑ j ∈ range (H+1), a j*(-(t:ℂ))^j) =
      ∑ j ∈ range (H+1), (a j*(-1:ℂ)^j)*(t:ℂ)^j := by
    apply sum_congr rfl
    intro j _
    rw [neg_eq_neg_one_mul,mul_pow,mul_assoc]
  simpa only [hp,sub_eq_add_neg,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,
    abs_of_nonneg (pow_nonneg ht.1.le _)] using hh
theorem squarefreeRieszSingularFactor_laplace_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ a : ℕ → ℂ, a 0 = (squarefreeLeadingConstant z*Real.Gamma z / 2 : ℝ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) •
            (a j*(-1:ℂ)^j)) =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,h⟩ := squarefreeRieszSingularFactor_laplace_expansion_below hz hz1 1 zero_lt_one
  refine ⟨a,ha,fun H => ?_⟩
  obtain ⟨η,hη,_,he⟩ := h H
  exact ⟨η,hη,he⟩
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics Finset
open scoped Topology
theorem squarefreeRiesz_local_hankel_expansion_below {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℕ → ℂ, c 0 = ((squarefreeLeadingConstant z / 2:ℝ):ℂ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
        (fun L : ℝ => (Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j)
          =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨a,ha,h⟩ := squarefreeRieszSingularFactor_laplace_expansion_below hz hz1 r hr
  refine ⟨fun j => a j/(Real.Gamma (z-j):ℂ),?_,fun H => ?_⟩
  · dsimp only
    rw [Nat.cast_zero,sub_zero,ha]
    have hG : (Real.Gamma z:ℂ) ≠ 0 := by exact_mod_cast (Real.Gamma_pos_of_pos hz).ne'
    push_cast
    field_simp
  · obtain ⟨η,hη,hηr,he⟩ := h H
    refine ⟨η,hη,hηr,?_⟩
    have hh := he.const_smul_left (Real.sin (Real.pi*z)/Real.pi)
    apply hh.congr_left
    intro L
    change (Real.sin (Real.pi*z)/Real.pi) •
      ((∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
        squarefreeRieszSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), (L^(z-j-1)*Real.Gamma ((j:ℝ)+1-z)) • (a j*(-1:ℂ)^j)) = _
    rw [smul_sub,smul_sum]
    congr 1
    exact sum_congr rfl (fun j _ => hankel_monomial_coefficient hz hz1 j (a j))
theorem squarefreeRiesz_local_hankel_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℂ, c 0 = ((squarefreeLeadingConstant z / 2:ℝ):ℂ) ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => (Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j)
          =O[atTop] (fun L => L^(z-H-2)) := by
  obtain ⟨c,hc,h⟩ := squarefreeRiesz_local_hankel_expansion_below hz hz1 1 zero_lt_one
  refine ⟨c,hc,fun H => ?_⟩
  obtain ⟨η,hη,_,he⟩ := h H
  exact ⟨η,hη,he⟩
noncomputable def squarefreeRieszLocalHankel (z η L : ℝ) : ℝ :=
  ((Real.sin (Real.pi*z)/Real.pi) •
    (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
      squarefreeRieszSingularFactor z (1-(t:ℂ)))).re
theorem squarefreeRiesz_local_hankel_real_expansion_below {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (r : ℝ) (hr : 0 < r) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
        (fun L : ℝ => squarefreeRieszLocalHankel z η L -
          ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨c,hc,h⟩ := squarefreeRiesz_local_hankel_expansion_below hz hz1 r hr
  refine ⟨fun j => (c j).re,?_,?_,fun H => ?_⟩
  · dsimp only
    rw [hc,Complex.ofReal_re]
  · dsimp only
    rw [hc,Complex.ofReal_re]
    exact div_pos (squarefreeLeadingConstant_pos hz hz1.le) (by norm_num)
  · obtain ⟨η,hη,hηr,he⟩ := h H
    refine ⟨η,hη,hηr,?_⟩
    have hr : (fun L : ℝ => ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ))) -
        ∑ j ∈ range (H+1), L^(z-j-1) • c j).re) =O[atTop]
          (fun L => L^(z-H-2)) := by
      apply IsBigO.trans _ he
      apply isBigO_of_le atTop
      intro L
      simpa only [Real.norm_eq_abs] using (Complex.abs_re_le_norm
        ((Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 η, (t^(-z)*Real.exp (-(L*t))) •
            squarefreeRieszSingularFactor z (1-(t:ℂ))) -
          ∑ j ∈ range (H+1), L^(z-j-1) • c j))
    have hsum (L : ℝ) : (∑ j ∈ range (H+1), L^(z-j-1) • c j).re =
        ∑ j ∈ range (H+1), L^(z-j-1)*(c j).re := by
      change Complex.reCLM (∑ j ∈ range (H+1), L^(z-j-1) • c j) = _
      rw [map_sum]
      simp only [Complex.reCLM_apply,Complex.smul_re,smul_eq_mul]
    have hr' : (fun L : ℝ => squarefreeRieszLocalHankel z η L -
        ∑ j ∈ range (H+1), (c j).re*L^(z-1-j)) =O[atTop] (fun L => L^(z-H-2)) := by
      apply hr.congr_left
      intro L
      rw [Complex.sub_re,hsum]
      change squarefreeRieszLocalHankel z η L - _ = squarefreeRieszLocalHankel z η L - _
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show z-j-1 = z-1-j by ring,mul_comm]
    simpa only [show z-H-2 = z-2-H by ring] using hr'
theorem squarefreeRiesz_local_hankel_real_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ η : ℝ, 0 < η ∧
        (fun L : ℝ => squarefreeRieszLocalHankel z η L -
          ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨c,hc,hpos,h⟩ := squarefreeRiesz_local_hankel_real_expansion_below hz hz1 1 zero_lt_one
  refine ⟨c,hc,hpos,fun H => ?_⟩
  obtain ⟨η,hη,_,he⟩ := h H
  exact ⟨η,hη,he⟩
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem squarefreeRiesz_cut_identification : ∃ r : ℝ, 0 < r ∧
    ∀ {δ T : ℝ}, 0 < δ → 0 < T → δ/4 < r → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (zetaOpenRectangle δ T) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s) →
      ∀ z L : ℝ,
        ((Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 (δ/4), (t^(-z):ℝ) • squarefreeRieszKernel z L f (-(t:ℂ)))).re =
        squarefreeRieszLocalHankel z (δ/4) L := by
  obtain ⟨r,hr,hlocal⟩ := squarefreeRieszKernel_local_uniform
  refine ⟨r,hr,?_⟩
  intro δ T hδ hT hδr f hf hf1 he z L
  unfold squarefreeRieszLocalHankel
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have htδ : t < δ := by linarith [ht.2]
  have hs : 1+(-(t:ℂ)) ∈ Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T := by
    constructor
    · rw [Metric.mem_ball,dist_eq_norm]
      have heq : (1:ℂ)+(-(t:ℂ))-1 = -(t:ℂ) := by ring
      rw [heq,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
      exact ht.2.trans_lt hδr
    · simp only [zetaOpenRectangle,mem_inter_iff,mem_preimage,add_re,one_re,neg_re,
        ofReal_re,add_im,one_im,neg_im,ofReal_im,neg_zero,add_zero]
      constructor <;> constructor <;> linarith
  rw [hlocal hδ hT hf hf1 he z L (-(t:ℂ)) hs]
  have hexp : exp ((L:ℂ)*(-(t:ℂ))) = (Real.exp (-(L*t)):ℂ) := by
    rw [show (L:ℂ)*(-(t:ℂ)) = (-(L*t):ℝ) by push_cast; ring,Complex.ofReal_exp]
  rw [hexp]
  simp only [Complex.real_smul,Complex.ofReal_mul,sub_eq_add_neg]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set
theorem squarefreeRieszKernel_analytic_on_shifted_rectangle {z L δ T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : δ ≤ 1/4)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T)))
    {w : ℂ} (hw : 1+w ∈ zetaOpenRectangle δ (2*T)) :
    AnalyticAt ℂ (squarefreeRieszKernel z L f) w := by
  apply squarefreeRieszKernel_analyticAt hz hz1 (hf (1+w) hw)
  have hs : 1-δ < (1+w).re := hw.1.1
  linarith
theorem squarefreeRieszKernel_contour_regular {z L δ c T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (_hδ : 0 < δ) (hδ4 : δ ≤ 1/4)
    (hc : 0 < c) (hcδ : c ≤ δ/4) (hT : 1 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T))) :
    DifferentiableOn ℂ (squarefreeRieszKernel z L f)
      (Rectangle (-((δ/4:ℝ):ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)) ∧
    ContinuousOn (squarefreeRieszKernel z L f) (Metric.closedBall 0 (3*δ/4)) := by
  constructor
  · intro w hw
    apply (squarefreeRieszKernel_analytic_on_shifted_rectangle hz hz1 hδ4 hf ?_).differentiableAt.differentiableWithinAt
    have hre : (-((δ/4:ℝ):ℂ)-(T:ℂ)*I).re ≤ ((c:ℂ)+(T:ℂ)*I).re := by
      simp only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_re,add_zero]
      linarith
    have him : (-((δ/4:ℝ):ℂ)-(T:ℂ)*I).im ≤ ((c:ℂ)+(T:ℂ)*I).im := by
      simp only [sub_im,neg_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,
        zero_add,zero_sub,neg_zero,add_im]
      linarith
    have hmem := (mem_Rect hre him w).mp hw
    simp only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
      sub_zero,add_re,add_zero,sub_im,neg_im,mul_im,mul_one,zero_add,zero_sub,neg_zero,add_im] at hmem
    change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧ (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
    simp only [add_re,one_re,add_im,one_im,zero_add]
    constructor <;> constructor <;> linarith [hmem.1,hmem.2.1,hmem.2.2.1,hmem.2.2.2]
  · intro w hw
    apply (squarefreeRieszKernel_analytic_on_shifted_rectangle hz hz1 hδ4 hf ?_).continuousAt.continuousWithinAt
    have hn : ‖w‖ ≤ 3*δ/4 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have hre := Complex.abs_re_le_norm w
    have him := Complex.abs_im_le_norm w
    have hr := abs_le.mp (hre.trans hn)
    have hi := abs_le.mp (him.trans hn)
    change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧ (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
    simp only [add_re,one_re,add_im,one_im,zero_add]
    constructor <;> constructor <;> linarith [hr.1,hr.2,hi.1,hi.2]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory
noncomputable def squarefreeRieszSum (z x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ))
theorem squarefree_perron_term (z : ℝ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0)
    (s : ℂ) :
    LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s =
      (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s := by
  rw [←squarefreeDirichletSummand_term,squarefreeDirichletSummand]
  calc
    _ = (squarefreeWeight z n:ℂ)*(Perron.f x s*(n:ℂ)^(-s)) := by ring
    _ = _ := congrArg ((squarefreeWeight z n:ℂ) * ·) (by
      simpa only [Complex.ofReal_natCast] using
        (Perron.f_mul_eq_f hx (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn) s))
theorem squarefree_perron_term_integrable (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun n => (squarefreeWeight z n:ℂ))
      ((σ:ℂ)+(t:ℂ)*I) n * Perron.f x ((σ:ℂ)+(t:ℂ)*I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [squarefree_perron_term z hx hn]
    exact (Perron.isIntegrable (div_pos hx (by exact_mod_cast Nat.pos_of_ne_zero hn))
      (by linarith : σ ≠ 0) (by linarith : σ ≠ -1)).const_mul _
theorem squarefree_perron_interchange {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      ∑' n : ℕ, VerticalIntegral' (fun s =>
        LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ := by
  have hi := Perron.isIntegrable hx (by linarith : σ ≠ 0) (by linarith : σ ≠ -1)
  have ha : LSeriesSummable (fun n => (squarefreeWeight z n:ℂ)) (σ:ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n)
      (by simpa only [Complex.ofReal_re] using hσ)
  have hn : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I) n *
        Perron.f x ((σ:ℂ)+(t:ℂ)*I)‖) := by
    have heq (n : ℕ) (t : ℝ) :
        ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I) n *
          Perron.f x ((σ:ℂ)+(t:ℂ)*I)‖ =
        ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) (σ:ℂ) n‖ *
          ‖Perron.f x ((σ:ℂ)+(t:ℂ)*I)‖ := by
      rw [norm_mul]
      congr 1
      simp [LSeries.norm_term_eq]
    simp_rw [heq]
    simp_rw [integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm
    (squarefree_perron_term_integrable z hx hσ) hn
  simp only [VerticalIntegral',VerticalIntegral,smul_eq_mul]
  rw [tsum_mul_left,tsum_mul_left,he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => tsum_mul_right.symm)
theorem squarefree_perron_term_value (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) (hxn : x ≠ (n:ℝ)) :
    VerticalIntegral' (fun s =>
      LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ =
      if (n:ℝ) < x then (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [VerticalIntegral',VerticalIntegral]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : (fun s => LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) =
      (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) :=
    funext (squarefree_perron_term z hx hn)
  rw [he]
  have hc : VerticalIntegral' (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (squarefreeWeight z n:ℂ)*VerticalIntegral' (Perron.f (x/(n:ℝ))) σ := by
    simp only [VerticalIntegral',VerticalIntegral,integral_const_mul,smul_eq_mul]
    ring
  rw [hc]
  by_cases hnx : (n:ℝ) < x
  · rw [if_pos hnx,Perron.formulaGtOne ((one_lt_div hn0).mpr hnx) (by linarith : 0 < σ)]
    congr 1
    push_cast
    field_simp
  · rw [if_neg hnx]
    have hlt : x < (n:ℝ) := lt_of_le_of_ne (le_of_not_gt hnx) hxn
    have hv := Perron.formulaLtOne (div_pos hx hn0) ((div_lt_one hn0).mpr hlt)
      (by linarith : 0 < σ)
    simp only [VerticalIntegral',hv,smul_zero,mul_zero]
theorem squarefree_perron_riesz {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) (hxnat : ∀ n : ℕ, x ≠ (n:ℝ)) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      squarefreeRieszSum z x := by
  rw [squarefree_perron_interchange hz hz1 hx hσ]
  simp_rw [squarefree_perron_term_value z hx hσ _ (hxnat _)]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnle : n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnle
    rw [if_pos (lt_of_le_of_ne hnreal (hxnat n).symm)]
  · intro n hn
    have hnle : ¬ n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : ¬ (n:ℝ) ≤ x := by simpa only [Nat.le_floor_iff hx.le] using hnle
    exact if_neg (not_lt_of_ge (le_of_lt (lt_of_not_ge hnreal)))
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
noncomputable def primeZetaLog (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1-(p.val:ℂ)^(-s))
 theorem primeZetaLog_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1-(p.val:ℂ)^(-s))) := by
  convert! (summable_riemannZetaSummand hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1
 theorem primeZetaLog_exp {s : ℂ} (hs : 1 < s.re) : Complex.exp (primeZetaLog s) = riemannZeta s := by
  exact (EulerProduct.exp_tsum_primes_log_eq_tsum (summable_riemannZetaSummand hs)).trans
    (tsum_riemannZetaSummand hs)
 theorem squarefreeDirichletSeries_factorization {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (squarefreeWeight z n : ℂ)) s =
      squarefreeAnalyticFactor z s * Complex.exp ((z:ℂ)*primeZetaLog s) := by
  have hG := squarefreePrimeLog_summable hz hz1 (show 1/2 < s.re by linarith)
  have hZ := (primeZetaLog_summable hs).mul_left (z:ℂ)
  have hsum := (hG.add hZ).hasSum.cexp
  rw [Summable.tsum_add hG hZ,tsum_mul_left,Complex.exp_add] at hsum
  have heq (p : Nat.Primes) : Complex.exp (squarefreePrimeLog z s p+
      (z:ℂ)*(-Complex.log (1-(p.val:ℂ)^(-s)))) = 1+(z:ℂ)*(p.val:ℂ)^(-s) := by
    have hnorm : ‖(z:ℂ)*(p.val:ℂ)^(-s)‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt
        ((Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num))
    have hn : 1+(z:ℂ)*(p.val:ℂ)^(-s) ≠ 0 := by
      intro he
      have hh : (z:ℂ)*(p.val:ℂ)^(-s) = -1 := by linear_combination he
      rw [hh,norm_neg,norm_one] at hnorm
      exact (lt_irrefl _ hnorm)
    have hcancel : squarefreePrimeLog z s p+(z:ℂ)*(-Complex.log (1-(p.val:ℂ)^(-s))) =
        Complex.log (1+(z:ℂ)*(p.val:ℂ)^(-s)) := by
      unfold squarefreePrimeLog squarefreeEulerLog
      ring
    rw [hcancel,Complex.exp_log hn]
  have hp : HasProd (fun p : Nat.Primes => 1+(z:ℂ)*(p.val:ℂ)^(-s))
      (squarefreeAnalyticFactor z s*Complex.exp ((z:ℂ)*primeZetaLog s)) := by
    have hf : (Complex.exp ∘ (fun p : Nat.Primes => squarefreePrimeLog z s p+
        (z:ℂ)*(-Complex.log (1-(p.val:ℂ)^(-s))))) =
        (fun p : Nat.Primes => 1+(z:ℂ)*(p.val:ℂ)^(-s)) := funext heq
    rw [hf] at hsum
    simpa only [squarefreeAnalyticFactor,squarefreeLogFactor,primeZetaLog] using hsum
  exact (squarefreeDirichletSeries_eulerProduct hz hz1 hs).unique hp
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Complex
theorem zetaPole_compact_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, ‖s‖ ≤ 6 → s ≠ 1 → ‖riemannZeta s‖ ≤ C/‖s-1‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 6).exists_bound_of_continuousOn
    zetaPoleFactor_differentiable.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun s hs hs1 => ?_⟩
  have hbound := hC s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs)
  rw [zetaPoleFactor_eq hs1,norm_mul] at hbound
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr
  calc
    _ = ‖s-1‖*‖riemannZeta s‖ := mul_comm _ _
    _ ≤ C := hbound
    _ ≤ max C 1 := le_max_left _ _
theorem zeta_fractional_power_high_bound : ∃ A C : ℝ,
    A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
    ∀ (z σ t : ℝ), 0 ≤ z → z ≤ 1 → 3 < |t| → σ ∈ Icc (1-A/Real.log |t|) 2 →
      ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖^z ≤ C*|t|^(1/2:ℝ) := by
  obtain ⟨A,hA,C,hC,hb⟩ := ZetaUpperBnd
  refine ⟨A,max 1 (2*C),hA,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z σ t hz hz1 ht hσ
  have ht1 : 1 ≤ |t| := by linarith
  have hp : 1 ≤ |t|^(1/2:ℝ) := Real.one_le_rpow ht1 (by norm_num)
  by_cases hn : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hn hz
      _ ≤ |t|^(1/2:ℝ) := hp
      _ ≤ max 1 (2*C)*|t|^(1/2:ℝ) := by
        exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _)
  · calc
      _ ≤ ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ := Real.rpow_le_self_of_one_le (le_of_not_ge hn) hz1
      _ ≤ C*Real.log |t| := hb σ t ht hσ
      _ ≤ C*(|t|^(1/2:ℝ)/(1/2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (abs_nonneg _) (by norm_num)) hC.le
      _ = (2*C)*|t|^(1/2:ℝ) := by ring
      _ ≤ max 1 (2*C)*|t|^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
theorem zeta_left_contour_bound : ∃ A C : ℝ,
    A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
    ∀ (δ T : ℝ), 0 < δ → δ ≤ 1/4 → 4 ≤ T → δ ≤ A/Real.log T →
      ∀ t : ℝ, |t| ≤ T → ‖riemannZeta (((1-δ:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ C/δ := by
  obtain ⟨A,hA,C₁,hC₁,hb⟩ := ZetaUpperBnd
  obtain ⟨C₀,hC₀,hcompact⟩ := zetaPole_compact_bound
  refine ⟨A,C₀+C₁,hA,add_pos hC₀ hC₁,?_⟩
  intro δ T hδ hδ4 hT hδA t htT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hδlog : δ*Real.log T ≤ 1 := by
    have h := (le_div_iff₀ hlogT).mp hδA
    linarith [hA.2]
  by_cases ht : |t| ≤ 3
  · have hn : ‖(((1-δ:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ 6 := by
      have h := Complex.norm_le_abs_re_add_abs_im (((1-δ:ℝ):ℂ)+(t:ℂ)*I)
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
        sub_zero,add_zero,add_im,mul_im,mul_one,zero_add] at h
      rw [abs_of_nonneg (by linarith : 0 ≤ 1-δ)] at h
      linarith
    have hs : (((1-δ:ℝ):ℂ)+(t:ℂ)*I) ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero,one_re] at hr
      linarith
    have hd : δ ≤ ‖(((1-δ:ℝ):ℂ)+(t:ℂ)*I)-1‖ := by
      have h := Complex.abs_re_le_norm ((((1-δ:ℝ):ℂ)+(t:ℂ)*I)-1)
      simp only [sub_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero,one_re,sub_sub_cancel_left,abs_neg,abs_of_pos hδ] at h
      exact h
    calc
      _ ≤ C₀/‖(((1-δ:ℝ):ℂ)+(t:ℂ)*I)-1‖ := hcompact _ hn hs
      _ ≤ C₀/δ := div_le_div_of_nonneg_left hC₀.le hδ hd
      _ ≤ (C₀+C₁)/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  · have ht3 : 3 < |t| := lt_of_not_ge ht
    have hlogt : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hlogs : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith) htT
    have hd : δ ≤ A/Real.log |t| := hδA.trans
      (div_le_div_of_nonneg_left hA.1.le hlogt hlogs)
    calc
      _ ≤ C₁*Real.log |t| := hb (1-δ) t ht3 ⟨by linarith,by linarith⟩
      _ ≤ C₁*Real.log T := mul_le_mul_of_nonneg_left hlogs hC₁.le
      _ ≤ C₁/δ := by
        apply (le_div_iff₀ hδ).mpr
        nlinarith
      _ ≤ (C₀+C₁)/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set
theorem squarefreeLSeries_norm {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) s‖ =
      ‖squarefreeAnalyticFactor z s‖*‖riemannZeta s‖^z := by
  rw [squarefreeDirichletSeries_factorization hz hz1 hs,norm_mul,
    norm_exp_real_mul_of_exp_eq z (primeZetaLog_exp hs)]
theorem squarefreeLSeries_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 3 < |s.im| →
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) s‖ ≤ C*|s.im|^(1/2:ℝ) := by
  obtain ⟨G,hG,hGb⟩ := squarefreeAnalyticFactor_uniform_bound hz hz1 (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨A,C,hA,hC,hCb⟩ := zeta_fractional_power_high_bound
  refine ⟨G*C,mul_pos hG hC,?_⟩
  intro s hs hs2 ht
  have hlog : 0 < Real.log |s.im| := Real.log_pos (by linarith)
  have hlow : 1-A/Real.log |s.im| ≤ s.re := by
    have hp := div_pos hA.1 hlog
    linarith
  have hζ := hCb z s.re s.im hz hz1 ht ⟨hlow,hs2⟩
  rw [Complex.re_add_im] at hζ
  rw [squarefreeLSeries_norm hz hz1 hs]
  calc
    _ ≤ G*(C*|s.im|^(1/2:ℝ)) := mul_le_mul (hGb s hs.le) hζ
      (Real.rpow_nonneg (norm_nonneg _) _) hG.le
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
theorem rieszDenominator_im_lower_bound (s : ℂ) :
    s.im^2 ≤ ‖s‖*‖s+1‖ := by
  have h1 := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have h := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs s.im]
theorem rieszDenominator_lower_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    (1+s.im^2)/5 ≤ ‖s‖*‖s+1‖ := by
  have h1 : (1/2:ℝ) ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have h2 : (1/2:ℝ) ≤ ‖s+1‖ := by
    have h := Complex.abs_re_le_norm (s+1)
    have hle := le_abs_self (s+1).re
    simp only [Complex.add_re,Complex.one_re] at h hle
    linarith
  have hprod : (1/2:ℝ)*(1/2) ≤ ‖s‖*‖s+1‖ :=
    mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
  nlinarith [rieszDenominator_im_lower_bound s]
theorem rieszDenominator_inv_bound {s : ℂ} (hs : 1/2 ≤ s.re) :
    1/(‖s‖*‖s+1‖) ≤ 5/(1+s.im^2) := by
  have hp : 0 < (1+s.im^2)/5 := by positivity
  have h := one_div_le_one_div_of_le hp (rieszDenominator_lower_bound hs)
  simpa [one_div_div] using h
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex
noncomputable def squarefreeNormalizedPerron (z L : ℝ) (w : ℂ) : ℂ :=
  LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+w) * exp ((L:ℂ)*w) / ((1+w)*(2+w))
theorem squarefreeNormalizedPerron_norm (z L : ℝ) (w : ℂ) :
    ‖squarefreeNormalizedPerron z L w‖ =
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+w)‖ * Real.exp (L*w.re) /
        (‖1+w‖*‖2+w‖) := by
  simp only [squarefreeNormalizedPerron,norm_div,norm_mul,Complex.norm_exp,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
theorem squarefreeNormalizedPerron_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (w : ℂ), 0 < w.re → w.re ≤ 1 → 3 < |w.im| →
      ‖squarefreeNormalizedPerron z L w‖ ≤
        C*Real.exp (L*w.re)*|w.im|^(-3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := squarefreeLSeries_high_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro L w hw hw1 ht
  have ht0 : 0 < |w.im| := by linarith
  have hs := hb (1+w) (by simpa using hw) (by simp only [add_re,one_re]; linarith) (by simpa using ht)
  simp only [add_im,one_im,zero_add] at hs
  have hd : |w.im|^2 ≤ ‖1+w‖*‖2+w‖ := by
    simpa only [add_im,one_im,zero_add,sq_abs,
      show (1:ℂ)+w+1 = 2+w by ring] using rieszDenominator_im_lower_bound (1+w)
  have hp : |w.im|^(1/2:ℝ)/|w.im|^2 = |w.im|^(-3/2:ℝ) := by
    rw [←Real.rpow_ofNat,←Real.rpow_sub ht0]
    norm_num
  rw [squarefreeNormalizedPerron_norm]
  calc
    _ ≤ (C*|w.im|^(1/2:ℝ)*Real.exp (L*w.re))/|w.im|^2 := by
      apply div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le) (pow_pos ht0 2) hd
    _ = C*Real.exp (L*w.re)*(|w.im|^(1/2:ℝ)/|w.im|^2) := by ring
    _ = _ := by rw [hp]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
theorem primeZetaLog_summand_bound {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re)
    (p : Nat.Primes) : ‖-Complex.log (1-(p.val:ℂ)^(-s))‖ ≤
      (3/2:ℝ)*(p.val:ℝ)^(-σ) := by
  have hhalf : ‖(p.val:ℂ)^(-s)‖ ≤ 1/2 := Complex.norm_prime_cpow_le_one_half p (hσ.trans_le hs)
  have hh := Complex.norm_log_one_add_half_le_self (z := -((p.val:ℂ)^(-s)))
    (by simpa only [norm_neg] using hhalf)
  rw [norm_neg]
  calc
    _ ≤ (3/2:ℝ)*‖(p.val:ℂ)^(-s)‖ := by simpa only [sub_eq_add_neg,norm_neg] using hh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)
theorem primeZetaLog_differentiableOn {σ : ℝ} (hσ : 1 < σ) :
    DifferentiableOn ℂ primeZetaLog {s : ℂ | σ < s.re} := by
  have hsum : Summable (fun p : Nat.Primes => (3/2:ℝ)*(p.val:ℝ)^(-σ)) := by
    exact ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime).mul_left _
  apply Complex.differentiableOn_tsum_of_summable_norm hsum
  · intro p s hs
    have hw : ‖-((p.val:ℂ)^(-s))‖ < 1 := by
      rw [norm_neg]
      exact (Complex.norm_prime_cpow_le_one_half p (by dsimp at hs; linarith)).trans_lt (by norm_num)
    have hc : DifferentiableAt ℂ (fun t : ℂ => (p.val:ℂ)^(-t)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast p.property.ne_zero))
    exact (((differentiableAt_const (1:ℂ)).sub hc).clog
      (by simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one hw)).neg.differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact primeZetaLog_summand_bound hσ hs.le p
theorem primeZetaLog_analyticOnNhd : AnalyticOnNhd ℂ primeZetaLog {s : ℂ | 1 < s.re} := by
  intro s hs
  have hσ : 1 < (1+s.re)/2 := by dsimp at hs; linarith
  have hm : s ∈ {t : ℂ | (1+s.re)/2 < t.re} := by dsimp at hs ⊢; linarith
  exact (primeZetaLog_differentiableOn hσ).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re) s hm
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
 theorem negative_real_log_im_zero {r : ℝ} (hr : r ≤ 1) :
    (-Complex.log (1-(r:ℂ))).im = 0 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_log (sub_nonneg.mpr hr)]
  simp
 theorem primeZetaLog_im_eq_zero {σ : ℝ} (hσ : 1 < σ) : (primeZetaLog (σ:ℂ)).im = 0 := by
  rw [primeZetaLog,Complex.im_tsum (primeZetaLog_summable (by simpa using hσ))]
  calc
    _ = ∑' _p : Nat.Primes, (0:ℝ) := by
      apply tsum_congr
      intro p
      have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
      have hpow : (p.val:ℝ)^(-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
      have heq : (p.val:ℂ)^(-(σ:ℂ)) = ((p.val:ℝ)^(-σ) : ℝ) := by
        simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using (Complex.ofReal_cpow hp0.le (-σ)).symm
      rw [heq]
      exact negative_real_log_im_zero hpow.le
    _ = 0 := by simp
 theorem primeZetaLog_eq_log {σ : ℝ} (hσ : 1 < σ) :
    primeZetaLog (σ:ℂ) = Complex.log (riemannZeta (σ:ℂ)) := by
  rw [← primeZetaLog_exp (by simpa using hσ)]
  symm
  apply Complex.log_exp
  · rw [primeZetaLog_im_eq_zero hσ]
    linarith [Real.pi_pos]
  · rw [primeZetaLog_im_eq_zero hσ]
    exact Real.pi_pos.le
 theorem squarefreeDirichletSeries_real_factorization {z σ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 1 < σ) :
    LSeries (fun n => (squarefreeWeight z n : ℂ)) (σ:ℂ) =
      squarefreeAnalyticFactor z (σ:ℂ) * Complex.exp ((z:ℂ)*Complex.log (riemannZeta (σ:ℂ))) := by
  rw [squarefreeDirichletSeries_factorization hz hz1 (by simpa using hσ),primeZetaLog_eq_log hσ]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
noncomputable def primeZetaPoleLog (s : ℂ) : ℂ := primeZetaLog s+Complex.log (s-1)
theorem primeZetaPoleLog_exp {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (primeZetaPoleLog s) = zetaPoleFactor s := by
  have hs1 : s ≠ 1 := by intro h; subst s; norm_num at hs
  rw [primeZetaPoleLog,Complex.exp_add,primeZetaLog_exp hs,
    Complex.exp_log (sub_ne_zero.mpr hs1),zetaPoleFactor_eq hs1,mul_comm]
theorem primeZetaPoleLog_analyticAt {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ primeZetaPoleLog s := by
  have hl : s-1 ∈ Complex.slitPlane := by
    left
    simpa only [Complex.sub_re,Complex.one_re,sub_pos] using hs
  exact (primeZetaLog_analyticOnNhd s hs).add ((analyticAt_id.sub analyticAt_const).clog hl)
theorem primeZetaPoleLog_real {σ : ℝ} (hσ : 1 < σ) :
    primeZetaPoleLog (σ:ℂ) = Complex.log (zetaPoleFactor (σ:ℂ)) := by
  have him : (primeZetaPoleLog (σ:ℂ)).im = 0 := by
    rw [primeZetaPoleLog,Complex.add_im,primeZetaLog_im_eq_zero hσ]
    have hh : (σ:ℂ)-1 = ((σ-1:ℝ):ℂ) := by push_cast; rfl
    rw [hh,←Complex.ofReal_log (by linarith : 0 ≤ σ-1),Complex.ofReal_im,add_zero]
  rw [←primeZetaPoleLog_exp (by simpa only [Complex.ofReal_re] using hσ)]
  symm
  apply Complex.log_exp <;> rw [him] <;> linarith [Real.pi_pos]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Filter
open scoped Topology
theorem squarefreeContourSeries_eq_LSeries_on_right {z δ T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : 0 < δ) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T)) (hf1 : f 1 = 0)
    (he : ∀ s ∈ zetaOpenRectangle δ T, Complex.exp (f s) = zetaPoleFactor s) :
    ∀ s ∈ zetaOpenRectangle 0 T,
      squarefreeContourSeries z f s = LSeries (fun n => (squarefreeWeight z n:ℂ)) s := by
  have h1 := zetaOpenRectangle_one hδ hT
  have hlocal := normalized_log_eq_principal_near (hf 1 h1).continuousAt hf1
    (Filter.eventuallyEq_of_mem ((zetaOpenRectangle_isOpen δ T).mem_nhds h1) he)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let d := min ε 1 / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdε : d < ε := by dsimp [d]; have := min_le_left ε 1; linarith
  have hd1 : d < 1 := by dsimp [d]; have := min_le_right ε 1; linarith
  have hw : ((1+d:ℝ):ℂ) ∈ zetaOpenRectangle 0 T := by
    change (1+d ∈ Ioo (1-0) 2) ∧ (0:ℝ) ∈ Ioo (-T) T
    constructor <;> constructor <;> linarith
  have hsub : zetaOpenRectangle 0 T ⊆ zetaOpenRectangle δ T := by
    intro s hs
    exact ⟨⟨by have := hs.1.1; linarith,hs.1.2⟩,hs.2⟩
  have hbase : f ((1+d:ℝ):ℂ) = primeZetaPoleLog ((1+d:ℝ):ℂ) := by
    rw [primeZetaPoleLog_real (by linarith : 1 < 1+d)]
    apply hball
    rw [dist_eq_norm]
    have heq : (((1+d:ℝ):ℂ)-1) = (d:ℂ) := by push_cast; ring
    rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact hdε
  let : ContractibleSpace (zetaOpenRectangle 0 T) :=
    (zetaOpenRectangle_convex 0 T).contractibleSpace ⟨_,hw⟩
  have hsim : IsSimplyConnected (zetaOpenRectangle 0 T) := by
    change SimplyConnectedSpace _
    infer_instance
  have hg : AnalyticOnNhd ℂ primeZetaPoleLog (zetaOpenRectangle 0 T) := by
    intro s hs
    exact primeZetaPoleLog_analyticAt (by simpa only [sub_zero] using hs.1.1)
  have hsame := analytic_log_unique (zetaOpenRectangle_isOpen 0 T)
    hsim.isPathConnected.isConnected.isPreconnected (hf.mono hsub) hg
    (fun s hs => (he s (hsub hs)).trans (primeZetaPoleLog_exp
      (by simpa only [sub_zero] using hs.1.1)).symm) hw hbase
  intro s hs
  rw [squarefreeContourSeries,hsame hs,primeZetaPoleLog,add_sub_cancel_right]
  exact (squarefreeDirichletSeries_factorization hz hz1
    (by simpa only [sub_zero] using hs.1.1)).symm
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory
theorem squarefreeNormalizedPerron_eq (z L : ℝ) (w : ℂ) :
    (Real.exp L:ℂ)*squarefreeNormalizedPerron z L w =
      LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+w) * Perron.f (Real.exp L) (1+w) := by
  have he : ((Real.exp L:ℝ):ℂ)^(1+w) = (Real.exp L:ℂ)*exp ((L:ℂ)*w) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'),
      ←Complex.ofReal_log (Real.exp_pos L).le,Real.log_exp,mul_add,mul_one,Complex.exp_add,
      ←Complex.ofReal_exp]
  rw [squarefreeNormalizedPerron,Perron.f,he]
  have hden : (1:ℂ)+w+1 = 2+w := by ring
  rw [hden]
  ring
theorem squarefreeNormalizedPerron_riesz {z L c : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : 0 < c) (hxnat : ∀ n : ℕ, Real.exp L ≠ (n:ℝ)) :
    (Real.exp L:ℂ)*VerticalIntegral' (squarefreeNormalizedPerron z L) c =
      squarefreeRieszSum z (Real.exp L) := by
  have hp := squarefree_perron_riesz hz hz1 (Real.exp_pos L)
    (show 1 < 1+c by linarith) hxnat
  rw [←hp]
  simp only [VerticalIntegral',VerticalIntegral,smul_eq_mul]
  have heq : (fun t : ℝ => (Real.exp L:ℂ)*squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) =
      (fun t : ℝ => LSeries (fun n => (squarefreeWeight z n:ℂ)) (((1+c:ℝ):ℂ)+(t:ℂ)*I) *
        Perron.f (Real.exp L) (((1+c:ℝ):ℂ)+(t:ℂ)*I)) := by
    funext t
    rw [squarefreeNormalizedPerron_eq]
    congr 2 <;> push_cast <;> ring
  rw [←heq,integral_const_mul]
  ring
theorem squarefreeNormalizedPerron_eq_continuation {z L δ T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : 0 < δ) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T)) (hf1 : f 1 = 0)
    (he : ∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s)
    {w : ℂ} (hw : 1+w ∈ zetaOpenRectangle 0 T) :
    squarefreeNormalizedPerron z L w =
      fractionalContourIntegrand z (squarefreeRieszKernel z L f) w := by
  rw [squarefreeRieszKernel_factorization,
    squarefreeContourSeries_eq_LSeries_on_right hz hz1 hδ hT hf hf1 he (1+w) hw]
  rfl
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set MeasureTheory
theorem squarefreeRiesz_finite_contour_shift {z L δ c T : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hδ : 0 < δ) (hδ4 : δ ≤ 1/4)
    (hc : 0 < c) (hcδ : c ≤ δ/4) (hT : 1 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T))) (hf1 : f 1 = 0)
    (he : ∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = zetaPoleFactor s) :
    (1/(2*(Real.pi:ℂ)*I))*VIntegral (squarefreeNormalizedPerron z L) c (-T) T =
      (1/(2*(Real.pi:ℂ)*I)) *
        (VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) (-T) T +
         HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c T -
         HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c (-T)) +
      (Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 (δ/4), (t^(-z):ℝ) • squarefreeRieszKernel z L f (-(t:ℂ))) := by
  obtain ⟨hrect,hlocal⟩ := squarefreeRieszKernel_contour_regular (L := L)
    hz hz1.le hδ hδ4 hc hcδ hT hf
  have hshift := fractionalContourShift hz hz1 (by linarith : 0 < δ/4) hc hcδ
    (by linarith : 0 < T) (by linarith : 2*(δ/4) < 3*δ/4) hrect hlocal
  have hright : VIntegral (squarefreeNormalizedPerron z L) c (-T) T =
      VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) c (-T) T := by
    unfold VIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have htt : -T ≤ t ∧ t ≤ T := by
      simpa only [uIcc_of_le (by linarith : -T ≤ T),mem_Icc] using ht
    apply squarefreeNormalizedPerron_eq_continuation hz hz1.le hδ (by linarith : 0 < 2*T) hf hf1 he
    change (1-0 < (1+((c:ℂ)+(t:ℂ)*I)).re ∧ (1+((c:ℂ)+(t:ℂ)*I)).re < 2) ∧
      (-(2*T) < (1+((c:ℂ)+(t:ℂ)*I)).im ∧ (1+((c:ℂ)+(t:ℂ)*I)).im < 2*T)
    simp only [sub_zero,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im,mul_re,mul_im,
      I_re,I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
    constructor <;> constructor <;> linarith [htt.1,htt.2]
  rw [←hright] at hshift
  simpa only [neg_div] using hshift
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory
theorem squarefreeLSeries_measurable (z : ℝ) :
    Measurable (LSeries (fun n => (squarefreeWeight z n:ℂ))) := by
  apply Measurable.tsum
  intro n
  apply Continuous.measurable
  exact continuous_iff_continuousAt.mpr (fun s => (LSeries.hasDerivAt_term _ n s).continuousAt)
theorem squarefreeLSeries_vertical_bound {z σ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hσ : 1 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I)‖ ≤ M := by
  have hs (t : ℝ) : LSeriesSummable (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n)
      (by simpa using hσ)
  let M := ∑' n, ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(0:ℂ)*I) n‖
  refine ⟨M,tsum_nonneg (fun _ => norm_nonneg _),fun t => ?_⟩
  calc
    _ ≤ ∑' n, ‖LSeries.term (fun n => (squarefreeWeight z n:ℂ)) ((σ:ℂ)+(t:ℂ)*I) n‖ :=
      norm_tsum_le_tsum_norm (hs t).norm
    _ = M := by
      apply tsum_congr
      intro n
      simp only [LSeries.norm_term_eq,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
        mul_zero,zero_mul,sub_zero,add_zero]
theorem squarefreeNormalizedPerron_integrable {z L c : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hc : 0 < c) :
    Integrable (fun t : ℝ => squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) := by
  obtain ⟨M,hM,hMb⟩ := squarefreeLSeries_vertical_bound hz hz1 (show 1 < 1+c by linarith)
  have hm : Measurable (fun t : ℝ => squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) := by
    unfold squarefreeNormalizedPerron
    exact ((squarefreeLSeries_measurable z).comp (by fun_prop)).mul (by fun_prop) |>.div (by fun_prop)
  have hi : Integrable (fun t : ℝ => (5*M*Real.exp (L*c))/(1+t^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*M*Real.exp (L*c))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [squarefreeNormalizedPerron_norm]
  have hseries : ‖LSeries (fun n => (squarefreeWeight z n:ℂ)) (1+((c:ℂ)+(t:ℂ)*I))‖ ≤ M := by
    convert hMb t using 1
    congr 2
    push_cast
    ring
  have hden := rieszDenominator_inv_bound (s := 1+((c:ℂ)+(t:ℂ)*I)) (by simp; linarith)
  have hden' : 1/(‖1+((c:ℂ)+(t:ℂ)*I)‖*‖2+((c:ℂ)+(t:ℂ)*I)‖) ≤ 5/(1+t^2) := by
    simpa only [show (1:ℂ)+((c:ℂ)+(t:ℂ)*I)+1 = 2+((c:ℂ)+(t:ℂ)*I) by ring,
      add_im,one_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,zero_add,add_zero] using hden
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
  calc
    _ ≤ (M*Real.exp (L*c))*(5/(1+t^2)) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul (mul_le_mul_of_nonneg_right hseries (Real.exp_pos _).le)
        _ (by positivity) (by positivity)
      simpa only [one_div] using hden'
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem squarefreeNormalizedPerron_tail_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L c T ε : ℝ), 0 < c → c ≤ 1 → 3 < T → |ε| = 1 →
      ‖∫ t : ℝ in Ioi T, squarefreeNormalizedPerron z L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)‖ ≤
        2*C*Real.exp (L*c)*T^(-1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := squarefreeNormalizedPerron_high_bound hz hz1
  refine ⟨C,hC,?_⟩
  intro L c T ε hc hc1 hT hε
  have hT0 : 0 < T := by linarith
  have hi : IntegrableOn (fun t : ℝ => C*Real.exp (L*c)*t^(-3/2:ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hT0).const_mul _
  calc
    _ ≤ ∫ t : ℝ in Ioi T, C*Real.exp (L*c)*t^(-3/2:ℝ) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hT0.trans ht
      have hp := hb L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)
        (by simpa using hc) (by simpa using hc1)
        (by simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos ht0] using hT.trans ht)
      simpa only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos ht0] using hp
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hT0]
      norm_num
      ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem perron_normalization_norm :
    ‖(1/(2*(Real.pi:ℂ)*I):ℂ)‖ = 1/(2*Real.pi) := by
  simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]
theorem squarefreeNormalizedPerron_truncation_bound {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L c T : ℝ, 0 < c → c ≤ 1 → 3 < T →
      ‖VerticalIntegral' (squarefreeNormalizedPerron z L) c -
        (1/(2*(Real.pi:ℂ)*I))*VIntegral (squarefreeNormalizedPerron z L) c (-T) T‖ ≤
        C*Real.exp (L*c)*T^(-1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := squarefreeNormalizedPerron_tail_bound hz hz1
  refine ⟨4*C/(2*Real.pi),by positivity,?_⟩
  intro L c T hc hc1 hT
  let P := squarefreeNormalizedPerron z L
  have hlo : ‖∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*Real.exp (L*c)*T^(-1/2:ℝ) := by
    rw [←integral_comp_neg_Ioi T (fun t : ℝ => P ((c:ℂ)+(t:ℂ)*I))]
    simpa only [neg_one_mul] using hb L c T (-1) hc hc1 hT (by norm_num)
  have hhi : ‖∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*Real.exp (L*c)*T^(-1/2:ℝ) := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [one_mul] using hb L c T 1 hc hc1 hT (by norm_num)
  have heq : VerticalIntegral' P c -
      (1/(2*(Real.pi:ℂ)*I))*VIntegral P c (-T) T =
      (1/(2*(Real.pi:ℂ)*I))*I*
        ((∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)) +
         (∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I))) := by
    rw [VerticalIntegral',verticalIntegral_split_three (-T) T
      (squarefreeNormalizedPerron_integrable hz hz1 hc)]
    simp only [smul_eq_mul]
    ring
  rw [heq,norm_mul,norm_mul,perron_normalization_norm,norm_I,mul_one]
  calc
    _ ≤ (1/(2*Real.pi))*(
      ‖∫ t : ℝ in Iic (-T), P ((c:ℂ)+(t:ℂ)*I)‖ +
      ‖∫ t : ℝ in Ici T, P ((c:ℂ)+(t:ℂ)*I)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1/(2*Real.pi))*(2*C*Real.exp (L*c)*T^(-1/2:ℝ) +
        2*C*Real.exp (L*c)*T^(-1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem re_contour_error_le {P V J U D K a : ℂ} (he : V = a*(J+U-D)+K) :
    |P.re-K.re| ≤ ‖P-V‖ + ‖a‖*(‖J‖+‖U‖+‖D‖) := by
  have hid : P-K = (P-V)+a*(J+U-D) := by rw [he]; ring
  have hsum : ‖J+U-D‖ ≤ ‖J‖+‖U‖+‖D‖ := by
    linarith [norm_sub_le (J+U) D,norm_add_le J U]
  calc
    _ ≤ ‖P-K‖ := by simpa only [sub_re] using abs_re_le_norm (P-K)
    _ = ‖(P-V)+a*(J+U-D)‖ := by rw [hid]
    _ ≤ ‖P-V‖+‖a*(J+U-D)‖ := norm_add_le _ _
    _ ≤ ‖P-V‖+‖a‖*(‖J‖+‖U‖+‖D‖) := by
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (norm_nonneg a))
theorem squarefreeRiesz_contour_error_le : ∃ r : ℝ, 0 < r ∧
    ∀ {z L δ c T : ℝ}, 0 ≤ z → z < 1 → 0 < δ → δ ≤ 1/4 → δ/4 < r →
      0 < c → c ≤ δ/4 → 1 < T →
      ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T)) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ (2*T), exp (f s) = zetaPoleFactor s) →
      |(VerticalIntegral' (squarefreeNormalizedPerron z L) c).re -
        squarefreeRieszLocalHankel z (δ/4) L| ≤
      ‖VerticalIntegral' (squarefreeNormalizedPerron z L) c -
        (1/(2*(Real.pi:ℂ)*I))*VIntegral (squarefreeNormalizedPerron z L) c (-T) T‖ +
      (1/(2*Real.pi)) *
        (‖VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) (-T) T‖ +
         ‖HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c T‖ +
         ‖HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ/4) c (-T)‖) := by
  obtain ⟨r,hr,hcut⟩ := squarefreeRiesz_cut_identification
  refine ⟨r,hr,?_⟩
  intro z L δ c T hz hz1 hδ hδ4 hδr hc hcδ hT f hf hf1 he
  have hs := squarefreeRiesz_finite_contour_shift (L := L) hz hz1 hδ hδ4 hc hcδ hT hf hf1 he
  have hb := re_contour_error_le (P := VerticalIntegral' (squarefreeNormalizedPerron z L) c) hs
  rw [hcut hδ (by linarith : 0 < 2*T) hδr hf hf1 he z L,perron_normalization_norm] at hb
  exact hb
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set MeasureTheory
theorem squarefreeRieszKernel_bound {z L C B : ℝ} (hz : 0 ≤ z)
    {f : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) (hs : 1/2 ≤ (1+w).re)
    (hf : exp (f (1+w)) = zetaPoleFactor (1+w))
    (hG : ‖squarefreeAnalyticFactor z (1+w)‖ ≤ C)
    (hζ : ‖riemannZeta (1+w)‖ ≤ B) :
    ‖fractionalContourIntegrand z (squarefreeRieszKernel z L f) w‖ ≤
      5*C*B^z*Real.exp (L*w.re)/(1+w.im^2) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hG
  have hB : 0 ≤ B := (norm_nonneg _).trans hζ
  have hden : 1/(‖1+w‖*‖2+w‖) ≤ 5/(1+w.im^2) := by
    simpa only [show (1:ℂ)+w+1 = 2+w by ring,add_im,one_im,zero_add] using
      rieszDenominator_inv_bound hs
  rw [squarefreeRieszKernel_norm hw hf,div_eq_mul_inv]
  calc
    _ ≤ (C*B^z*Real.exp (L*w.re))*(5/(1+w.im^2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul hG (Real.rpow_le_rpow (norm_nonneg _) hζ hz)
            (Real.rpow_nonneg (norm_nonneg _) _) hC) (Real.exp_pos _).le
      · simpa only [one_div] using hden
      · positivity
      · positivity
    _ = _ := by ring
theorem verticalIntegral_bound_by_cauchy {f : ℂ → ℂ} {σ T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Ioc (-T) T, ‖f ((σ:ℂ)+(t:ℂ)*I)‖ ≤ D/(1+t^2)) :
    ‖VIntegral f σ (-T) T‖ ≤ D*Real.pi := by
  have hi : Integrable (fun t : ℝ => D/(1+t^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul D
  rw [VIntegral,norm_smul,Complex.norm_I,one_mul,
    intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  calc
    _ ≤ ∫ t : ℝ in Ioc (-T) T, D/(1+t^2) := by
      apply norm_integral_le_of_norm_le hi.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf t ht
    _ ≤ ∫ t : ℝ, D/(1+t^2) := by
      apply setIntegral_le_integral hi
      filter_upwards with t
      positivity
    _ = D*Real.pi := by
      simp only [div_eq_mul_inv,integral_const_mul,integral_univ_inv_one_add_sq]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set MeasureTheory
theorem squarefreeRiesz_left_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A C G : ℝ, A ∈ Ioc 0 (1/2) ∧ 0 < C ∧ 0 < G ∧
      ∀ (δ T L : ℝ) (f : ℂ → ℂ), 0 < δ → δ ≤ 1/4 → 4 ≤ T → δ ≤ A/Real.log T →
      (∀ t ∈ Icc (-T) T, exp (f (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I))) =
        zetaPoleFactor (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I))) →
      ‖VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ) (-T) T‖ ≤
        (5*G*(C/δ)^z*Real.exp (-(L*δ)))*Real.pi := by
  obtain ⟨A,C,hA,hC,hζ⟩ := zeta_left_contour_bound
  obtain ⟨G,hG,hGb⟩ := squarefreeAnalyticFactor_uniform_bound hz hz1 (by norm_num : (1/2:ℝ) < 3/4)
  refine ⟨A,C,G,hA,hC,hG,?_⟩
  intro δ T L f hδ hδ4 hT hδA hf
  apply verticalIntegral_bound_by_cauchy (by linarith : 0 ≤ T) (by positivity)
  intro t ht
  let w : ℂ := ((-δ:ℝ):ℂ)+(t:ℂ)*I
  have hw : w ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [w,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_zero,zero_re] at hr
    linarith
  have hsr : (3/4:ℝ) ≤ (1+w).re := by
    simp only [w,add_re,one_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
      zero_mul,sub_zero,add_zero]
    linarith
  have hζw : ‖riemannZeta (1+w)‖ ≤ C/δ := by
    have htT : |t| ≤ T := abs_le.mpr ⟨ht.1.le,ht.2⟩
    have h := hζ δ T hδ hδ4 hT hδA t htT
    have heq : (1:ℂ)+w = ((1-δ:ℝ):ℂ)+(t:ℂ)*I := by
      simp only [w,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]
      ring
    rw [heq]
    exact h
  have he := squarefreeRieszKernel_bound (L := L) hz hw (by linarith : (1/2:ℝ) ≤ (1+w).re)
    (hf t ⟨ht.1.le,ht.2⟩) (hGb (1+w) hsr) hζw
  simpa only [w,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
    sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,mul_neg] using he
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Set
theorem squarefreeRieszKernel_high_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A C : ℝ, A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
      ∀ (L : ℝ) (f : ℂ → ℂ) (w : ℂ), 3 < |w.im| →
        3/4 ≤ (1+w).re → (1+w).re ≤ 2 →
        1-A/Real.log |w.im| ≤ (1+w).re →
        exp (f (1+w)) = zetaPoleFactor (1+w) →
        ‖fractionalContourIntegrand z (squarefreeRieszKernel z L f) w‖ ≤
          C*Real.exp (L*w.re)*|w.im|^(-3/2:ℝ) := by
  obtain ⟨A,C,hA,hC,hζ⟩ := zeta_fractional_power_high_bound
  obtain ⟨G,hG,hGb⟩ := squarefreeAnalyticFactor_uniform_bound hz hz1 (by norm_num : (1/2:ℝ) < 3/4)
  refine ⟨A,G*C,hA,mul_pos hG hC,?_⟩
  intro L f w ht hs hs2 hsA hf
  have ht0 : 0 < |w.im| := by linarith
  have hw : w ≠ 0 := by
    intro hw
    simp only [hw,zero_im,abs_zero] at ht
    linarith
  have heq : (((1+w).re:ℝ):ℂ)+(w.im:ℂ)*I = 1+w := by
    apply Complex.ext <;> simp
  have hb := hζ z (1+w).re w.im hz hz1 ht ⟨hsA,hs2⟩
  rw [heq] at hb
  have hd : |w.im|^2 ≤ ‖1+w‖*‖2+w‖ := by
    simpa only [add_im,one_im,zero_add,sq_abs,
      show (1:ℂ)+w+1 = 2+w by ring] using rieszDenominator_im_lower_bound (1+w)
  have hp : |w.im|^(1/2:ℝ)/|w.im|^2 = |w.im|^(-3/2:ℝ) := by
    rw [←Real.rpow_ofNat,←Real.rpow_sub ht0]
    norm_num
  rw [squarefreeRieszKernel_norm hw hf]
  calc
    _ ≤ (G*(C*|w.im|^(1/2:ℝ))*Real.exp (L*w.re))/|w.im|^2 := by
      apply div_le_div₀ (by positivity) _ (pow_pos ht0 2) hd
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hGb (1+w) hs) hb (Real.rpow_nonneg (norm_nonneg _) _) hG.le)
        (Real.exp_pos _).le
    _ = (G*C)*Real.exp (L*w.re)*(|w.im|^(1/2:ℝ)/|w.im|^2) := by ring
    _ = _ := by rw [hp]
theorem squarefreeRiesz_horizontal_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A C : ℝ, A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
      ∀ (δ c T L ε : ℝ) (f : ℂ → ℂ), 0 ≤ δ → δ ≤ 1/4 → 0 ≤ c → c ≤ 1 →
        3 < T → 0 ≤ L → δ ≤ A/Real.log T → |ε| = 1 →
        (∀ u ∈ Icc (-δ) c, exp (f (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I))) =
          zetaPoleFactor (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I))) →
        ‖HIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f))
          (-δ) c (ε*T)‖ ≤ C*Real.exp (L*c)*T^(-3/2:ℝ)*(δ+c) := by
  obtain ⟨A,C,hA,hC,hb⟩ := squarefreeRieszKernel_high_bound hz hz1
  refine ⟨A,C,hA,hC,?_⟩
  intro δ c T L ε f hδ hδ4 hc hc1 hT hL hδA hε hf
  have hT0 : 0 < T := by linarith
  have hac : -δ ≤ c := by linarith
  unfold HIntegral
  have hbound : ‖∫ u in -δ..c,
      fractionalContourIntegrand z (squarefreeRieszKernel z L f)
        ((u:ℂ)+((ε*T:ℝ):ℂ)*I)‖ ≤
      (C*Real.exp (L*c)*T^(-3/2:ℝ))*|c-(-δ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hu' : -δ ≤ u ∧ u ≤ c := by
      have hh : u ∈ Ioc (-δ) c := by simpa only [uIoc_of_le hac] using hu
      exact ⟨hh.1.le,hh.2⟩
    have hi : |(((u:ℂ)+((ε*T:ℝ):ℂ)*I)).im| = T := by
      simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
        zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos hT0]
    have hr : (((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re = u := by simp
    have hs : (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re = 1+u := by simp
    have ht := hb L f ((u:ℂ)+((ε*T:ℝ):ℂ)*I)
      (by rwa [hi]) (by rw [hs]; linarith) (by rw [hs]; linarith)
      (by rw [hi,hs]; linarith) (hf u hu')
    rw [hi,hr] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 hL)) hC.le)
      (Real.rpow_nonneg hT0.le _))
  rw [abs_of_nonneg (by linarith : 0 ≤ c-(-δ))] at hbound
  simpa only [sub_neg_eq_add,add_comm c δ] using hbound
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
noncomputable def perronScaleWidth (A q : ℝ) : ℝ :=
  zetaContourWidth A (Real.exp q) / 4
theorem perronScale_log_bound {q : ℝ} (hq : 2 ≤ q) :
    1+Real.log (Real.exp q+3) ≤ 2*q := by
  have he : 3 ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlog : Real.log (Real.exp q+3) ≤ q+1 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add]
    nlinarith
  linarith
theorem perronScaleWidth_pos {A q : ℝ} (hA : 0 < A) : 0 < perronScaleWidth A q := by
  have hlog : 0 < Real.log (Real.exp q+3) := Real.log_pos (by linarith [Real.exp_pos q])
  unfold perronScaleWidth zetaContourWidth
  positivity
theorem perronScaleWidth_mul_lower {A q : ℝ} (hA : 0 < A) (hq : 2 ≤ q) :
    A/2048*q ≤ q^10*perronScaleWidth A q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log (Real.exp q+3) := Real.log_pos (by linarith [Real.exp_pos q])
  have hD : 0 < (1+Real.log (Real.exp q+3))^9 := by positivity
  have hDle := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (Real.exp q+3))
    (perronScale_log_bound hq) 9
  have hw : A/(4*(2*q)^9) ≤ perronScaleWidth A q := by
    unfold perronScaleWidth zetaContourWidth
    rw [div_div]
    apply div_le_div_of_nonneg_left hA.le (mul_pos hD (by norm_num))
    nlinarith
  calc
    A/2048*q = q^10*(A/(4*(2*q)^9)) := by
      field_simp
      ring
    _ ≤ q^10*perronScaleWidth A q := mul_le_mul_of_nonneg_left hw (pow_nonneg hq0.le _)
theorem perronScale_right_le_width {A q : ℝ} (hA : 0 < A)
    (hq : 2 ≤ q) (hqA : 2048/A ≤ q) :
    1/q^10 ≤ perronScaleWidth A q := by
  have hq0 : 0 < q := by linarith
  apply (div_le_iff₀ (pow_pos hq0 10)).mpr
  have hAq : 2048 ≤ q*A := (div_le_iff₀ hA).mp hqA
  have hlower := perronScaleWidth_mul_lower hA hq
  nlinarith
theorem perronScaleWidth_upper {A q : ℝ} (hA : 0 ≤ A) (hq : 2 ≤ q) :
    perronScaleWidth A q ≤ A/(4*q) := by
  have hq0 : 0 < q := by linarith
  have hlog : q ≤ Real.log (Real.exp q+3) := by
    have h := Real.log_le_log (Real.exp_pos q) (show Real.exp q ≤ Real.exp q+3 by linarith)
    simpa only [Real.log_exp] using h
  have hbase : 1 ≤ 1+Real.log (Real.exp q+3) := by linarith
  have hpow := le_self_pow₀ hbase (by norm_num : (9:ℕ) ≠ 0)
  unfold perronScaleWidth zetaContourWidth
  rw [div_div]
  apply div_le_div_of_nonneg_left hA (mul_pos (by norm_num) hq0)
  nlinarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Complex
theorem zeta_rectangle_log_below : ∃ A₀ : ℝ, 0 < A₀ ∧ A₀ ≤ 1/4 ∧
    ∀ A : ℝ, 0 < A → A ≤ A₀ → ∀ T : ℝ, 0 < T →
      ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (zetaOpenRectangle (zetaContourWidth A T) T) ∧
        f 1 = 0 ∧ ∀ s ∈ zetaOpenRectangle (zetaContourWidth A T) T,
          exp (f s) = zetaPoleFactor s := by
  obtain ⟨A₀,hA₀,hA₀4,hlog⟩ := zeta_rectangle_log
  refine ⟨A₀,hA₀,hA₀4,?_⟩
  intro A _ hAA T hT
  obtain ⟨f,hf,hf1,he⟩ := hlog T hT
  have hw : zetaContourWidth A T ≤ zetaContourWidth A₀ T := by
    unfold zetaContourWidth
    exact div_le_div_of_nonneg_right hAA (pow_nonneg (by
      have := Real.log_pos (show 1 < T+3 by linarith)
      linarith) _)
  have hsub : zetaOpenRectangle (zetaContourWidth A T) T ⊆
      zetaOpenRectangle (zetaContourWidth A₀ T) T := by
    intro s hs
    exact ⟨⟨by linarith [hs.1.1],hs.1.2⟩,hs.2⟩
  exact ⟨f,hf.mono hsub,hf1,fun s hs => he s (hsub hs)⟩
theorem perronScale_height_gt_three {q : ℝ} (hq : 8 ≤ q) :
    3 < Real.exp q/2 := by
  linarith [Real.add_one_le_exp q]
theorem perronScaleWidth_le_log_height {A q : ℝ} (hA : 0 < A) (hq : 8 ≤ q) :
    perronScaleWidth A q ≤ A/Real.log (Real.exp q/2) := by
  have hq0 : 0 < q := by linarith
  have hT := perronScale_height_gt_three hq
  have hlog : 0 < Real.log (Real.exp q/2) := Real.log_pos (by linarith)
  have hlogq : Real.log (Real.exp q/2) ≤ q := by
    calc
      _ ≤ Real.log (Real.exp q) := Real.log_le_log (by positivity) (by linarith [Real.exp_pos q])
      _ = q := Real.log_exp q
  apply (le_div_iff₀ hlog).mpr
  calc
    perronScaleWidth A q*Real.log (Real.exp q/2) ≤ perronScaleWidth A q*q :=
      mul_le_mul_of_nonneg_left hlogq (perronScaleWidth_pos hA).le
    _ ≤ (A/(4*q))*q :=
      mul_le_mul_of_nonneg_right (perronScaleWidth_upper hA.le (by linarith)) hq0.le
    _ = A/4 := by field_simp
    _ ≤ A := by linarith
theorem perronScaleWidth_four_le {A q : ℝ} (hA : 0 < A) (hq : 2 ≤ q) :
    4*perronScaleWidth A q ≤ A := by
  have hq0 : 0 < q := by linarith
  calc
    _ ≤ 4*(A/(4*q)) := mul_le_mul_of_nonneg_left (perronScaleWidth_upper hA.le hq) (by norm_num)
    _ = A/q := by ring
    _ ≤ A := div_le_self hA.le (by linarith)
theorem perron_inner_contour_mem {η c T : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/4)
    (hc : c ≤ η) (hT : 0 < T) {w : ℂ}
    (hr : -η ≤ w.re ∧ w.re ≤ c) (hi : |w.im| ≤ T) :
    1+w ∈ zetaOpenRectangle (4*η) (2*T) := by
  have him := abs_le.mp hi
  change (1-4*η < (1+w).re ∧ (1+w).re < 2) ∧
    (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
  simp only [add_re,one_re,add_im,one_im,zero_add]
  constructor <;> constructor <;> linarith [hr.1,hr.2,him.1,him.2]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Filter
open scoped Topology
theorem squarefreeRieszSingularFactor_local_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ContinuousOn (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ))) (Icc 0 r) ∧
      ∀ t ∈ Icc 0 r, ‖squarefreeRieszSingularFactor z (1-(t:ℂ))‖ ≤ C := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.eventually_nhds_iff.mp
    (squarefreeRieszSingularFactor_analyticAt_one hz hz1).eventually_continuousAt
  let r := δ/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hf : ContinuousOn (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ))) (Icc 0 r) := by
    intro t ht
    have hd : dist (1-(t:ℂ)) 1 < δ := by
      rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      dsimp [r] at ht
      linarith [ht.2]
    exact (ContinuousAt.comp (f := fun t : ℝ => (1:ℂ)-(t:ℂ)) (hcont hd)
      (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨r,max C 0,hr,le_max_right _ _,hf,fun t ht => (hC t ht).trans (le_max_left _ _)⟩
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology
theorem stretched_exp_isLittleO_rpow {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (b : ℝ) :
    (fun L : ℝ => Real.exp (-a*L^α)) =o[atTop] (fun L => L^b) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (b/α)).comp_tendsto
    (tendsto_rpow_atTop hα)
  apply h.congr' (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  dsimp only [Function.comp_apply]
  rw [←Real.rpow_mul hL.le]
  congr 1
  field_simp
theorem fractional_laplace_moving_tail_isBigO {z : ℝ} (hz1 : z < 1)
    {η : ℝ → ℝ} (hη : ∀ᶠ L in atTop, 0 ≤ η L) (j : ℕ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi (η L), t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =O[atTop] (fun L => Real.exp (-(L*η L/2))) := by
  refine isBigO_iff.mpr ⟨Real.Gamma ((j:ℝ)+1-z),?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hη] with L hL hηL
  have hL0 : 0 < L := by linarith
  have hn : 0 ≤ ∫ t : ℝ in Ioi (η L), t^((j:ℝ)-z)*Real.exp (-(L*t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (hηL.trans ht.le) _) (Real.exp_pos _).le
  have hg : 0 ≤ Real.Gamma ((j:ℝ)+1-z) :=
    (Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) j; linarith)).le
  rw [Real.norm_eq_abs,abs_of_nonneg hn,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(L*η L/2))*(L/2)^(z-j-1)*Real.Gamma ((j:ℝ)+1-z) :=
      fractional_laplace_tail_bound hz1 hL0 hηL j
    _ ≤ Real.exp (-(L*η L/2))*1*Real.Gamma ((j:ℝ)+1-z) := by
      apply mul_le_mul_of_nonneg_right _ hg
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    _ = _ := by ring
theorem fractional_laplace_moving_tail_isLittleO {z a α : ℝ} (hz1 : z < 1)
    (ha : 0 < a) (hα : 0 < α) {η : ℝ → ℝ}
    (hη : ∀ᶠ L in atTop, 0 ≤ η L)
    (hgrowth : ∀ᶠ L in atTop, a*L^α ≤ L*η L/2) (j : ℕ) (b : ℝ) :
    (fun L : ℝ => ∫ t : ℝ in Ioi (η L), t^((j:ℝ)-z)*Real.exp (-(L*t)))
      =o[atTop] (fun L => L^b) := by
  apply (fractional_laplace_moving_tail_isBigO hz1 hη j).trans_isLittleO
  apply IsBigO.trans_isLittleO (g := fun L : ℝ => Real.exp (-a*L^α)) _
    (stretched_exp_isLittleO_rpow ha hα b)
  apply isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [hgrowth] with L hL
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
  exact Real.exp_le_exp.mpr (by linarith)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology
theorem laplace_cutoff_difference_bound {z L C r δ : ℝ}
    (hz1 : z < 1) (hL : 0 < L) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 r)))
    (hbound : ∀ t ∈ Ioc 0 r, ‖f t‖ ≤ C) :
    ‖(∫ t : ℝ in Ioc 0 r, (t^(-z)*Real.exp (-(L*t))) • f t) -
      (∫ t : ℝ in Ioc 0 δ, (t^(-z)*Real.exp (-(L*t))) • f t)‖ ≤
      C*(∫ t : ℝ in Ioi δ, t^(-z)*Real.exp (-(L*t))) := by
  let W : ℝ → ℂ := fun t => (t^(-z)*Real.exp (-(L*t))) • f t
  have h0r := laplace_weighted_integrable hz1 hL 0 f hf
    (by simpa only [pow_zero,mul_one] using hbound)
  have h0δ : IntegrableOn W (Ioc 0 δ) :=
    h0r.mono_set (Ioc_subset_Ioc_right hδr)
  have hδr' : IntegrableOn W (Ioc δ r) :=
    h0r.mono_set (Ioc_subset_Ioc_left hδ)
  have heq : (∫ t : ℝ in Ioc 0 r, W t) - (∫ t : ℝ in Ioc 0 δ, W t) =
      ∫ t : ℝ in Ioc δ r, W t := by
    have hs := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mpr h0δ)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδr).mpr hδr')
    simp only [intervalIntegral.integral_of_le hδ,intervalIntegral.integral_of_le hδr,
      intervalIntegral.integral_of_le (hδ.trans hδr)] at hs
    exact sub_eq_of_eq_add' hs.symm
  change ‖(∫ t : ℝ in Ioc 0 r, W t) - (∫ t : ℝ in Ioc 0 δ, W t)‖ ≤ _
  rw [heq]
  have hmajor : IntegrableOn (fun t : ℝ => C*(t^(-z)*Real.exp (-(L*t)))) (Ioi δ) := by
    have hmajor0 : IntegrableOn (fun t : ℝ => C*(t^(-z)*Real.exp (-(L*t)))) (Ioi 0) := by
      simpa only [IntegrableOn,Nat.cast_zero,zero_sub] using
        (fractional_laplace_integrable hz1 hL 0).const_mul C
    exact hmajor0.mono_set (Ioi_subset_Ioi hδ)
  calc
    _ ≤ ∫ t : ℝ in Ioc δ r, C*(t^(-z)*Real.exp (-(L*t))) := by
      apply norm_integral_le_of_norm_le (hmajor.mono_set Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := hδ.trans_lt ht.1
      have hweight : 0 ≤ t^(-z)*Real.exp (-(L*t)) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
      dsimp only [W]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight]
      calc
        _ ≤ (t^(-z)*Real.exp (-(L*t)))*C :=
          mul_le_mul_of_nonneg_left (hbound t ⟨hδ.trans_lt ht.1,ht.2⟩) hweight
        _ = _ := mul_comm _ _
    _ ≤ ∫ t : ℝ in Ioi δ, C*(t^(-z)*Real.exp (-(L*t))) := by
      apply setIntegral_mono_set hmajor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := hδ.trans_lt ht
        exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
      · exact Eventually.of_forall (fun t ht => ht.1)
    _ = _ := integral_const_mul C _
theorem laplace_moving_local_isLittleO {z C r a α : ℝ} (hz1 : z < 1)
    (hC : 0 ≤ C) (ha : 0 < a) (hα : 0 < α)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 r)))
    (hbound : ∀ t ∈ Ioc 0 r, ‖f t‖ ≤ C) {η : ℝ → ℝ}
    (hη : ∀ᶠ L in atTop, 0 ≤ η L ∧ η L ≤ r)
    (hgrowth : ∀ᶠ L in atTop, a*L^α ≤ L*η L/2) (b : ℝ) :
    (fun L : ℝ => (∫ t : ℝ in Ioc 0 r, (t^(-z)*Real.exp (-(L*t))) • f t) -
      (∫ t : ℝ in Ioc 0 (η L), (t^(-z)*Real.exp (-(L*t))) • f t))
      =o[atTop] (fun L => L^b) := by
  apply IsBigO.trans_isLittleO (g := fun L : ℝ =>
    ∫ t : ℝ in Ioi (η L), t^(-z)*Real.exp (-(L*t))) _
    (by simpa only [Nat.cast_zero,zero_sub] using
      fractional_laplace_moving_tail_isLittleO hz1 ha hα (hη.mono fun _ h => h.1) hgrowth 0 b)
  apply isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hη] with L hL hηL
  exact (laplace_cutoff_difference_bound hz1 hL hC hηL.1 hηL.2 f hf hbound).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set Filter MeasureTheory Asymptotics Finset
open scoped Topology
theorem squarefreeRiesz_moving_hankel_expansion {z a α : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (ha : 0 < a) (hα : 0 < α)
    {η : ℝ → ℝ} (hη : ∀ᶠ L in atTop, 0 ≤ η L)
    (hηlim : Tendsto η atTop (𝓝 0))
    (hgrowth : ∀ᶠ L in atTop, a*L^α ≤ L*η L/2) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun L : ℝ => squarefreeRieszLocalHankel z (η L) L -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨r,C,hr,hC,hcont,hbound⟩ := squarefreeRieszSingularFactor_local_bound hz.le hz1.le
  obtain ⟨c,hc,hcpos,hexp⟩ := squarefreeRiesz_local_hankel_real_expansion_below hz hz1 r hr
  refine ⟨c,hc,hcpos,fun H => ?_⟩
  obtain ⟨r₀,hr₀,hr₀r,hfixed⟩ := hexp H
  have hsub : Ioc (0:ℝ) r₀ ⊆ Icc 0 r := fun _ ht => ⟨ht.1.le,ht.2.trans hr₀r⟩
  have hsmall : ∀ᶠ L in atTop, η L < r₀ := hηlim.eventually (gt_mem_nhds hr₀)
  have hmove := laplace_moving_local_isLittleO hz1 hC ha hα
    (fun t : ℝ => squarefreeRieszSingularFactor z (1-(t:ℂ)))
    ((hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => hbound t (hsub ht))
    (hη.and (hsmall.mono fun _ h => h.le)) hgrowth (z-2-H)
  have hcplx := hmove.const_smul_left (Real.sin (Real.pi*z)/Real.pi)
  have hreal : (fun L : ℝ => squarefreeRieszLocalHankel z r₀ L -
      squarefreeRieszLocalHankel z (η L) L) =o[atTop] (fun L => L^(z-2-H)) := by
    apply IsBigO.trans_isLittleO _ hcplx
    apply isBigO_of_le atTop
    intro L
    change ‖((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 r₀, (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ)))).re -
      ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 (η L), (t^(-z)*Real.exp (-(L*t))) •
          squarefreeRieszSingularFactor z (1-(t:ℂ)))).re‖ ≤ _
    rw [←Complex.sub_re,←smul_sub]
    exact Complex.abs_re_le_norm _
  apply (hfixed.sub hreal.isBigO).congr_left
  intro L
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics Finset
open scoped Topology
noncomputable def perronLogScaleWidth (A L : ℝ) : ℝ :=
  perronScaleWidth A (L^(1/10:ℝ))
theorem perronScaleWidth_tendsto_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (perronScaleWidth A) atTop (𝓝 0) := by
  have hlim : Tendsto (fun q : ℝ => A/(4*q)) atTop (𝓝 0) := by
    simpa only [div_div,id_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => A/4) atTop (𝓝 (A/4))).div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall (fun q => (perronScaleWidth_pos hA (q := q)).le)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with q hq
  exact perronScaleWidth_upper hA.le hq
theorem perronLogScaleWidth_tendsto_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (perronLogScaleWidth A) atTop (𝓝 0) :=
  (perronScaleWidth_tendsto_zero hA).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10))
theorem perronLogScaleWidth_growth {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L in atTop, (A/4096)*L^(1/10:ℝ) ≤ L*perronLogScaleWidth A L/2 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually (eventually_ge_atTop (2:ℝ))] with L hL hq
  have he : (L^(1/10:ℝ))^10 = L := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hL]
    norm_num
  have h := perronScaleWidth_mul_lower hA hq
  rw [he] at h
  change (A/4096)*L^(1/10:ℝ) ≤ L*perronScaleWidth A (L^(1/10:ℝ))/2
  linarith
theorem squarefreeRiesz_perron_local_expansion {z A : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (hA : 0 < A) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z / 2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun L : ℝ => squarefreeRieszLocalHankel z (perronLogScaleWidth A L) L -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  exact squarefreeRiesz_moving_hankel_expansion hz hz1
    (div_pos hA (by norm_num)) (by norm_num : (0:ℝ) < 1/10)
    (Eventually.of_forall (fun L => (perronScaleWidth_pos hA (q := L^(1/10:ℝ))).le))
    (perronLogScaleWidth_tendsto_zero hA) (perronLogScaleWidth_growth hA)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter Set
open scoped Topology
theorem squarefreeRiesz_scale_error {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃ A C D : ℝ, 0 < A ∧ 0 < C ∧ 0 < D ∧
      ∀ᶠ q : ℝ in atTop,
        |(VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) (1/q^10)).re -
          squarefreeRieszLocalHankel z (perronScaleWidth A q) (q^10)| ≤
        C*((D/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) +
          (Real.exp q/2)^(-1/2:ℝ)) := by
  obtain ⟨A₀,hA₀,hA₀4,hlog⟩ := zeta_rectangle_log_below
  obtain ⟨A₁,D,G,hA₁,hD,hG,hleft⟩ := squarefreeRiesz_left_bound hz hz1.le
  obtain ⟨A₂,E,hA₂,hE,hhor⟩ := squarefreeRiesz_horizontal_bound hz hz1.le
  obtain ⟨F,hF,htail⟩ := squarefreeNormalizedPerron_truncation_bound hz hz1.le
  obtain ⟨r,hr,herror⟩ := squarefreeRiesz_contour_error_le
  let A := min A₀ (min A₁ A₂)
  have hA : 0 < A := lt_min hA₀ (lt_min hA₁.1 hA₂.1)
  have hAA₀ : A ≤ A₀ := min_le_left _ _
  have hAA₁ : A ≤ A₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hAA₂ : A ≤ A₂ := (min_le_right _ _).trans (min_le_right _ _)
  let C := F*Real.exp 1 + (1/(2*Real.pi))*(5*G*Real.pi+2*E*Real.exp 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨A,C,D,hA,hC,hD,?_⟩
  filter_upwards [eventually_ge_atTop (max 8 (2048/A)),
    (perronScaleWidth_tendsto_zero hA).eventually (gt_mem_nhds hr)] with q hq hqr
  have hq8 : 8 ≤ q := (le_max_left _ _).trans hq
  have hqA : 2048/A ≤ q := (le_max_right _ _).trans hq
  have hq0 : 0 < q := by linarith
  let η := perronScaleWidth A q
  let c : ℝ := 1/q^10
  let T := Real.exp q/2
  have hη : 0 < η := perronScaleWidth_pos hA
  have hη4 : 4*η ≤ 1/4 := (perronScaleWidth_four_le hA (by linarith)).trans (hAA₀.trans hA₀4)
  have hη1 : η ≤ 1/4 := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hcη : c ≤ η := perronScale_right_le_width hA (by linarith) hqA
  have hc1 : c ≤ 1 := by linarith
  have hT : 3 < T := perronScale_height_gt_three hq8
  have hT4 : 4 ≤ T := by dsimp [T]; linarith [Real.add_one_le_exp q]
  have hL : 0 ≤ q^10 := pow_nonneg hq0.le _
  have hLc : q^10*c = 1 := by dsimp [c]; field_simp
  have hηlog := perronScaleWidth_le_log_height hA hq8
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hηA₁ : η ≤ A₁/Real.log T := hηlog.trans (div_le_div_of_nonneg_right hAA₁ hlogT.le)
  have hηA₂ : η ≤ A₂/Real.log T := hηlog.trans (div_le_div_of_nonneg_right hAA₂ hlogT.le)
  obtain ⟨f,hf,hf1,he⟩ := hlog A hA hAA₀ (Real.exp q) (Real.exp_pos q)
  have hrect : zetaOpenRectangle (4*η) (2*T) =
      zetaOpenRectangle (zetaContourWidth A (Real.exp q)) (Real.exp q) := by
    dsimp [η,T,perronScaleWidth]
    congr 1 <;> ring
  rw [←hrect] at hf he
  have hbranch (u t : ℝ) (hu : u ∈ Icc (-η) c) (ht : |t| ≤ T) :
      exp (f (1+((u:ℂ)+(t:ℂ)*I))) = zetaPoleFactor (1+((u:ℂ)+(t:ℂ)*I)) := by
    apply he
    apply perron_inner_contour_mem hη hη1 hcη (by linarith : 0 < T)
    · simpa using hu
    · simpa using ht
  have hl := hleft η T (q^10) f hη hη1 hT4 hηA₁
    (fun t ht => hbranch (-η) t ⟨le_rfl,by linarith⟩ (abs_le.mpr ht))
  have hhor' (ε : ℝ) (hε : |ε| = 1) :=
    hhor η c T (q^10) ε f hη.le hη1 hc.le hc1 hT hL hηA₂ hε
      (fun u hu => hbranch u (ε*T) hu (by rw [abs_mul,hε,abs_of_pos (by linarith : 0 < T),one_mul]))
  have hhPos := hhor' 1 (by norm_num)
  have hhNeg := hhor' (-1) (by norm_num)
  simp only [one_mul,neg_one_mul] at hhPos hhNeg
  have ht := htail (q^10) c T hc hc1 hT
  have he' := herror (L := q^10) hz hz1 (by linarith : 0 < 4*η) hη4
    (by simpa using hqr) hc (by simpa using hcη) (by linarith : 1 < T) hf hf1 he
  simp only [show 4*η/4 = η by ring,show -(4*η)/4 = -η by ring] at he'
  change |(VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) c).re -
    squarefreeRieszLocalHankel z η (q^10)| ≤ _
  have hhalf : T^(-3/2:ℝ) ≤ T^(-1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlen : η+c ≤ 1 := by linarith
  have hhorbound : E*Real.exp (q^10*c)*T^(-3/2:ℝ)*(η+c) ≤
      E*Real.exp 1*T^(-1/2:ℝ) := by
    rw [hLc]
    calc
      _ ≤ E*Real.exp 1*T^(-3/2:ℝ)*1 :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ E*Real.exp 1)
  rw [hLc] at ht
  calc
    _ ≤ F*Real.exp 1*T^(-1/2:ℝ) + (1/(2*Real.pi)) *
        ((5*G*(D/η)^z*Real.exp (-(q^10*η)))*Real.pi +
          E*Real.exp 1*T^(-1/2:ℝ)+E*Real.exp 1*T^(-1/2:ℝ)) := by
      exact he'.trans (add_le_add ht (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hl (hhPos.trans hhorbound)) (hhNeg.trans hhorbound)) (by positivity)))
    _ ≤ C*((D/η)^z*Real.exp (-(q^10*η)) + T^(-1/2:ℝ)) := by
      dsimp [C]
      have hp : 0 ≤ (D/η)^z*Real.exp (-(q^10*η)) := by positivity
      have htpos : 0 ≤ T^(-1/2:ℝ) := by positivity
      have hcross₁ : 0 ≤ F*Real.exp 1*((D/η)^z*Real.exp (-(q^10*η))) := by positivity
      have hcross₂ : 0 ≤ (1/(2*Real.pi))*(5*G*Real.pi)*T^(-1/2:ℝ) := by positivity
      have hcross₃ : 0 ≤ (1/(2*Real.pi))*(2*E*Real.exp 1)*((D/η)^z*Real.exp (-(q^10*η))) := by positivity
      nlinarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem fractional_ratio_power_bound {z C δ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (C/δ)^z ≤ (1+C)/δ := by
  by_cases h : C/δ ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one (div_nonneg hC hδ.le) h hz
      _ ≤ (1+C)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  · calc
      _ ≤ C/δ := Real.rpow_le_self_of_one_le (le_of_not_ge h) hz1
      _ ≤ (1+C)/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
theorem perronScaleWidth_inverse_bound {A q : ℝ} (hA : 0 < A) (hq : 2 ≤ q) :
    1/perronScaleWidth A q ≤ (2048/A)*q^9 := by
  have hq0 : 0 < q := by linarith
  have hlow : A/2048 ≤ q^9*perronScaleWidth A q := by
    apply (mul_le_mul_iff_right₀ hq0).mp
    calc
      q*(A/2048) = (A/2048)*q := by ring
      _ ≤ q^10*perronScaleWidth A q := perronScaleWidth_mul_lower hA hq
      _ = q*(q^9*perronScaleWidth A q) := by ring
  apply (div_le_iff₀ (perronScaleWidth_pos hA)).mpr
  calc
    1 = (2048/A)*(A/2048) := by field_simp
    _ ≤ (2048/A)*(q^9*perronScaleWidth A q) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring
theorem power9_exp_decay {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun q : ℝ => q^9*Real.exp (-a*q)) =o[atTop] (fun q => q^b) := by
  have h := (isBigO_refl (fun q : ℝ => q^(9:ℝ)) atTop).mul_isLittleO
    (isLittleO_exp_neg_mul_rpow_atTop ha (b-9))
  apply h.congr'
  · exact Eventually.of_forall (fun q => by
      change q^(9:ℝ)*Real.exp (-a*q) = q^9*Real.exp (-a*q)
      rw [Real.rpow_ofNat])
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [←Real.rpow_add hq]
    congr 1
    ring
theorem perronScale_left_scalar_decay {z C A : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hC : 0 ≤ C) (hA : 0 < A) (b : ℝ) :
    (fun q : ℝ => (C/perronScaleWidth A q)^z *
      Real.exp (-(q^10*perronScaleWidth A q))) =o[atTop] (fun q => q^b) := by
  apply IsBigO.trans_isLittleO (g := fun q : ℝ => q^9*Real.exp (-(A/2048)*q)) _
    (power9_exp_decay (div_pos hA (by norm_num)) b)
  refine isBigO_iff.mpr ⟨(1+C)*(2048/A),?_⟩
  filter_upwards [eventually_ge_atTop (max 2 A)] with q hq
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hqA : A ≤ q := (le_max_right _ _).trans hq
  have hq0 : 0 < q := by linarith
  have hη := perronScaleWidth_pos hA (q := q)
  have hη1 : perronScaleWidth A q ≤ 1 := by
    apply (perronScaleWidth_upper hA.le hq2).trans
    apply (div_le_iff₀ (by positivity : 0 < 4*q)).mpr
    linarith
  have hp : (C/perronScaleWidth A q)^z ≤ (1+C)*(2048/A)*q^9 := by
    calc
      _ ≤ (1+C)/perronScaleWidth A q := fractional_ratio_power_bound hz hz1 hC hη hη1
      _ = (1+C)*(1/perronScaleWidth A q) := by ring
      _ ≤ (1+C)*((2048/A)*q^9) :=
        mul_le_mul_of_nonneg_left (perronScaleWidth_inverse_bound hA hq2) (by linarith)
      _ = _ := by ring
  have he : Real.exp (-(q^10*perronScaleWidth A q)) ≤ Real.exp (-(A/2048)*q) := by
    apply Real.exp_le_exp.mpr
    have h := perronScaleWidth_mul_lower hA hq2
    nlinarith
  have hl : 0 ≤ (C/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hC hη.le) _) (Real.exp_pos _).le
  have hr : 0 ≤ q^9*Real.exp (-(A/2048)*q) := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg hr]
  calc
    _ ≤ ((1+C)*(2048/A)*q^9)*Real.exp (-(A/2048)*q) :=
      mul_le_mul hp he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem perronScale_tail_scalar_decay (b : ℝ) :
    (fun q : ℝ => (Real.exp q/2)^(-1/2:ℝ)) =o[atTop] (fun q => q^b) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1/2) b).const_mul_left
    (1/(2:ℝ)^(-1/2:ℝ))
  apply h.congr_left
  intro q
  rw [Real.div_rpow (Real.exp_pos q).le (by norm_num),←Real.exp_mul]
  rw [show -(1/2:ℝ)*q = q*(-1/2) by ring]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter Asymptotics
open scoped Topology
theorem squarefreeRiesz_scale_decay {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℝ,
      (fun q : ℝ => (VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) (1/q^10)).re -
        squarefreeRieszLocalHankel z (perronScaleWidth A q) (q^10)) =o[atTop]
      (fun q => q^b) := by
  obtain ⟨A,C,D,hA,_,hD,hbound⟩ := squarefreeRiesz_scale_error hz hz1
  refine ⟨A,hA,fun b => ?_⟩
  have hg : (fun q : ℝ => (VerticalIntegral' (squarefreeNormalizedPerron z (q^10)) (1/q^10)).re -
      squarefreeRieszLocalHankel z (perronScaleWidth A q) (q^10)) =O[atTop]
      (fun q => (D/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) +
        (Real.exp q/2)^(-1/2:ℝ)) := by
    apply IsBigO.of_bound C
    filter_upwards [hbound] with q hq
    have hη := perronScaleWidth_pos hA (q := q)
    have hp : 0 ≤ (D/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) +
        (Real.exp q/2)^(-1/2:ℝ) := by positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp]
    exact hq
  exact hg.trans_isLittleO
    ((perronScale_left_scalar_decay hz hz1.le hD.le hA b).add (perronScale_tail_scalar_decay b))
theorem squarefreeRiesz_global_decay {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℝ,
      (fun L : ℝ => (VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re -
        squarefreeRieszLocalHankel z (perronLogScaleWidth A L) L) =o[atTop]
      (fun L => L^b) := by
  obtain ⟨A,hA,hdecay⟩ := squarefreeRiesz_scale_decay hz hz1
  refine ⟨A,hA,fun b => ?_⟩
  have h := (hdecay (10*b)).comp_tendsto
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10))
  apply h.congr'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    have he : (L^(1/10:ℝ))^10 = L := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hL]
      norm_num
    simp only [Function.comp_apply]
    rw [he]
    rfl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    simp only [Function.comp_apply]
    rw [←Real.rpow_mul hL]
    congr 1
    ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter Asymptotics Finset
open scoped Topology
theorem squarefreeRiesz_perron_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z/2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun L : ℝ =>
        (VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop] (fun L => L^(z-2-H)) := by
  obtain ⟨A,hA,hglobal⟩ := squarefreeRiesz_global_decay hz.le hz1
  obtain ⟨c,hc,hc0,hlocal⟩ := squarefreeRiesz_perron_local_expansion hz hz1 hA
  refine ⟨c,hc,hc0,fun H => ?_⟩
  have h := ((hglobal (z-2-H)).isBigO).add (hlocal H)
  apply h.congr_left
  intro L
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter MeasureTheory Set
open scoped Topology
theorem perron_integral_continuousAt_one {σ : ℝ} (hσ : 1 < σ) :
    ContinuousAt (fun x : ℝ => VerticalIntegral' (Perron.f x) σ) 1 := by
  let B : ℝ → ℝ := fun t => 5*(2:ℝ)^σ/(1+t^2)
  have hi : Integrable B := by
    simpa only [B,div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*(2:ℝ)^σ)
  have hnear : Ioo (0:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun x : ℝ => ∫ t : ℝ, Perron.f x ((σ:ℂ)+(t:ℂ)*I)) 1 := by
    apply continuousAt_of_dominated
    · filter_upwards [hnear] with x hx
      exact (Perron.isIntegrable hx.1 (by linarith) (by linarith)).aestronglyMeasurable
    · filter_upwards [hnear] with x hx
      filter_upwards with t
      have hs : 1/2 ≤ ((σ:ℂ)+(t:ℂ)*I).re := by simp; linarith
      have hd := rieszDenominator_inv_bound hs
      have hb : x^σ ≤ (2:ℝ)^σ := Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
      change ‖(x:ℂ)^((σ:ℂ)+(t:ℂ)*I) /
        (((σ:ℂ)+(t:ℂ)*I)*((σ:ℂ)+(t:ℂ)*I+1))‖ ≤ _
      rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero] at *
      have hd' : 1/(‖(σ:ℂ)+(t:ℂ)*I‖*‖(σ:ℂ)+(t:ℂ)*I+1‖) ≤ 5/(1+t^2) := by
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          zero_add,add_zero] using hd
      calc
        _ = x^σ*(1/(‖(σ:ℂ)+(t:ℂ)*I‖*‖(σ:ℂ)+(t:ℂ)*I+1‖)) := by ring
        _ ≤ (2:ℝ)^σ*(5/(1+t^2)) :=
          mul_le_mul hb hd' (by positivity) (by positivity)
        _ = B t := by dsimp [B]; ring
    · exact hi
    · filter_upwards with t
      unfold Perron.f
      apply ContinuousAt.div_const
      exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (by simpa only [ofReal_one] using one_mem_slitPlane)
  simpa only [VerticalIntegral',VerticalIntegral,smul_eq_mul,mul_assoc] using
    hc.const_mul ((1/(2*(Real.pi:ℂ)*I))*I)
theorem perron_formula_one {σ : ℝ} (hσ : 1 < σ) :
    VerticalIntegral' (Perron.f 1) σ = 0 := by
  have hcont := (perron_integral_continuousAt_one hσ).continuousWithinAt (s := Ioi (1:ℝ))
  have hright : (fun x : ℝ => VerticalIntegral' (Perron.f x) σ) =ᶠ[𝓝[>] 1]
      (fun x => 1-1/(x:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Perron.formulaGtOne hx (by linarith)
  have hlim : Tendsto (fun x : ℝ => (1:ℂ)-1/(x:ℂ)) (𝓝[>] 1) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => (1:ℂ)-1/(x:ℂ)) 1 := by
      apply ContinuousAt.sub continuousAt_const
      exact continuousAt_const.div Complex.continuous_ofReal.continuousAt (by norm_num)
    simpa only [ofReal_one,div_one,sub_self] using h.continuousWithinAt.tendsto (s := Ioi (1:ℝ))
  exact tendsto_nhds_unique hcont (hlim.congr' hright.symm)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex MeasureTheory
theorem squarefree_perron_term_value_all (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) :
    VerticalIntegral' (fun s =>
      LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ =
      if (n:ℝ) < x then (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0 := by
  by_cases hxn : x ≠ (n:ℝ)
  · exact squarefree_perron_term_value z hx hσ n hxn
  have hxn : x = (n:ℝ) := not_ne_iff.mp hxn
  have hn : n ≠ 0 := by intro hn; simp [hn] at hxn; linarith
  have he : (fun s => LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) =
      (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) :=
    funext (squarefree_perron_term z hx hn)
  have hc : VerticalIntegral' (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (squarefreeWeight z n:ℂ)*VerticalIntegral' (Perron.f (x/(n:ℝ))) σ := by
    simp only [VerticalIntegral',VerticalIntegral,integral_const_mul,smul_eq_mul]
    ring
  rw [he,hc,show x/(n:ℝ) = 1 by rw [←hxn]; exact div_self hx.ne',perron_formula_one hσ]
  simp only [mul_zero,hxn,lt_self_iff_false,ite_false]
theorem squarefree_perron_riesz_all {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      squarefreeRieszSum z x := by
  rw [squarefree_perron_interchange hz hz1 hx hσ]
  simp_rw [squarefree_perron_term_value_all z hx hσ]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnle : n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnle
    rcases hnreal.lt_or_eq with hlt | heq
    · exact if_pos hlt
    · rw [heq,if_neg (lt_irrefl x)]
      have heqc : (n:ℂ) = (x:ℂ) := by exact_mod_cast heq
      rw [heqc,div_self (by exact_mod_cast hx.ne'),sub_self,mul_zero]
  · intro n hn
    have hnle : ¬ n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : ¬ (n:ℝ) ≤ x := by simpa only [Nat.le_floor_iff hx.le] using hnle
    exact if_neg (not_lt_of_ge (le_of_lt (lt_of_not_ge hnreal)))
theorem squarefreeNormalizedPerron_riesz_all {z L c : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : 0 < c) :
    (Real.exp L:ℂ)*VerticalIntegral' (squarefreeNormalizedPerron z L) c =
      squarefreeRieszSum z (Real.exp L) := by
  have hp := squarefree_perron_riesz_all hz hz1 (Real.exp_pos L)
    (show 1 < 1+c by linarith)
  rw [←hp]
  simp only [VerticalIntegral',VerticalIntegral,smul_eq_mul]
  have heq : (fun t : ℝ => (Real.exp L:ℂ)*squarefreeNormalizedPerron z L ((c:ℂ)+(t:ℂ)*I)) =
      (fun t : ℝ => LSeries (fun n => (squarefreeWeight z n:ℂ)) (((1+c:ℝ):ℂ)+(t:ℂ)*I) *
        Perron.f (Real.exp L) (((1+c:ℝ):ℂ)+(t:ℂ)*I)) := by
    funext t
    rw [squarefreeNormalizedPerron_eq]
    congr 2 <;> push_cast <;> ring
  rw [←heq,integral_const_mul]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter Asymptotics Finset
open scoped Topology
theorem squarefreeRieszSum_normalized_perron {z L : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hL : 0 < L) :
    (squarefreeRieszSum z (Real.exp L)).re / Real.exp L =
      (VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re := by
  have h := congrArg Complex.re (squarefreeNormalizedPerron_riesz_all (L := L) hz hz1 (one_div_pos.mpr hL))
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  exact (div_eq_iff (Real.exp_pos L).ne').mpr (by nlinarith)
theorem squarefreeRieszSum_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z/2 ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun x : ℝ => (squarefreeRieszSum z x).re -
        x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)) =O[atTop]
        (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨c,hc,hc0,hperron⟩ := squarefreeRiesz_perron_expansion hz hz1
  refine ⟨c,hc,hc0,fun H => ?_⟩
  have h := (isBigO_refl (fun L : ℝ => Real.exp L) atTop).mul (hperron H)
  have hexp : (fun L : ℝ => (squarefreeRieszSum z (Real.exp L)).re -
      Real.exp L*∑ j ∈ range (H+1), c j*L^(z-1-j)) =O[atTop]
      (fun L => Real.exp L*L^(z-2-H)) := by
    apply h.congr'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      have he := squarefreeRieszSum_normalized_perron hz.le hz1.le hL
      change Real.exp L*((VerticalIntegral' (squarefreeNormalizedPerron z L) (1/L)).re -
        ∑ j ∈ range (H+1), c j*L^(z-1-j)) = _
      rw [←he]
      field_simp
    · rfl
  have hlog := hexp.comp_tendsto Real.tendsto_log_atTop
  apply hlog.congr'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,Real.exp_log hx]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,Real.exp_log hx]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset
theorem hinge_difference_bounds {a x y t : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) :
    (y-x)*(if t ≤ x then a else 0) ≤ a*(max (y-t) 0-max (x-t) 0) ∧
    a*(max (y-t) 0-max (x-t) 0) ≤ (y-x)*(if t ≤ y then a else 0) := by
  by_cases htx : t ≤ x
  · have hty : t ≤ y := htx.trans hxy
    rw [if_pos htx,if_pos hty,max_eq_left (by linarith : 0 ≤ y-t),
      max_eq_left (by linarith : 0 ≤ x-t)]
    constructor <;> nlinarith
  · by_cases hty : t ≤ y
    · rw [if_neg htx,if_pos hty,max_eq_left (by linarith : 0 ≤ y-t),
        max_eq_right (by linarith : x-t ≤ 0)]
      constructor <;> nlinarith
    · rw [if_neg htx,if_neg hty,max_eq_right (by linarith : y-t ≤ 0),
        max_eq_right (by linarith : x-t ≤ 0)]
      simp
theorem finite_riesz_difference_bounds {ι : Type*} (s : Finset ι) (a t : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {x y : ℝ} (hxy : x ≤ y) :
    (y-x)*(∑ i ∈ s, if t i ≤ x then a i else 0) ≤
        (∑ i ∈ s, a i*max (y-t i) 0) - (∑ i ∈ s, a i*max (x-t i) 0) ∧
    (∑ i ∈ s, a i*max (y-t i) 0) - (∑ i ∈ s, a i*max (x-t i) 0) ≤
        (y-x)*(∑ i ∈ s, if t i ≤ y then a i else 0) := by
  rw [←sum_sub_distrib,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    simpa only [mul_sub] using (hinge_difference_bounds (ha i hi) hxy (t := t i)).1
  · apply sum_le_sum
    intro i hi
    simpa only [mul_sub] using (hinge_difference_bounds (ha i hi) hxy (t := t i)).2
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Finset
noncomputable def squarefreeRieszPrimitive (z x : ℝ) : ℝ :=
  x*(squarefreeRieszSum z x).re
theorem squarefreeRieszSum_re (z x : ℝ) :
    (squarefreeRieszSum z x).re =
      ∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n*(1-(n:ℝ)/x) := by
  have h : squarefreeRieszSum z x =
      ((∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n*(1-(n:ℝ)/x) : ℝ):ℂ) := by
    unfold squarefreeRieszSum
    push_cast
    rfl
  rw [h,ofReal_re]
theorem squarefreeRieszPrimitive_eq_sum {x : ℝ} (z : ℝ) (hx : 0 < x) :
    squarefreeRieszPrimitive z x =
      ∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n*max (x-(n:ℝ)) 0 := by
  rw [squarefreeRieszPrimitive,squarefreeRieszSum_re,mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnle : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (by
    simpa only [mem_range,Nat.lt_succ_iff] using hn)
  rw [max_eq_left (sub_nonneg.mpr hnle)]
  field_simp
theorem squarefreeRieszPrimitive_eq_sum_to {x : ℝ} {N : ℕ} (z : ℝ) (hx : 0 < x)
    (hN : ⌊x⌋₊+1 ≤ N) :
    squarefreeRieszPrimitive z x =
      ∑ n ∈ range N, squarefreeWeight z n*max (x-(n:ℝ)) 0 := by
  rw [squarefreeRieszPrimitive_eq_sum z hx]
  apply sum_subset (range_mono hN)
  intro n _ hn
  have hnot : ¬ (n:ℝ) ≤ x := by
    intro h
    apply hn
    simpa only [mem_range,Nat.lt_succ_iff] using (Nat.le_floor_iff hx.le).mpr h
  rw [max_eq_right (by linarith : x-(n:ℝ) ≤ 0),mul_zero]
theorem squarefreeSummatory_eq_sum_range (z x : ℝ) :
    squarefreeSummatory z x = ∑ n ∈ range (⌊x⌋₊+1), squarefreeWeight z n := by
  rw [Nat.range_succ_eq_Icc_zero,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊)]
  simp [squarefreeSummatory]
theorem squarefreeSummatory_eq_sum_to {x : ℝ} {N : ℕ} (z : ℝ) (hx : 0 ≤ x)
    (hN : ⌊x⌋₊+1 ≤ N) :
    squarefreeSummatory z x =
      ∑ n ∈ range N, if (n:ℝ) ≤ x then squarefreeWeight z n else 0 := by
  rw [squarefreeSummatory_eq_sum_range]
  calc
    _ = ∑ n ∈ range (⌊x⌋₊+1), if (n:ℝ) ≤ x then squarefreeWeight z n else 0 := by
      apply sum_congr rfl
      intro n hn
      exact (if_pos ((Nat.le_floor_iff hx).mp (by
        simpa only [mem_range,Nat.lt_succ_iff] using hn))).symm
    _ = _ := by
      apply sum_subset (range_mono hN)
      intro n _ hn
      apply if_neg
      intro h
      apply hn
      simpa only [mem_range,Nat.lt_succ_iff] using (Nat.le_floor_iff hx).mpr h
theorem squarefreeRieszPrimitive_difference {z x y : ℝ} (hz : 0 ≤ z)
    (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)*squarefreeSummatory z x ≤ squarefreeRieszPrimitive z y-squarefreeRieszPrimitive z x ∧
    squarefreeRieszPrimitive z y-squarefreeRieszPrimitive z x ≤ (y-x)*squarefreeSummatory z y := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : ⌊x⌋₊+1 ≤ ⌊y⌋₊+1 := Nat.add_le_add_right (Nat.floor_mono hxy) _
  rw [squarefreeRieszPrimitive_eq_sum_to z hx hN,
    squarefreeRieszPrimitive_eq_sum_to z hy le_rfl,
    squarefreeSummatory_eq_sum_to z hx.le hN,
    squarefreeSummatory_eq_sum_to z hy.le le_rfl]
  apply finite_riesz_difference_bounds (hxy := hxy)
  intro n _
  simp only [squarefreeWeight,ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
noncomputable def logRieszMonomial (β x : ℝ) : ℝ := x^2*(Real.log x)^β
noncomputable def logRieszDerivative (β x : ℝ) : ℝ :=
  x*(2*(Real.log x)^β+β*(Real.log x)^(β-1))
noncomputable def logRieszSecondDerivative (β x : ℝ) : ℝ :=
  2*(Real.log x)^β+3*β*(Real.log x)^(β-1)+β*(β-1)*(Real.log x)^(β-2)
theorem hasDerivAt_log_rpow (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y)^β) ((1/x)*β*(Real.log x)^(β-1)) x := by
  simpa only [one_div] using
    (Real.hasDerivAt_log (by linarith : x ≠ 0)).rpow_const (p := β)
      (Or.inl (Real.log_pos hx).ne')
theorem hasDerivAt_logRieszMonomial (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logRieszMonomial β) (logRieszDerivative β x) x := by
  have h := ((hasDerivAt_id x).pow 2).mul (hasDerivAt_log_rpow β hx)
  have hf : (id ^ 2 * fun y => Real.log y ^ β) = logRieszMonomial β := by
    funext y; simp [logRieszMonomial]
  rw [hf] at h
  refine h.congr_deriv ?_
  dsimp [logRieszDerivative, id]
  have hx0 : x ≠ 0 := by linarith
  field_simp [hx0]
theorem hasDerivAt_logRieszDerivative (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logRieszDerivative β) (logRieszSecondDerivative β x) x := by
  have h := (hasDerivAt_id x).mul
    (((hasDerivAt_log_rpow β hx).const_mul 2).add
      ((hasDerivAt_log_rpow (β-1) hx).const_mul β))
  have hf : (id * ((fun y => 2 * Real.log y ^ β) + fun y => β * Real.log y ^ (β - 1))) = logRieszDerivative β := by
    funext y; simp [logRieszDerivative]
  rw [hf] at h
  refine h.congr_deriv ?_
  dsimp [logRieszSecondDerivative, id]
  rw [show β-1-1 = β-2 by ring]
  have hx0 : x ≠ 0 := by linarith
  field_simp [hx0]
  ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
theorem log_near_scale {x t : ℝ} (hx : 0 < x) (hlog : 2 ≤ Real.log x)
    (ht : t ∈ Set.Icc (x/2) (2*x)) :
    Real.log x/2 ≤ Real.log t ∧ Real.log t ≤ 2*Real.log x := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : 0 < x/2) ht.1
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  constructor
  · have h := Real.log_le_log (by positivity : 0 < x/2) ht.1
    rw [Real.log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith
  · have h := Real.log_le_log ht0 ht.2
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne'] at h
    linarith
theorem rpow_comparable {u v β : ℝ} (hv : 0 < v)
    (hu : v/2 ≤ u ∧ u ≤ 2*v) :
    u^β ≤ (2:ℝ)^(|β|)*v^β := by
  by_cases hβ : 0 ≤ β
  · calc
      _ ≤ (2*v)^β := Real.rpow_le_rpow (by linarith) hu.2 hβ
      _ = _ := by rw [Real.mul_rpow (by norm_num) hv.le,abs_of_nonneg hβ]
  · have hβ' : β < 0 := lt_of_not_ge hβ
    calc
      _ ≤ (v/2)^β := Real.rpow_le_rpow_of_nonpos (by positivity) hu.1 hβ'.le
      _ = _ := by
        rw [Real.div_rpow hv.le (by norm_num),abs_of_neg hβ',Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        ring
theorem log_rpow_near_scale (β : ℝ) {x t : ℝ} (hx : 0 < x) (hlog : 2 ≤ Real.log x)
    (ht : t ∈ Set.Icc (x/2) (2*x)) :
    (Real.log t)^β ≤ (2:ℝ)^(|β|)*(Real.log x)^β :=
  rpow_comparable (by linarith) (log_near_scale hx hlog ht)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
theorem log_rpow_near_scale_below {β γ x t : ℝ} (hβ : β ≤ γ)
    (hx : 0 < x) (hlog : 2 ≤ Real.log x) (ht : t ∈ Set.Icc (x/2) (2*x)) :
    (Real.log t)^β ≤ (2:ℝ)^(|β|)*(Real.log x)^γ := by
  exact (log_rpow_near_scale β hx hlog ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ)
      (Real.rpow_nonneg (by norm_num) _))
theorem logRieszMonomial_bound (β : ℝ) {x t : ℝ} (hx : 0 < x)
    (hlog : 2 ≤ Real.log x) (ht : t ∈ Set.Icc (x/2) (2*x)) :
    |logRieszMonomial β t| ≤ (4*(2:ℝ)^(|β|))*x^2*(Real.log x)^β := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : 0 < x/2) ht.1
  have hlogt : 0 < Real.log t := by have := (log_near_scale hx hlog ht).1; linarith
  have hpow : t^2 ≤ 4*x^2 := by nlinarith [ht.2]
  rw [logRieszMonomial,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4*x^2)*((2:ℝ)^(|β|)*(Real.log x)^β) :=
      mul_le_mul hpow (log_rpow_near_scale β hx hlog ht)
        (Real.rpow_nonneg hlogt.le _) (by positivity)
    _ = _ := by ring
theorem logRieszSecondDerivative_bound (β : ℝ) {x t : ℝ} (hx : 0 < x)
    (hlog : 2 ≤ Real.log x) (ht : t ∈ Set.Icc (x/2) (2*x)) :
    |logRieszSecondDerivative β t| ≤
      (2*(2:ℝ)^(|β|)+3*|β| *(2:ℝ)^(|β-1|)+|β*(β-1)| *(2:ℝ)^(|β-2|))*(Real.log x)^β := by
  have hlogt : 0 < Real.log t := by have := (log_near_scale hx hlog ht).1; linarith
  have h0 := log_rpow_near_scale_below (le_refl β) hx hlog ht
  have h1 := log_rpow_near_scale_below (show β-1 ≤ β by linarith) hx hlog ht
  have h2 := log_rpow_near_scale_below (show β-2 ≤ β by linarith) hx hlog ht
  calc
    _ ≤ 2*(Real.log t)^β+3*|β| *(Real.log t)^(β-1)+|β*(β-1)| *(Real.log t)^(β-2) := by
      unfold logRieszSecondDerivative
      calc
        _ ≤ |2*(Real.log t)^β+3*β*(Real.log t)^(β-1)|+
            |β*(β-1)*(Real.log t)^(β-2)| := abs_add_le _ _
        _ ≤ |2*(Real.log t)^β|+|3*β*(Real.log t)^(β-1)|+
            |β*(β-1)*(Real.log t)^(β-2)| := by
          linarith [abs_add_le (2*(Real.log t)^β) (3*β*(Real.log t)^(β-1))]
        _ = _ := by
          simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg hlogt.le _)]
          norm_num
    _ ≤ 2*((2:ℝ)^(|β|)*(Real.log x)^β)+
        3*|β| *((2:ℝ)^(|β-1|)*(Real.log x)^β)+
        |β*(β-1)| *((2:ℝ)^(|β-2|)*(Real.log x)^β) := by gcongr
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset
noncomputable def rieszLogPolynomial (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K+1), b j*logRieszMonomial (z-1-j) x
noncomputable def rieszLogDerivative (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K+1), b j*logRieszDerivative (z-1-j) x
noncomputable def rieszLogSecondDerivative (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (K+1), b j*logRieszSecondDerivative (z-1-j) x
theorem hasDerivAt_rieszLogPolynomial (b : ℕ → ℝ) (z : ℝ) (K : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (rieszLogPolynomial b z K) (rieszLogDerivative b z K x) x := by
  exact HasDerivAt.fun_sum (fun (j : ℕ) (_ : j ∈ range (K+1)) =>
    (hasDerivAt_logRieszMonomial (z-1-j) hx).const_mul (b j))
theorem hasDerivAt_rieszLogDerivative (b : ℕ → ℝ) (z : ℝ) (K : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (rieszLogDerivative b z K) (rieszLogSecondDerivative b z K x) x := by
  exact HasDerivAt.fun_sum (fun (j : ℕ) (_ : j ∈ range (K+1)) =>
    (hasDerivAt_logRieszDerivative (z-1-j) hx).const_mul (b j))
theorem rieszLogSecondDerivative_uniform_bound (b : ℕ → ℝ) (z : ℝ) (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t : ℝ, 0 < x → 2 ≤ Real.log x → t ∈ Set.Icc (x/2) (2*x) →
      |rieszLogSecondDerivative b z K t| ≤ M*(Real.log x)^(z-1) := by
  let C : ℝ → ℝ := fun β =>
    2*(2:ℝ)^(|β|)+3*|β| *(2:ℝ)^(|β-1|)+|β*(β-1)| *(2:ℝ)^(|β-2|)
  refine ⟨∑ j ∈ range (K+1), |b j| *C (z-1-j),sum_nonneg (fun j _ => by dsimp [C]; positivity),?_⟩
  intro x t hx hlog ht
  unfold rieszLogSecondDerivative
  calc
    _ ≤ ∑ j ∈ range (K+1), |b j*logRieszSecondDerivative (z-1-j) t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (K+1), (|b j| *C (z-1-j))*(Real.log x)^(z-1) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have hc : 0 ≤ C (z-1-j) := by dsimp [C]; positivity
      calc
        _ ≤ |b j| *(C (z-1-j)*(Real.log x)^(z-1-j)) :=
          mul_le_mul_of_nonneg_left (logRieszSecondDerivative_bound (z-1-j) hx hlog ht) (abs_nonneg _)
        _ ≤ |b j| *(C (z-1-j)*(Real.log x)^(z-1)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hc
          exact Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
        _ = _ := by ring
    _ = _ := by rw [sum_mul]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics Finset
open scoped Topology
theorem rieszLogPolynomial_eq (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) :
    rieszLogPolynomial b z K x = x^2*∑ j ∈ range (K+1), b j*(Real.log x)^(z-1-j) := by
  rw [rieszLogPolynomial,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold logRieszMonomial
  ring
theorem squarefreeRieszPrimitive_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ b : ℕ → ℝ, b 0 = squarefreeLeadingConstant z/2 ∧ 0 < b 0 ∧
      ∀ K : ℕ, (fun x : ℝ => squarefreeRieszPrimitive z x-rieszLogPolynomial b z K x)
        =O[atTop] (fun x => x^2*(Real.log x)^(z-2-K)) := by
  obtain ⟨b,hb,hb0,h⟩ := squarefreeRieszSum_expansion hz hz1
  refine ⟨b,hb,hb0,fun K => ?_⟩
  have hk := (isBigO_refl (fun x : ℝ => x) atTop).mul (h K)
  apply hk.congr
  · intro x
    rw [squarefreeRieszPrimitive,rieszLogPolynomial_eq]
    ring
  · intro x
    ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem isBigO_uniform_log_square {F : ℝ → ℝ} {β : ℝ}
    (h : F =O[atTop] (fun x => x^2*(Real.log x)^β)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc (x/2) (2*x),
      |F t| ≤ C*x^2*(Real.log x)^β := by
  obtain ⟨C,hC,hbound⟩ := isBigO_iff'.mp h
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hbound
  refine ⟨C*(4*(2:ℝ)^(|β|)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2*x₀)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with x hx hlog t ht
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2*x₀ ≤ x := (le_max_right _ _).trans hx
  have ht₀ : x₀ ≤ t := by linarith [ht.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have hlogt : 0 < Real.log t := by
    have := (log_near_scale (by linarith : 0 < x) hlog ht).1
    linarith
  have hb := hx₀ t ht₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ t^2*(Real.log t)^β)] at hb
  calc
    _ ≤ C*(t^2*(Real.log t)^β) := hb
    _ ≤ C*((4*(2:ℝ)^(|β|))*x^2*(Real.log x)^β) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hg := logRieszMonomial_bound β (by linarith : 0 < x) hlog ht
      simpa only [logRieszMonomial,abs_of_nonneg (by positivity : 0 ≤ t^2*(Real.log t)^β)] using hg
    _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Set
theorem secant_error_of_second_derivative {f g g' : ℝ → ℝ} {a b x M : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Icc a b, |g' t| ≤ M) :
    |f b-f a-g x*(b-a)| ≤ M*(b-a)^2 := by
  have hconv : Convex ℝ (Icc a b) := convex_Icc a b
  have hvar : ∀ t ∈ Icc a b, ‖g t-g x‖ ≤ M*(b-a) := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hg u hu).hasDerivWithinAt)
      (fun u hu => by simpa only [Real.norm_eq_abs] using hbound u hu) hconv hx ht
    have hdist : ‖t-x‖ ≤ b-a := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.2,ht.1],by linarith [hx.1,ht.2]⟩
    exact h.trans (mul_le_mul_of_nonneg_left hdist hM)
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun u => f u-g x*u) (g t-g x) t := by
    intro t ht
    convert (hf t ht).sub ((hasDerivAt_id t).const_mul (g x)) using 1 <;>
      first | rfl | simp only [mul_one]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hvar hconv
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have heq : (f b-g x*b)-(f a-g x*a) = f b-f a-g x*(b-a) := by ring
  rw [heq] at h
  nlinarith
theorem unsmooth_from_secants {F S : ℝ → ℝ} {A g x h E M : ℝ}
    (hh : 0 < h)
    (hminus : F x-F (x-h) ≤ h*A)
    (hplus : h*A ≤ F (x+h)-F x)
    (he₀ : |F x-S x| ≤ E)
    (heMinus : |F (x-h)-S (x-h)| ≤ E)
    (hePlus : |F (x+h)-S (x+h)| ≤ E)
    (hsMinus : |S x-S (x-h)-g*h| ≤ M*h^2)
    (hsPlus : |S (x+h)-S x-g*h| ≤ M*h^2) :
    |A-g| ≤ M*h+2*E/h := by
  have e₀ := abs_le.mp he₀
  have eMinus := abs_le.mp heMinus
  have ePlus := abs_le.mp hePlus
  have sMinus := abs_le.mp hsMinus
  have sPlus := abs_le.mp hsPlus
  have hhi : h*(A-g) ≤ M*h^2+2*E := by linarith [e₀.1,ePlus.2,sPlus.2]
  have hlo : -(M*h^2+2*E) ≤ h*(A-g) := by linarith [e₀.2,eMinus.1,sMinus.1]
  have heq : h*(M*h+2*E/h) = M*h^2+2*E := by field_simp
  rw [←heq] at hhi hlo
  apply abs_le.mpr
  constructor <;> nlinarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
theorem unsmoothing_power_bound {x l B β γ μ C M : ℝ}
    (hx : 0 < x) (hl : 1 ≤ l) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hβ : β+B ≤ μ) (hγ : γ-B ≤ μ) :
    (M*l^γ)*(x/l^B)+2*(C*x^2*l^β)/(x/l^B) ≤ (M+2*C)*x*l^μ := by
  have hl0 : 0 < l := by linarith
  have hpow : 0 < l^B := Real.rpow_pos_of_pos hl0 B
  have hfirst : (M*l^γ)*(x/l^B) = M*x*l^(γ-B) := by
    rw [Real.rpow_sub hl0]
    ring
  have hsecond : 2*(C*x^2*l^β)/(x/l^B) = 2*C*x*l^(β+B) := by
    rw [Real.rpow_add hl0]
    field_simp
  rw [hfirst,hsecond]
  have hb := Real.rpow_le_rpow_of_exponent_le hl hβ
  have hg := Real.rpow_le_rpow_of_exponent_le hl hγ
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*C*x by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ M*x by positivity)]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics Set
open scoped Topology
theorem squarefreeSummatory_derivative_approx {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ b : ℕ → ℝ, b 0 = squarefreeLeadingConstant z/2 ∧ 0 < b 0 ∧
      ∀ H : ℕ, (fun x : ℝ => squarefreeSummatory z x-
        rieszLogDerivative b z (2*H+2) x) =O[atTop]
          (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨b,hb,hb0,hF⟩ := squarefreeRieszPrimitive_expansion hz hz1
  refine ⟨b,hb,hb0,fun H => ?_⟩
  let K := 2*H+2
  obtain ⟨C,hC,herr⟩ := isBigO_uniform_log_square (hF K)
  obtain ⟨M,hM,hsecond⟩ := rieszLogSecondDerivative_uniform_bound b z K
  apply IsBigO.of_bound (M+2*C)
  filter_upwards [herr,eventually_gt_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with x he hx4 hlog
  have hx : 0 < x := by linarith
  have hl : 0 < Real.log x := by linarith
  let B : ℝ := (H:ℝ)+2
  let h : ℝ := x/(Real.log x)^B
  have hB : 1 ≤ B := by dsimp [B]; have := Nat.cast_nonneg (α := ℝ) H; linarith
  have hpow : 2 ≤ (Real.log x)^B := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hB
    rw [Real.rpow_one] at hp
    exact hlog.trans hp
  have hh : 0 < h := by dsimp [h]; positivity
  have hhx : h ≤ x/2 := div_le_div_of_nonneg_left hx.le (by norm_num) hpow
  have hxminus : 0 < x-h := by linarith
  have hbetween (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) : t ∈ Icc (x/2) (2*x) := by
    constructor <;> linarith [ht.1,ht.2]
  have hfirst (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) :
      HasDerivAt (rieszLogPolynomial b z K) (rieszLogDerivative b z K t) t :=
    hasDerivAt_rieszLogPolynomial b z K (by linarith [ht.1])
  have hsecond' (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) :
      HasDerivAt (rieszLogDerivative b z K) (rieszLogSecondDerivative b z K t) t :=
    hasDerivAt_rieszLogDerivative b z K (by linarith [ht.1])
  have hbound (t : ℝ) (ht : t ∈ Icc (x-h) (x+h)) :
      |rieszLogSecondDerivative b z K t| ≤ M*(Real.log x)^(z-1) :=
    hsecond x t hx hlog (hbetween t ht)
  have hsMinus := secant_error_of_second_derivative
    (a := x-h) (b := x) (x := x) (M := M*(Real.log x)^(z-1))
    (by linarith) ⟨by linarith,le_rfl⟩ (by positivity)
    (fun t ht => hfirst t ⟨ht.1,by linarith [ht.2]⟩)
    (fun t ht => hsecond' t ⟨ht.1,by linarith [ht.2]⟩)
    (fun t ht => hbound t ⟨ht.1,by linarith [ht.2]⟩)
  have hsPlus := secant_error_of_second_derivative
    (a := x) (b := x+h) (x := x) (M := M*(Real.log x)^(z-1))
    (by linarith) ⟨le_rfl,by linarith⟩ (by positivity)
    (fun t ht => hfirst t ⟨by linarith [ht.1],ht.2⟩)
    (fun t ht => hsecond' t ⟨by linarith [ht.1],ht.2⟩)
    (fun t ht => hbound t ⟨by linarith [ht.1],ht.2⟩)
  rw [show x-(x-h) = h by ring] at hsMinus
  rw [show x+h-x = h by ring] at hsPlus
  have hdMinus := (squarefreeRieszPrimitive_difference hz.le hxminus (by linarith : x-h ≤ x)).2
  have hdPlus := (squarefreeRieszPrimitive_difference hz.le hx (by linarith : x ≤ x+h)).1
  rw [show x-(x-h) = h by ring] at hdMinus
  rw [show x+h-x = h by ring] at hdPlus
  have hu := unsmooth_from_secants hh hdMinus hdPlus
    (he x ⟨by linarith,by linarith⟩)
    (he (x-h) (hbetween _ ⟨le_rfl,by linarith⟩))
    (he (x+h) (hbetween _ ⟨by linarith,le_rfl⟩)) hsMinus hsPlus
  have hbalance := unsmoothing_power_bound (l := Real.log x) (β := z-2-(K:ℝ)) (γ := z-1)
    (μ := z-2-H) (B := B) hx (by linarith) hC hM
    (by dsimp [K,B]; push_cast; linarith) (by dsimp [B]; linarith)
  have hfinal := hu.trans hbalance
  have hr : 0 ≤ x*(Real.log x)^(z-2-H) := by positivity
  simpa only [Real.norm_eq_abs,abs_of_nonneg hr,K,mul_assoc] using hfinal
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset
noncomputable def rieszUnsmoothCoefficients (b : ℕ → ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => 2*b 0
  | j+1 => 2*b (j+1)+(z-1-j)*b j
theorem rieszLogDerivative_eq (b : ℕ → ℝ) (z : ℝ) (K : ℕ) (x : ℝ) :
    rieszLogDerivative b z K x =
      x*((∑ j ∈ range (K+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) +
        (z-1-K)*b K*(Real.log x)^(z-1-K-1)) := by
  induction K with
  | zero =>
    simp only [rieszLogDerivative,zero_add,sum_range_one,rieszUnsmoothCoefficients,
      Nat.cast_zero,sub_zero,logRieszDerivative]
    ring
  | succ K ih =>
    have hstep : rieszLogDerivative b z (K+1) x = rieszLogDerivative b z K x +
        b (K+1)*logRieszDerivative (z-1-(K+1:ℕ)) x := by
      unfold rieszLogDerivative
      rw [sum_range_succ]
    have hsum : (∑ j ∈ range (K+1+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) =
        (∑ j ∈ range (K+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) +
          rieszUnsmoothCoefficients b z (K+1)*(Real.log x)^(z-1-(K+1:ℕ)) := sum_range_succ _ _
    change rieszLogDerivative b z (K+1) x = _
    rw [hstep,ih,hsum]
    simp only [rieszUnsmoothCoefficients,logRieszDerivative,Nat.cast_add,Nat.cast_one]
    rw [show z-1-((K:ℝ)+1) = z-1-K-1 by ring]
    ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Filter Asymptotics
open scoped Topology
theorem rieszLogDerivative_truncation_bound (b : ℕ → ℝ) (z : ℝ) (H K : ℕ) (hHK : H ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → 1 ≤ Real.log x →
      |rieszLogDerivative b z K x -
        x*∑ j ∈ range (H+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)| ≤
      C*x*(Real.log x)^(z-2-H) := by
  let c := rieszUnsmoothCoefficients b z
  let E := (z-1-(K:ℝ))*b K
  refine ⟨(∑ j ∈ Ico (H+1) (K+1), |c j|)+|E|,by positivity,?_⟩
  intro x hx hlog
  have hlog0 : 0 < Real.log x := by linarith
  have hsum : (∑ j ∈ range (K+1), c j*(Real.log x)^(z-1-j)) =
      (∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)) +
      ∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j) :=
    (sum_range_add_sum_Ico _ (Nat.add_le_add_right hHK 1)).symm
  rw [rieszLogDerivative_eq]
  change |x*((∑ j ∈ range (K+1), c j*(Real.log x)^(z-1-j))+
    E*(Real.log x)^(z-1-K-1)) - x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)| ≤ _
  rw [hsum]
  have heq : x*((∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j))+
      (∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j))+E*(Real.log x)^(z-1-K-1)) -
      x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j) =
      x*((∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j))+E*(Real.log x)^(z-1-K-1)) := by ring
  rw [heq,abs_mul,abs_of_pos hx]
  have hterms : |∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j)| ≤
      (∑ j ∈ Ico (H+1) (K+1), |c j|)*(Real.log x)^(z-2-H) := by
    calc
      _ ≤ ∑ j ∈ Ico (H+1) (K+1), |c j*(Real.log x)^(z-1-j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Ico (H+1) (K+1), |c j| *(Real.log x)^(z-2-H) := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hlog0.le _)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have hj' : (H:ℝ)+1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
        linarith
      _ = _ := (sum_mul ..).symm
  have hedge : |E*(Real.log x)^(z-1-K-1)| ≤ |E| *(Real.log x)^(z-2-H) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hlog0.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have hHK' : (H:ℝ) ≤ K := by exact_mod_cast hHK
    linarith
  calc
    _ ≤ x*(|∑ j ∈ Ico (H+1) (K+1), c j*(Real.log x)^(z-1-j)|+
        |E*(Real.log x)^(z-1-K-1)|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le
    _ ≤ x*((∑ j ∈ Ico (H+1) (K+1), |c j|)*(Real.log x)^(z-2-H)+
        |E| *(Real.log x)^(z-2-H)) := mul_le_mul_of_nonneg_left (add_le_add hterms hedge) hx.le
    _ = _ := by ring
theorem rieszLogDerivative_truncation (b : ℕ → ℝ) (z : ℝ) (H K : ℕ) (hHK : H ≤ K) :
    (fun x : ℝ => rieszLogDerivative b z K x -
      x*∑ j ∈ range (H+1), rieszUnsmoothCoefficients b z j*(Real.log x)^(z-1-j)) =O[atTop]
      (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨C,_,hb⟩ := rieszLogDerivative_truncation_bound b z H K hHK
  apply IsBigO.of_bound C
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx hlog
  have hp : 0 ≤ x*(Real.log x)^(z-2-H) := by positivity
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp,mul_assoc] using hb x hx hlog
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics Set Finset
open scoped Topology
theorem squarefreeSummatory_abs_le {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hx : 0 ≤ x) :
    |squarefreeSummatory z x| ≤ x := by
  unfold squarefreeSummatory
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, |squarefreeWeight z n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, (1:ℝ) := sum_le_sum (fun n _ => squarefreeWeight_abs_le_one hz hz1 n)
    _ = (⌊x⌋₊:ℝ) := by simp
    _ ≤ x := Nat.floor_le hx
theorem log_error_all_cutoffs {A P : ℝ → ℝ} {μ : ℝ}
    (hA : ∀ x : ℝ, 3 ≤ x → |A x| ≤ x)
    (hP : ∀ x : ℝ, 3 ≤ x → ContinuousAt P x)
    (he : (fun x : ℝ => A x-x*P x) =O[atTop] (fun x => x*(Real.log x)^μ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
      |A x-x*P x| ≤ C*x*(Real.log x)^μ := by
  obtain ⟨B,hB,hbound⟩ := isBigO_iff'.mp he
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hbound
  let Y := max 3 x₀
  let G : ℝ → ℝ := fun x => (1+|P x|)/(Real.log x)^μ
  have hG : ContinuousOn G (Icc 3 Y) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hl : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.add (hP x hx.1).abs).div
      ((Real.continuousAt_log hxpos.ne').rpow_const (Or.inl hl.ne'))
      (Real.rpow_pos_of_pos hl μ).ne'
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  refine ⟨B+|D|+1,by positivity,?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : 0 < (Real.log x)^μ := Real.rpow_pos_of_pos hl μ
  by_cases hxx : x₀ ≤ x
  · have h := hx₀ x hxx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mul_pos hxpos hp)] at h
    calc
      _ ≤ B*(x*(Real.log x)^μ) := h
      _ ≤ (B+|D|+1)*(x*(Real.log x)^μ) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) (mul_pos hxpos hp).le
      _ = _ := by ring
  · have hxY : x ≤ Y := (le_of_not_ge hxx).trans (le_max_right _ _)
    have hg : G x ≤ D := by
      have h := hD x ⟨hx,hxY⟩
      exact (le_abs_self (G x)).trans (by simpa only [Real.norm_eq_abs] using h)
    have hg' : 1+|P x| ≤ D*(Real.log x)^μ := (div_le_iff₀ hp).mp hg
    have ha : |A x-x*P x| ≤ x*(1+|P x|) := by
      calc
        _ ≤ |A x|+|x*P x| := abs_sub _ _
        _ ≤ x+x*|P x| := by rw [abs_mul,abs_of_pos hxpos]; exact add_le_add (hA x hx) le_rfl
        _ = _ := by ring
    calc
      _ ≤ x*(1+|P x|) := ha
      _ ≤ x*(D*(Real.log x)^μ) := mul_le_mul_of_nonneg_left hg' hxpos.le
      _ = D*(x*(Real.log x)^μ) := by ring
      _ ≤ (B+|D|+1)*(x*(Real.log x)^μ) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (mul_pos hxpos hp).le
      _ = _ := by ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter Asymptotics Finset
open scoped Topology
theorem squarefreeSummatory_expansion {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, (fun x : ℝ => squarefreeSummatory z x-
        x*∑ j ∈ range (H+1), c j*(Real.log x)^(z-1-j)) =O[atTop]
          (fun x => x*(Real.log x)^(z-2-H)) := by
  obtain ⟨b,hb,hb0,h⟩ := squarefreeSummatory_derivative_approx hz hz1
  refine ⟨rieszUnsmoothCoefficients b z,?_,?_,fun H => ?_⟩
  · simp only [rieszUnsmoothCoefficients,hb]
    ring
  · change 0 < 2*b 0
    positivity
  · have hh := (h H).add (rieszLogDerivative_truncation b z H (2*H+2) (by omega))
    apply hh.congr_left
    intro x
    ring
theorem squarefreeSelbergDelangeInput : PublishedInputs.SquarefreeSelbergDelangeInput := by
  intro z hz
  have hz0 : 0 < z := by rcases hz with rfl | rfl <;> norm_num
  have hz1 : z < 1 := by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨c,hc,hc0,h⟩ := squarefreeSummatory_expansion hz0 hz1
  refine ⟨c,hc,hc0,fun H => ?_⟩
  apply log_error_all_cutoffs
    (fun x hx => squarefreeSummatory_abs_le hz0.le hz1.le (by linarith : 0 ≤ x))
    _ (h H)
  intro x hx
  exact (HasDerivAt.fun_sum (u := range (H+1)) (fun (j : ℕ) _ =>
    (hasDerivAt_log_rpow (z-1-j) (by linarith : 1 < x)).const_mul (c j))).continuousAt
end JointDickman
end OAI
end

end

theorem OMA.solution : OMA.R_erdos_371_R1_H2_R2_H2_R1.H1 :=
  OAI.JointDickman.squarefreeSelbergDelangeInput
