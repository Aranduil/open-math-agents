import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。
Perron 公式和 zeta 函数估计采用 PrimeNumberTheoremAnd 的 Lean 移植，
参考 Plasma AI 的 Erdős 420 和 Erdős 520 证明。
-/
/-
PrimeNumberTheoremAnd,Apache License 2.0
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
沿用 Plasma AI 的版本，移除无关模块，显式传递无零区假设。
-/

section
/-
Copyright (c) 2024 Lawrence Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:Lawrence Wu
-/

open Filter

open Topology

namespace Asymptotics

variable {α ι E F:Type*} {s:Set ι}

section Basic

variable [Norm E] [Norm F] {f:ι × α → E} {g:α → F} {l:Filter α}

/-- If f=O(g) uniformly on `s`,then f_i=O(g) for any i.` -/
theorem zeD (h:f =O[𝓟 s ×ˢ l] (g ∘ Prod.snd)) {i:ι}
    (hi:i ∈ s):(fun x ↦ f (i,x)) =O[l] g:=by
  obtain ⟨C,hC⟩:=h.bound
  obtain ⟨t,htl,ht⟩:=hC.exists_mem
  obtain ⟨u,hu,v,hv,huv⟩:=Filter.mem_prod_iff.mp htl
  refine isBigO_iff.mpr ⟨C,Filter.eventually_iff_exists_mem.mpr ⟨v,hv,?_⟩⟩
  exact fun y hy ↦ ht _ <| huv ⟨hu hi,hy⟩

/-- If f = Ω(g) uniformly on `s`,then f_i = Ω(g) for any i.` -/
theorem zeE (h:(g ∘ Prod.snd) =O[𝓟 s ×ˢ l] f) {i:ι}
    (hi:i ∈ s):g =O[l] fun x ↦ f (i,x):=by
  obtain ⟨C,hC⟩:=h.bound
  obtain ⟨t,htl,ht⟩:=hC.exists_mem
  obtain ⟨u,hu,v,hv,huv⟩:=Filter.mem_prod_iff.mp htl
  refine isBigO_iff.mpr ⟨C,Filter.eventually_iff_exists_mem.mpr ⟨v,hv,?_⟩⟩
  exact fun y hy ↦ ht (i,y) <| huv ⟨hu hi,hy⟩

/-- If f = Θ(g) uniformly on `s`,then f_i = Θ(g) for any i.` -/
theorem zeH (h:f =Θ[𝓟 s ×ˢ l] (g ∘ Prod.snd)) {i:ι}
    (hi:i ∈ s):(fun x ↦ f (i,x)) =Θ[l] g:=
  ⟨zeD h.1 hi,zeE h.2 hi⟩

end Basic

section Order

variable [NormedAddCommGroup α] [LinearOrder α] [ProperSpace α] [NormedAddCommGroup F]

theorem zhd [NoMinOrder α] [ClosedIicTopology α] (c:F) (ly:Filter E) :
    (fun (_:α × E) ↦ c) =o[atBot ×ˢ ly] Prod.fst:=by
  refine ly.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.fst) =o[atBot ×ˢ ly] (id ∘ Prod.fst)
  rewrite [← isLittleO_map,map_fst_prod]
  exact isLittleO_const_left.2 (.inr (tendsto_norm_cocompact_atTop.mono_left atBot_le_cocompact))

theorem zeF [NoMinOrder α] [ClosedIicTopology α] (c:F) (lx:Filter E) :
    (fun (_:E × α) ↦ c) =o[lx ×ˢ atBot] Prod.snd:=by
  refine lx.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.snd) =o[lx ×ˢ atBot] (id ∘ Prod.snd)
  rewrite [← isLittleO_map,map_snd_prod]
  exact isLittleO_const_left.2 (.inr (tendsto_norm_cocompact_atTop.mono_left atBot_le_cocompact))

theorem zhe [NoMaxOrder α] [ClosedIciTopology α] (c:F) (ly:Filter E) :
    (fun (_:α × E) ↦ c) =o[atTop ×ˢ ly] Prod.fst:=by
  refine ly.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.fst) =o[atTop ×ˢ ly] (id ∘ Prod.fst)
  rewrite [← isLittleO_map,map_fst_prod]
  exact isLittleO_const_left.2 (.inr (tendsto_norm_cocompact_atTop.mono_left atTop_le_cocompact))

theorem zeG [NoMaxOrder α] [ClosedIciTopology α] (c:F) (lx:Filter E) :
    (fun (_:E × α) ↦ c) =o[lx ×ˢ atTop] Prod.snd:=by
  refine lx.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.snd) =o[lx ×ˢ atTop] (id ∘ Prod.snd)
  rewrite [← isLittleO_map,map_snd_prod]
  exact isLittleO_const_left.2 (.inr (tendsto_norm_cocompact_atTop.mono_left atTop_le_cocompact))

end Order

section ContinuousOn

variable [TopologicalSpace ι] {C:ι → E} {c:F}

section IsBigO

variable [SeminormedAddGroup E] [Norm F]

/-- A family of constant functions `f (i,x)=C i` is uniformly bounded w.r.t. `s` by
`⨆ i ∈ s,‖C i‖`,if `s` is compact and `C` is continuous. -/
theorem _root_.ContinuousOn.const_isBigOWithUniformlyOn_isCompact
    (hf:ContinuousOn C s) (hs:IsCompact s) (hc : ‖c‖ ≠ 0) (l:Filter α) :
    IsBigOWith (sSup (norm '' (C '' s)) / ‖c‖) (𝓟 s ×ˢ l)
    (fun (i,_x) ↦ C i) fun _ => c:=by
  refine isBigOWith_iff.mpr <| eventually_of_mem ?_ (fun x hx ↦ ?_) (U:=s ×ˢ Set.univ)
  · exact prod_mem_prod (mem_principal_self s) univ_mem
  · rw [div_mul_cancel₀ _ hc]
    replace hs:=hs.image_of_continuousOn hf |>.image continuous_norm
    have h_sSup:=hs.isLUB_sSup <| Set.image_nonempty.mpr <| Set.image_nonempty.mpr ⟨x.1,hx.1⟩
    exact h_sSup.1 <| Set.mem_image_of_mem _ <| Set.mem_image_of_mem _ hx.1

/-- A family of constant functions `f (i,x)=C i` is uniformly O(1) w.r.t. `s`,
if `s` is compact and `C` is continuous. -/
theorem _root_.ContinuousOn.const_isBigOUniformlyOn_isCompact
    (hf:ContinuousOn C s) (hs:IsCompact s) (hc : ‖c‖ ≠ 0) (l:Filter α) :
    (fun (i,_x) ↦ C i) =O[𝓟 s ×ˢ l] fun _ => c:=
  (hf.const_isBigOWithUniformlyOn_isCompact hs hc l).isBigO

end IsBigO

section IsTheta

variable [NormedAddGroup E] [SeminormedAddGroup F]

/-- A family of constant functions `f (i,x)=C i` is uniformly bounded below w.r.t. `s` by
`⊓ i ∈ s,‖C i‖`,if `s` is compact and `C` is continuous. -/
theorem _root_.ContinuousOn.const_isBigOWithUniformlyOn_isCompact_rev
    (hf:ContinuousOn C s) (hs:IsCompact s) (hC : ∀ i ∈ s,C i ≠ 0) (l:Filter α) :
    IsBigOWith (‖c‖ / sInf (norm '' (C '' s))) (𝓟 s ×ˢ l)
    (fun _ => c) fun (i,_x) ↦ C i:=by
  refine isBigOWith_iff.mpr <| eventually_of_mem ?_ (fun x hx ↦ ?_) (U:=s ×ˢ Set.univ)
  · exact prod_mem_prod (mem_principal_self s) univ_mem
  · rewrite [mul_comm_div]
    replace hs:=hs.image_of_continuousOn hf |>.image continuous_norm
    have h_sInf:=hs.isGLB_sInf <| Set.image_nonempty.mpr <| Set.image_nonempty.mpr ⟨x.1,hx.1⟩
    refine le_mul_of_one_le_right (norm_nonneg c) <| (one_le_div ?_).mpr <|
      h_sInf.1 <| Set.mem_image_of_mem _ <| Set.mem_image_of_mem _ hx.1
    obtain ⟨_,⟨x,hx,hCx⟩,hnormCx⟩:=hs.sInf_mem h_sInf.nonempty
    rewrite [← hnormCx,← hCx]
    exact (norm_ne_zero_iff.mpr (hC x hx)).symm.lt_of_le (norm_nonneg _)

/-- A family of constant functions `f (i,x)=C i` is uniformly Ω(1) w.r.t. `s`,
if `s` is compact and `C` is continuous with no zeros on `s`. -/
theorem _root_.ContinuousOn.const_isBigOUniformlyOn_isCompact_rev
    (hf:ContinuousOn C s) (hs:IsCompact s) (hC : ∀ i ∈ s,C i ≠ 0) (l:Filter α) :
    (fun _ => c) =O[𝓟 s ×ˢ l] (fun (i,_x) ↦ C i):=
  (hf.const_isBigOWithUniformlyOn_isCompact_rev hs hC l).isBigO

/-- A family of constant functions `f (i,x)=C i` is uniformly Θ(1) w.r.t. `s`,
if `s` is compact and `C` is continuous with no zeros on `s`. -/
theorem _root_.ContinuousOn.const_isThetaUniformlyOn_isCompact (hf:ContinuousOn C s)
    (hs:IsCompact s) (hc : ‖c‖ ≠ 0) (hC : ∀ i ∈ s,C i ≠ 0) (l:Filter α) :
    (fun (i,_x) ↦ C i) =Θ[𝓟 s ×ˢ l] fun _ => c:=
  ⟨hf.const_isBigOUniformlyOn_isCompact hs hc l,
    hf.const_isBigOUniformlyOn_isCompact_rev hs hC l⟩

end IsTheta

end ContinuousOn
end Asymptotics

end

section
open Complex Set Topology

open scoped Interval

variable {z w:ℂ} {c:ℝ}

namespace Rectangle

lemma symm:Rectangle z w=Rectangle w z:=by
  simp [Rectangle,uIcc_comm]

lemma symm_re:Rectangle (w.re+z.im*I) (z.re+w.im*I)=Rectangle z w:=by
  simp [Rectangle,uIcc_comm]

end Rectangle

/-- A `zag` has corners `z` and `w`. -/
def zag (z w:ℂ):Set ℂ:=
  [[z.re,w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im,w.im]] ∪
    [[z.re,w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im,w.im]]

def Square (p:ℂ) (c:ℝ):Set ℂ:=Rectangle (-c - c*I+p) (c+c*I+p)

lemma zha (p:ℂ) (cpos:c > 0) :
    Square p c=Icc (-c+p.re) (c+p.re) ×ℂ Icc (-c+p.im) (c+p.im):=by
  rw [Square,Rectangle,uIcc_of_le (by simp; linarith),uIcc_of_le (by simp; linarith)]
  simp

@[simp]
theorem zhj (s t:Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t:=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R:Type*} {S:Type*} [Semiring R]
    [Semiring S] {σ:R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M:Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂:Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e:M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm=e.symm:=
  rfl

/-- The axis-parallel complex rectangle with opposite corners `z` and `w` is complex product of
  two intervals,which is also the convex hull of the four corners. Golfed from mathlib4\#9598. -/
lemma zfP (z w:ℂ) :
    [[z.re,w.re]] ×ℂ [[z.im,w.im]] =
      convexHull ℝ {z,z.re+w.im*I,w.re+z.im*I,w}:=by
  simp_rw [← segment_eq_uIcc,← convexHull_pair,← convexHull_reProdIm,reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto

/-- If the four corners of a rectangle are contained in a convex set `U`,then the whole
  rectangle is. Golfed from mathlib4\#9598. -/
lemma zhm {U:Set ℂ} (U_convex:Convex ℝ U) {z w:ℂ} (hz:z ∈ U)
    (hw:w ∈ U) (hzw:(z.re+w.im*I) ∈ U) (hwz:(w.re+z.im*I) ∈ U) :
    Rectangle z w ⊆ U:=by
  rw [Rectangle,zfP]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex

lemma mem_Rect {z w:ℂ} (zRe_lt_wRe:z.re≤w.re) (zIm_lt_wIm:z.im≤w.im) (p:ℂ) :
    p ∈ Rectangle z w ↔
      z.re≤p.re ∧ p.re≤w.re ∧ z.im≤p.im ∧ p.im≤w.im:=by
  rw [Rectangle,uIcc_of_le zRe_lt_wRe,uIcc_of_le zIm_lt_wIm]
  exact and_assoc

lemma zfX (p:ℂ) (c:ℝ):Square p (-c)=Square p c:=by
  simpa [Square] using! Rectangle.symm

theorem Set.left_not_mem_uIoo {a b:ℝ} : a ∉ Set.uIoo a b:=
  fun ⟨h1,h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b:ℝ} : b ∉ Set.uIoo a b:=
  fun ⟨h1,h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c:ℝ} (hc:c ∈ Set.uIoo a b):c ≠ a:=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c:ℝ} (hc:c ∈ Set.uIoo a b):c ≠ b:=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma zeJ (z w:ℂ):z ∈ Rectangle z w:=⟨left_mem_uIcc,left_mem_uIcc⟩

lemma zfN (z w:ℂ):w ∈ Rectangle z w:=⟨right_mem_uIcc,right_mem_uIcc⟩

lemma zcJ {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w:=by
  use fun h ↦ ⟨h (zeJ z' w'),h (zfN z' w')⟩
  intro ⟨⟨⟨hz're_ge,hz're_le⟩,⟨hz'im_ge,hz'im_le⟩⟩,
    ⟨⟨hw're_ge,hw're_le⟩,⟨hw'im_ge,hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge,hxre_le⟩,⟨hxim_ge,hxim_le⟩⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

lemma zdn {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃:ℝ} (x₀_le_x₁:x₀≤x₁)
    (x₁_le_x₂:x₁≤x₂) (x₂_le_x₃:x₂≤x₃) (y₀_le_y₁:y₀≤y₁)
    (y₁_le_y₂:y₁≤y₂) (y₂_le_y₃:y₂≤y₃) :
    Rectangle (x₁+y₁*I) (x₂+y₂*I) ⊆
      Rectangle (x₀+y₀*I) (x₃+y₃*I):=by
  rw [zcJ,mem_Rect,mem_Rect]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simpa using by linarith

lemma zbc {z₀ z₁ z₂ z₃:ℂ} (x₀_le_x₁:z₀.re≤z₁.re)
    (x₁_le_x₂:z₁.re≤z₂.re) (x₂_le_x₃:z₂.re≤z₃.re)
    (y₀_le_y₁:z₀.im≤z₁.im) (y₁_le_y₂:z₁.im≤z₂.im)
    (y₂_le_y₃:z₂.im≤z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃:=by
  rw [← re_add_im z₀,← re_add_im z₁,← re_add_im z₂,← re_add_im z₃]
  exact zdn x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃

lemma zaH (z w:ℂ):zag z w ⊆ Rectangle z w:=by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h:=hx
  · exact ⟨h.1,h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc,h.2⟩
  · exact ⟨h.1,h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc,h.2⟩

/-- Note:try using `by simp` for `h`. -/
lemma zfw {z w p:ℂ}
    (h:(p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p}:=by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h:=h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)

lemma zcK {z w p:ℂ}
    (h:p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (zag z w) {p}:=by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [zag,Set.mem_union,not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2,fun hc ↦ h.1 hc.1⟩,fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma zfy {z₀ z₁ z₂ z₃ p:ℂ}
    (hz:z₀.re≤z₁.re ∧ z₁.re≤z₂.re ∧ z₂.re≤z₃.re ∧
      z₀.im≤z₁.im ∧ z₁.im≤z₂.im ∧ z₂.im≤z₃.im)
    (hp:(p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p}:=
  Set.subset_sdiff.mpr ⟨by apply zbc <;> tauto,zfw hp⟩

lemma zft {z₀ z₁ z₂ z₃ p:ℂ}
    (hz:z₀.re≤z₁.re ∧ z₁.re≤z₂.re ∧ z₂.re≤z₃.re ∧
      z₀.im≤z₁.im ∧ z₁.im≤z₂.im ∧ z₂.im≤z₃.im)
    (hp:p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    zag z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p}:=
  Set.subset_sdiff.mpr ⟨
    (zaH _ _).trans (by apply zbc <;> tauto),
    zcK hp⟩

lemma zaV {z w p:ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im):=by
  simp_rw [← mem_interior_iff_mem_nhds,Rectangle,Complex.interior_reProdIm,uIoo,uIcc,
    interior_Icc]

lemma zeN (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑z.re + ↑y*I) [[z.im,w.im]] (Rectangle z w):=
  fun _ hx ↦ ⟨by simp,by simp [hx]⟩

lemma zeP (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑w.re + ↑y*I) [[z.im,w.im]] (Rectangle z w):=
  fun _ hx ↦ ⟨by simp,by simp [hx]⟩

lemma zeM (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+z.im*I) [[z.re,w.re]] (Rectangle z w):=
  fun _ hx ↦ ⟨by simp [hx],by simp⟩

lemma zeO (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+w.im*I) [[z.re,w.re]] (Rectangle z w):=
  fun _ hx ↦ ⟨by simp [hx],by simp⟩

lemma zcy (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑z.re + ↑y*I) [[z.im,w.im]] (zag z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq,zag]

lemma zcA (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑w.re + ↑y*I) [[z.im,w.im]] (zag z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq,zag]

lemma zcx (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+z.im*I) [[z.re,w.re]] (zag z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq,zag]

lemma zcz (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+w.im*I) [[z.re,w.re]] (zag z w):=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq,zag]

lemma zhg (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ zag z w) :
    MapsTo (fun (y:ℝ) => ↑z.re + ↑y*I) [[z.im,w.im]] (Rectangle z w \ {p}):=by
  refine (zcy z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨zaH z w,disjoint_singleton_right.mpr pNotOnBorder⟩

lemma zhi (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ zag z w) :
    MapsTo (fun (y:ℝ) => ↑w.re + ↑y*I) [[z.im,w.im]] (Rectangle z w \ {p}):=by
  refine (zcA z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨zaH z w,disjoint_singleton_right.mpr pNotOnBorder⟩

lemma zhf (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ zag z w) :
    MapsTo (fun (x:ℝ) => ↑x+z.im*I) [[z.re,w.re]] (Rectangle z w \ {p}):=by
  refine (zcx z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨zaH z w,disjoint_singleton_right.mpr pNotOnBorder⟩

lemma zhh (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ zag z w) :
    MapsTo (fun (x:ℝ) => ↑x+w.im*I) [[z.re,w.re]] (Rectangle z w \ {p}):=by
  refine (zcz z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨zaH z w,disjoint_singleton_right.mpr pNotOnBorder⟩

theorem zcC {z w p:ℂ}
    (hp:Rectangle z w ∈ 𝓝 p) :
    p ∉ zag z w:=by
  refine Set.disjoint_right.mp (zcK ?_) rfl
  have h1:=zaV.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1,Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2,Set.ne_right_of_mem_uIoo h1.2⟩

theorem Complex.nhds_hasBasis_square (p:ℂ):(𝓝 p).HasBasis (0 < ·) (Square p ·):=by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq,Homeomorph.map_nhds_eq,Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith),← uIcc_of_lt (by linarith)]
    simpa [Square,Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _

lemma zbg (p:ℂ) {c:ℝ} (hc:c ≠ 0) :
    Square p c ∈ 𝓝 p:=by
  wlog hc_pos:0 < c generalizing c with h
  · rw [← zfX]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos

lemma zby {p:ℂ} {c₁ c₂:ℝ} (hc₁:0 < c₁) (hc:c₁≤c₂) :
    Square p c₁ ⊆ Square p c₂:=by
  apply zbc <;> simpa using by linarith

lemma zdv {z w p:ℂ} (pInRectInterior:Rectangle z w ∈ nhds p) :
    ∀ᶠ (c:ℝ) in 𝓝[>]0,Square p c ⊆ Rectangle z w:=by
  obtain ⟨ε,hε0,hε⟩:=((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0,hε'⟩
  exact subset_trans (zby hε'0 hε'.le) hε

end

section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ → E} {z w p c A:ℂ}
  {x x₁ x₂ y y₁ y₂ σ:ℝ}

noncomputable def HIntegral (f:ℂ → E) (x₁ x₂ y:ℝ):E:=
    ∫ x in x₁..x₂,f (x+y*I)

noncomputable def VIntegral (f:ℂ → E) (x y₁ y₂:ℝ):E:=
    I • ∫ y in y₁..y₂,f (x+y*I)

noncomputable def zgS (f:ℂ → E) (x₁ x₂ y:ℝ):E:=
    (1/(2*π*I)) • HIntegral f x₁ x₂ y

noncomputable def zhb (f:ℂ → E) (x y₁ y₂:ℝ):E:=
    (1/(2*π*I)) • VIntegral f x y₁ y₂

lemma zbK :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y:=integral_symm _ _

lemma zhc :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁:=by
  simp_rw [VIntegral,integral_symm y₁ y₂,smul_neg,neg_neg]

/-- A `zab` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`. -/
noncomputable def zab (f:ℂ → E) (z w:ℂ):E:=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

/-- A `zad` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`,divided by `2*π*I`. -/
noncomputable abbrev zad (f:ℂ → E) (z w:ℂ):E:=
    (1/(2*π*I)) • zab f z w

/- An zaR is the integral of a function over a |\_| shape. -/
noncomputable def zaR (f:ℂ → E) (σ σ' T:ℝ):E:=
    HIntegral f σ σ' T +
    I • (∫ y:ℝ in Ici T,f (σ' + y*I)) -
    I • (∫ y:ℝ in Ici T,f (σ+y*I))

/- A zaL is the integral of a function over a |-| shape. -/
noncomputable def zaL (f:ℂ → E) (σ σ' T:ℝ):E:=
    HIntegral f σ σ' (-T) -
    I • (∫ y:ℝ in Iic (-T),f (σ' + y*I)) +
    I • (∫ y:ℝ in Iic (-T),f (σ+y*I))

noncomputable def zai (f:ℂ → E) (σ:ℝ):E:=
    I • ∫ t:ℝ,f (σ+t*I)

noncomputable abbrev zac (f:ℂ → E) (σ:ℝ):E:=
    (1/(2*π*I)) • zai f σ

lemma zbI (a b:ℝ)
    (hf:Integrable (fun t:ℝ ↦ f (σ+t*I))) :
    zai f σ =
      I • (∫ t in Iic a,f (σ+t*I))+VIntegral f σ a b +
      I • ∫ t in Ici b,f (σ+t*I):=by
  simp_rw [zai,VIntegral,← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict,add_sub_cancel,
    integral_Iic_eq_integral_Iio,integral_Iio_add_Ici hf.restrict hf.restrict]

lemma zgR {σ σ' T:ℝ}
    (f_int_σ:Integrable (fun (t:ℝ) ↦ f (σ+t*I)))
    (f_int_σ' : Integrable (fun (t:ℝ) ↦ f (σ' + t*I))) :
    zai f σ' - zai f σ -
      zab f (σ - I*T) (σ' + I*T) =
    zaR f σ σ' T - zaL f σ σ' T:=by
  rw [zbI (-T) T f_int_σ,zbI (-T) T f_int_σ']
  simp only [zab,zaR,zaL]
  simp only [sub_re,mul_re,I_re,add_re,ofReal_re,I_im,ofReal_im,sub_im,mul_im,add_im]
  ring_nf
  abel

/-- A function is `zaf` a set if it is complex
  differentiable on that set. -/
abbrev zaf (f:ℂ → E) (s:Set ℂ):Prop:=
    DifferentiableOn ℂ f s

theorem zbo [CompleteSpace E]
    {s:Set ℂ} {c:ℂ} (hc:s ∈ nhds c)
    (hd:zaf f (s \ {c}))
    (hb:BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g:ℂ → E),
      zaf g s ∧ Set.EqOn f g (s \ {c}):=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h:z=c then (hz.2 h).elim
      else by simp [h]⟩

theorem zaf.vanishesOnRectangle [CompleteSpace E]
    {U:Set ℂ} (f_holo:zaf f U)
    (hU:Rectangle z w ⊆ U) :
    zab f z w=0:=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem zdq (h:Set.EqOn f g (zag z w)) :
    zab f z w=zab g z w:=by
  unfold zab VIntegral
  congrm ?_ - ?_+I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa,by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa,by simp⟩
  · exact Or.inr ⟨by simp,by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp,by simpa⟩

theorem zbO (h:Set.EqOn f g (zag z w)) :
    zad f z w=zad g z w:=by
  rw [zad,zdq h]

theorem zhk (f:ℂ → E) (z w:ℂ) :
    zab f z w=zab f w z:=by
  simp_rw [zab,HIntegral,VIntegral,intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im,sub_neg_eq_add,smul_neg,sub_neg_eq_add,
    ← sub_eq_add_neg,neg_add_eq_sub,sub_add_eq_add_sub]

theorem zhl (f:ℂ → E) (z w:ℂ) :
    zab f (w.re+z.im*I) (z.re+w.im*I) = -zab f z w:=by
  simp only [zab,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,
    mul_one,sub_self,add_zero,add_im,mul_im,zero_add,neg_sub,← sub_eq_zero,sub_zero]
  rw [zbK (y:=z.im),zbK (y:=w.im)]
  abel

def zak (f:ℂ → E) (z w:ℂ):Prop:=
    IntervalIntegrable (fun x => f (x+z.im*I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x+w.im*I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re+y*I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re+y*I)) volume z.im w.im

theorem zak.add {f g:ℂ → E}
    (hf:zak f z w) (hg:zak g z w) :
    zab (f+g) z w=zab f z w+zab g z w:=by
  dsimp [zab,HIntegral,VIntegral]
  have h₁:=intervalIntegral.integral_add hf.1 hg.1
  have h₂:=intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃:=intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄:=intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁,h₂,h₃,h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf:ContinuousOn f (zag z w)) :
    zak f z w:=
  ⟨(hf.comp (by fun_prop) (zcx z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (zcz z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (zcA z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (zcy z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf:ContinuousOn f (Rectangle z w)) :
    zak f z w:=
  ContinuousOn.rectangleBorder_integrable (hf.mono (zaH z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf:ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder:p ∉ zag z w) :
    zak f z w:=by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨zaH z w,disjoint_singleton_right.mpr pNotOnBorder⟩

theorem zaf.rectangleBorderIntegrable'
    (hf:zaf f (Rectangle z w \ {p})) (hp:Rectangle z w ∈ nhds p) :
    zak f z w:=
  hf.continuousOn.rectangleBorderNoPIntegrable (zcC hp)

theorem zaf.rectangleBorderIntegrable (hf:zaf f (Rectangle z w)) :
    zak f z w:=hf.continuousOn.rectangleBorderIntegrable

/-- Given `x₀ a x₁:ℝ`,and `y₀ y₁:ℝ` and a function
`f:ℂ → ℂ` so that both `(t:ℝ) ↦ f(t+y₀*I)` and
`(t:ℝ) ↦ f(t+y₁*I)` are integrable over both
`t ∈ Icc x₀ a` and `t ∈ Icc a x₁`,we have that
`zab f (x₀+y₀*I) (x₁+y₁*I)` is the sum of
`zab f (x₀+y₀*I) (a+y₁*I)` and
`zab f (a+y₀*I) (x₁+y₁*I)`. -/
lemma zdo {a x₀ x₁ y₀ y₁:ℝ}
    (f_int_x₀_a_bot:IntervalIntegrable (fun x => f (↑x + ↑y₀*I)) volume x₀ a)
    (f_int_a_x₁_bot:IntervalIntegrable (fun x => f (↑x + ↑y₀*I)) volume a x₁)
    (f_int_x₀_a_top:IntervalIntegrable (fun x => f (↑x + ↑y₁*I)) volume x₀ a)
    (f_int_a_x₁_top:IntervalIntegrable (fun x => f (↑x + ↑y₁*I)) volume a x₁) :
    zab f (x₀+y₀*I) (x₁+y₁*I) =
      zab f (x₀+y₀*I) (a+y₁*I) +
      zab f (a+y₀*I) (x₁+y₁*I):=by
  dsimp [zab,HIntegral,VIntegral]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_one,mul_zero,add_zero,zero_add,sub_self]
  have h₁:=integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂:=integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x:ℝ) in x₀..a,f (↑x + ↑y₀*I)) +
          ∫ (x:ℝ) in a..x₁,f (↑y₀*I + ↑x) =
        ∫ (x:ℝ) in x₀..x₁,f (↑x + ↑y₀*I):=by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x:ℝ) in x₀..a,f (↑x + ↑y₁*I)) +
          ∫ (x:ℝ) in a..x₁,f (↑y₁*I + ↑x) =
        ∫ (x:ℝ) in x₀..x₁,f (↑x + ↑y₁*I):=by
    simpa [add_comm] using h₂
  rw [← h₁',← h₂']
  have hcomm₁ :
      ∫ (x:ℝ) in a..x₁,f (↑y₀*I + ↑x) =
        ∫ (x:ℝ) in a..x₁,f (↑x + ↑y₀*I):=by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x:ℝ) in a..x₁,f (↑y₁*I + ↑x) =
        ∫ (x:ℝ) in a..x₁,f (↑x + ↑y₁*I):=by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁,hcomm₂]
  abel

lemma zbP {a x₀ x₁ y₀ y₁:ℝ}
    (ha:a ∈ [[x₀,x₁]])
    (hf:zak f (↑x₀ + ↑y₀*I) (↑x₁ + ↑y₁*I)) :
    zab f (x₀+y₀*I) (x₁+y₁*I) =
      zab f (x₀+y₀*I) (a+y₁*I) +
      zab f (a+y₀*I) (x₁+y₁*I):=
  zdo
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)

lemma zdp {b x₀ x₁ y₀ y₁:ℝ}
    (f_int_y₀_b_left:IntervalIntegrable (fun y => f (x₀+y*I)) volume y₀ b)
    (f_int_b_y₁_left:IntervalIntegrable (fun y => f (x₀+y*I)) volume b y₁)
    (f_int_y₀_b_right:IntervalIntegrable (fun y => f (x₁+y*I)) volume y₀ b)
    (f_int_b_y₁_right:IntervalIntegrable (fun y => f (x₁+y*I)) volume b y₁) :
    zab f (x₀+y₀*I) (x₁+y₁*I) =
      zab f (x₀+y₀*I) (x₁+b*I) +
      zab f (x₀+b*I) (x₁+y₁*I):=by
  dsimp [zab,HIntegral,VIntegral]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_one,mul_zero,add_zero,zero_add,sub_self]
  have h₁:=integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂:=integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁,← h₂]
  module

lemma zbQ {b x₀ x₁ y₀ y₁:ℝ}
    (hb:b ∈ [[y₀,y₁]])
    (hf:zak f (↑x₀ + ↑y₀*I) (↑x₁ + ↑y₁*I)) :
    zab f (x₀+y₀*I) (x₁+y₁*I) =
      zab f (x₀+y₀*I) (x₁+b*I) +
      zab f (x₀+b*I) (x₁+y₁*I):=
  zdp
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

lemma zbS [CompleteSpace E] {z₀ z₁ z₂ z₃ p:ℂ}
    (h_orientation:z₀.re≤z₃.re ∧ z₀.im≤z₃.im ∧
      z₁.re≤z₂.re ∧ z₁.im≤z₂.im)
    (hp:Rectangle z₁ z₂ ∈ 𝓝 p) (hz:Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo:zaf f (Rectangle z₀ z₃ \ {p})) :
    zab f z₀ z₃=zab f z₁ z₂:=by
  obtain ⟨hz₀_re,hz₀_im,hz₁_re,hz₁_im⟩:=h_orientation
  have:=zcJ.mp hz
  rw [Rectangle,uIcc_of_le hz₀_re,uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨_,_⟩,⟨_,_⟩⟩:=this
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩:=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ zaV.mp hp
  obtain ⟨_,_,_,_⟩:=show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨_,_,_,_⟩:=show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith,by linarith,by linarith,by linarith⟩
  have fCont:=fHolo.continuousOn
  have hbot:zak f (↑z₀.re + ↑z₀.im*I)
      (↑z₃.re + ↑z₃.im*I):=?_
  have htop:zak f (↑z₀.re + ↑z₁.im*I)
      (↑z₃.re + ↑z₃.im*I):=?_
  have hleft:zak f (↑z₀.re + ↑z₁.im*I)
      (↑z₃.re + ↑z₂.im*I):=?_
  have hright:zak f (↑z₁.re + ↑z₁.im*I)
      (↑z₃.re + ↑z₂.im*I):=?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (zft ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith,by linarith,by linarith,by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im,z₃.im]]:=?_
  have htop' : z₂.im ∈ [[z₁.im,z₃.im]]:=?_
  have hleft' : z₁.re ∈ [[z₀.re,z₃.re]]:=?_
  have hright' : z₂.re ∈ [[z₁.re,z₃.re]]:=?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im*I) (↑z₃.re + ↑z₁.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im*I) (↑z₃.re + ↑z₃.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im*I) (↑z₁.re + ↑z₂.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im*I) (↑z₃.re + ↑z₂.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  all_goals try { apply zfy <;> simp_all }
  have h₁:=zbQ hbot' hbot
  have h₂:=fHolo.vanishesOnRectangle hbot''
  have h₃:=zbQ htop' htop
  have h₄:=fHolo.vanishesOnRectangle htop''
  have h₅:=zbP hleft' hleft
  have h₆:=fHolo.vanishesOnRectangle hleft''
  have h₇:=zbP hright' hright
  have h₈:=fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination (norm:=module) h₁+h₂+h₃+h₄+h₅+h₆+h₇+h₈

/-- Given `f` holomorphic on a rectangle `z` and `w` except at
a point `p`,the integral of `f` over the rectangle with
corners `z` and `w` is the same as the integral of `f` over a
small square centered at `p`. -/
lemma zdt [CompleteSpace E] {z w p:ℂ}
    (zRe_lt_wRe:z.re≤w.re) (zIm_lt_wIm:z.im≤w.im)
    (hp:Rectangle z w ∈ 𝓝 p) (fHolo:zaf f (Rectangle z w \ {p})) :
    ∀ᶠ (c:ℝ) in 𝓝[>]0,
      zab f z w=zab f (-c - I*c+p) (c+I*c+p):=by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,zdv hp]
  intro c ⟨cpos,_⟩ hc
  simp_rw [mul_comm I]
  exact zbS (by simp_all [cpos.le])
    (zbg p (ne_of_gt cpos)) hc fHolo

lemma zgU [CompleteSpace E] {z w p:ℂ}
    (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (fHolo:zaf f (Rectangle z w \ {p})) :
    ∀ᶠ (c:ℝ) in 𝓝[>]0,
      zad f z w=zad f (-c - I*c+p) (c+I*c+p):=by
  filter_upwards [zdt zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [zad,h]

theorem zgW (a b:ℝ) :
    let f:ℝ → ℂ:=fun y => (y+I)⁻¹
    IntervalIntegrable f volume a b:=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem zgX (a b:ℝ) :
    let f:ℝ → ℂ:=fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b:=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem zgY (a b:ℝ) :
    let f:ℝ → ℂ:=fun y => (1+y*I)⁻¹
    IntervalIntegrable f volume a b:=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem zgZ (a b:ℝ) :
    let f:ℝ → ℂ:=fun y => (-1+y*I)⁻¹
    IntervalIntegrable f volume a b:=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem zab.const_smul (f:ℂ → E) (z w c:ℂ) :
    zab (fun s => c • f s) z w=c • zab f z w:=by
  simp [zab,HIntegral,VIntegral,smul_add,smul_sub,smul_smul,mul_comm]

theorem zab.const_mul' (f:ℂ → E) (z w c:ℂ) :
    zad (fun s => c • f s) z w=c • zad f z w:=by
  simp [zad,zab.const_smul,smul_smul]
  ring_nf

theorem zab.translate (f:ℂ → E) (z w p:ℂ) :
    zab (fun s => f (s - p)) z w=zab f (z - p) (w - p):=by
  simp_rw [zab,HIntegral,VIntegral,sub_re,sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem zab.translate' (f:ℂ → E) (z w p:ℂ) :
    zad (fun s => f (s - p)) z w=zad f (z - p) (w - p):=by
  simp_rw [zad,zab.translate]

lemma Complex.inv_re_add_im:(x+y*I)⁻¹=(x - I*y)/(x^2+y^2):=by
  rw [Complex.inv_def,div_eq_mul_inv]
  congr <;> simp [conj_ofReal,normSq] <;> ring

lemma zbx (hy:y ≠ 0):x^2+y^2 ≠ 0:=by
  linarith [sq_nonneg x,sq_pos_iff.mpr hy]

lemma zci (hy:y ≠ 0) :
    Continuous fun x => x/(x^2+y^2):=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => zbx hy)

lemma zeC (hy:y ≠ 0) :
    ∫ x in x₁..x₂,x/(x^2+y^2) =
    Real.log (x₂^2+y^2)/2 - Real.log (x₁^2+y^2)/2:=by
  let f (x:ℝ):ℝ:=Real.log (x^2+y^2)/2
  have e1 {x}:=HasDerivAt.add_const (y^2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x/(x^2+y^2)) x:=by
    convert! (e1.log (zbx hy)).div_const 2 using 1
    field_simp
  have e3:deriv f=fun x => x/(x^2+y^2):=funext (fun _ => e2.deriv)
  have e4:Continuous (deriv f):=by simpa only [e3] using zci hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma zeB (hy:y ≠ 0) :
    ∫ x in x₁..x₂,y/(x^2+y^2)=Real.arctan (x₂/y) - Real.arctan (x₁/y):=by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy,← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right,← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma zbp (hy:y ≠ 0) :
    ∫ x:ℝ in x₁..x₂,A/(x+y*I) =
    A*(Real.log (x₂^2+y^2)/2 - Real.log (x₁^2+y^2)/2) -
    A*I*(Real.arctan (x₂/y) - Real.arctan (x₁/y)):=by
  have e1 {x:ℝ} : A/(x+y*I)=A*x/(x^2+y^2) - A*I*y/(x^2+y^2):=by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2:IntervalIntegrable (fun x ↦ A*x/(x^2+y^2)) volume x₁ x₂:=by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (zci hy))
  have e3:IntervalIntegrable (fun x ↦ A*I*y/(x^2+y^2)) volume x₁ x₂:=by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact zbx hy
  simp_rw [integral_congr (fun _ _ => e1),integral_sub e2 e3,mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    zeC hy,zeB hy]

lemma zcs (hx:x ≠ 0) :
    ∫ y:ℝ in y₁..y₂,A/(x+y*I) =
    A/I*(Real.log (y₂^2+(-x)^2)/2 - Real.log (y₁^2+(-x)^2)/2) -
    A/I*I*(Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)):=by
  have l1 {y:ℝ} : A/(x+y*I)=A/I/(y + ↑(-x)*I):=by
    have e1:x+y*I ≠ 0:=by
      contrapose! hx
      simpa using congr_arg re hx
    have e2:y+I * ↑(-x) ≠ 0:=by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0:=by rwa [neg_ne_zero]
  simp_rw [l1,zbp l2]

lemma zbT {z w c:ℂ}
    (h1:z.re < 0) (h2:z.im < 0) (h3:0 < w.re) (h4:0 < w.im) :
    zab (fun s => c/s) z w=2*I*π*c:=by
  simp only [zab,HIntegral,VIntegral,smul_eq_mul]
  rw [zcs h1.ne,zcs h3.ne.symm]
  rw [zbp h2.ne,zbp h4.ne.symm]
  have l1:z.im*w.re⁻¹=(w.re*z.im⁻¹)⁻¹:=by group
  have l3:=arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4:w.im*z.re⁻¹=(z.re*w.im⁻¹)⁻¹:=by group
  have l6:=arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1:z.im*z.re⁻¹=(z.re*z.im⁻¹)⁻¹:=by group
  have r3:=arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4:w.im*w.re⁻¹=(w.re*w.im⁻¹)⁻¹:=by group
  have r6:=arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div,inv_I,mul_neg,neg_mul,I_sq,neg_neg,arctan_neg,ofReal_neg,
    sub_neg_eq_add]
  rw [l1,l3,l4,l6,r1,r3,r4,r6]
  ring_nf
  simp only [I_sq,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_div,ofReal_neg,ofReal_one]
  ring_nf

theorem zbU
    (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) :
    zad (fun s => c/(s - p)) z w=c:=by
  simp only [zaV,uIoo_of_le zRe_le_wRe,uIoo_of_le zIm_le_wIm,
    mem_reProdIm,mem_Ioo] at pInRectInterior
  rw [zab.translate',zad]
  have:1/(2 * ↑π*I)*(2*I * ↑π*c)=c:=by
    field_simp
  rwa [zbT]
  all_goals simp [*]

lemma zgV :
    zad (fun s ↦ 1/s) (-1 - I) (1+I)=1:=by
  rw [zad,zbT]
  all_goals simp [field]

lemma zbd {f g:ℂ → ℂ} {z w p A:ℂ}
    (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (gHolo:zaf g (Rectangle z w))
    (principalPart:Set.EqOn (f - fun s ↦ A/(s - p)) g (Rectangle z w \ {p})) :
    zad f z w=A:=by
  have principalPart' : Set.EqOn f (g+(fun s ↦ A/(s - p))) (Rectangle z w \ {p}):=
    fun s hs => by rw [Pi.add_apply,← principalPart hs,Pi.sub_apply,sub_add_cancel]
  have:Set.EqOn f (g+(fun s ↦ A/(s - p))) (zag z w):=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨zaH z w,
        disjoint_singleton_right.mpr
          (zcC pInRectInterior)⟩
  rw [zbO this]
  have t1:zak g z w:=
    gHolo.rectangleBorderIntegrable
  have t2:zaf (fun s ↦ A/(s - p)) (Rectangle z w \ {p}):=by
    apply DifferentiableOn.mono (t:={p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_,hs⟩
      exact hs
  have t3:zak (fun s ↦ A/(s - p)) z w:=
    zaf.rectangleBorderIntegrable' t2 pInRectInterior
  rw [zad,zak.add t1 t3,smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl),smul_zero,zero_add]
  exact zbU zRe_le_wRe zIm_le_wIm pInRectInterior

lemma zdi {f:ℂ → ℂ} {p:ℂ}
    (f_near_p:f =O[𝓝[≠] p] (1:ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p,BddAbove (norm ∘ f '' (U \ {p})):=by
  simp only [isBigO_iff,Pi.one_apply,one_mem,CStarRing.norm_of_mem_unitary,mul_one] at f_near_p
  obtain ⟨c,hc⟩:=f_near_p
  dsimp [Filter.Eventually,nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U,hU,⟨U_is_open,p_in_U⟩⟩:=mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply,mem_image,Set.mem_sdiff,mem_singleton_iff] at hy
    obtain ⟨x,⟨x_in_U,x_not_p⟩,fxy⟩:=hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

theorem zdh {z w p:ℂ} {f:ℂ → ℂ}
    (f_cont:ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p:f =O[𝓝[≠] p] (1:ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})):=by
  obtain ⟨V,V_in_nhds,V_prop⟩:=zdi f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W,W_subset,W_open,p_in_W⟩:=V_in_nhds
  set U:=Rectangle z w
  have:U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}):=by
    ext x
    simp only [Set.mem_sdiff,mem_singleton_iff,mem_union,mem_inter_iff]
    constructor
    · intro ⟨xu,x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1,h2⟩ | ⟨⟨h1,h2⟩,h3⟩
      · refine ⟨h1,?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this,image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)

theorem zdu {f:ℂ → ℂ} {z w p A:ℂ}
    (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (fHolo:zaf f (Rectangle z w \ {p}))
    (near_p:(f - (fun s ↦ A/(s - p))) =O[𝓝[≠] p] (1:ℂ → ℂ)) :
    zad f z w=A:=by
  set g:=f - (fun s ↦ A/(s - p))
  have gHolo:zaf g (Rectangle z w \ {p}):=by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have:s - p ≠ 0:=sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have:=zdh gHolo.continuousOn near_p
  obtain ⟨h,⟨hHolo,hEq⟩⟩:=zbo pInRectInterior gHolo this
  exact zbd zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

/-- Every pole of `f` in `s` is at most simple:the meromorphic order is `≥ -1` everywhere on `s`
(no poles of order `≤ -2`).

**Temporary scaffold.** The placeholder `residue` below (and Mathlib's current residue-theorem API)
is only correct for simple poles,so this hypothesis is added to Lemma 5.1/Proposition 5.2 and
their sub-lemmas to make them provable with the present API. It holds in the intended applications
(e.g. `ζ'/ζ`,whose poles are all simple) and is to be removed once Mathlib gains general
higher-order residue support. -/
def zaE (f:ℂ → ℂ) (s:Set ℂ):Prop:=
  ∀ z ∈ s,(-1:ℤ) ≤ meromorphicOrderAt f z

lemma zaE.mono {f:ℂ → ℂ} {s t:Set ℂ}
    (h:zaE f t) (hst:s ⊆ t):zaE f s:=by
  intro z hz
  exact h z (hst hz)

/-- **Placeholder definition — valid only for simple poles.** The residue of `f` at `z₀`,defined
as the simple-pole limit `lim_{z → z₀} (z - z₀) · f z` (matching the convention of
`Phi_circ.residue` / `Phi_star.residue`). At a point of analyticity this is `0` and at a simple
pole it is the usual residue,but at a higher-order or essential singularity the limit diverges
and this returns a junk value.

A general complex residue (and the residue theorem) is planned for Mathlib but not yet available,
so results stated in terms of this `residue` are likely **not provable in full generality** with
the current API. This is a deliberate stopgap,to be replaced with the robust notion once the
Mathlib residue-theorem API lands. -/
noncomputable def residue (f:ℂ → ℂ) (z₀:ℂ):ℂ:=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀)*f z)

/-- The sum of residues of `f` over a region `S`,as a `tsum` over `S`. Points of analyticity
contribute `0`,so this is effectively the sum over the poles of `f` in `S`; when finitely many
poles lie in `S` the `tsum` equals the finite sum of their residues,regardless of `|S|`. (With
infinitely many poles,summability must be assumed for the value to be meaningful.) -/
noncomputable def zay (f:ℂ → ℂ) (S:Set ℂ):ℂ:=
  ∑' z:S,residue f z

lemma zbf {f:ℂ → ℂ} {p c:ℂ}
    (h:Filter.Tendsto (fun z ↦ (z - p)*f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p=c:=by
  unfold residue
  exact h.limUnder_eq

lemma zhn {f:ℂ → ℂ} {p:ℂ} (hf:AnalyticAt ℂ f p) :
    residue f p=0:=by
  apply zbf
  have hsub:Filter.Tendsto (fun z:ℂ ↦ z - p) (nhdsWithin p {p}ᶜ) (nhds 0):=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf' : Filter.Tendsto f (nhdsWithin p {p}ᶜ) (nhds (f p)):=
    hf.continuousAt.continuousWithinAt.tendsto
  simpa using hsub.mul hf'

lemma zfW {f:ℂ → ℂ} {p:ℂ}
    (hf:MeromorphicAt f p) (hord:meromorphicOrderAt f p=(-1:ℤ)) :
    (f - (fun z ↦ residue f p/(z - p))) =O[nhdsWithin p {p}ᶜ] (1:ℂ → ℂ):=by
  obtain ⟨g,hg_analytic,hg_ne,hg_eq⟩:=(meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres:residue f p=g p:=
    zbf (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p)*f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq,self_mem_nhdsWithin] with z hz hz_ne
        simp [hz,sub_ne_zero.mpr hz_ne]).symm)
  have hdslope:(fun z ↦ (z - p)⁻¹*(g z - g p)) =O[nhdsWithin p {p}ᶜ] (1:ℂ → ℂ):=by
    have hcont:ContinuousAt (dslope g p) p:=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig:dslope g p =O[nhds p] (1:ℂ → ℂ):=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne:dslope g p =O[nhdsWithin p {p}ᶜ] (1:ℂ → ℂ):=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f:=g) (a:=p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq,self_mem_nhdsWithin] with z hz hz_ne
  simp [hz,hres,div_eq_mul_inv,sub_eq_add_neg]; ring

-- If two functions `f g:ℂ → ℂ` agree on a `codiscreteWithin R` full set,and `φ:ℝ → ℂ` is
-- an analytic non-constant path mapping `[a,b]` into `R`,then `∫ f(φ x) dx = ∫ g(φ x) dx`.
-- (a.e. agreement along the preimage suffices for interval integrals)
private lemma zcu
    {f g:ℂ → ℂ} {R:Set ℂ}
    (heq : {s:ℂ | f s=g s} ∈ Filter.codiscreteWithin R)
    {a b:ℝ} {p:ℝ → ℂ}
    (hp_an:AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b,¬Filter.EventuallyConst p (nhds x))
    (hp_maps:Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b,f (p x) = ∫ x in a..b,g (p x):=by
  refine intervalIntegral.integral_congr_ae_restrict (μ:=volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x:ℝ | f (p x)=g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x,hx,rfl⟩; exact hp_maps hx) heq))

-- Under `zaE f U`,every point with strictly negative meromorphic order has order
-- exactly -1:the simple-pole hypothesis gives `(-1:ℤ)≤order`,negativity gives `order < 0`,
-- so the only integer fitting both is -1.
private lemma zcB
    {f:ℂ → ℂ} {U:Set ℂ} {p:ℂ}
    (hpU:p ∈ U)
    (hf_simple:zaE f U)
    (hpneg:meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p=(-1:ℤ):=by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple:(-1:ℤ)≤n:=WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg:n < 0:=by exact_mod_cast hpneg
  have hn1:n = -1:=by omega
  simp [hn1]

-- At a simple pole `p` of `f` inside `U`,the residue of the meromorphic normal form
-- `toMeromorphicNFOn f U` equals the residue of `f`. The two functions agree on a punctured
-- neighborhood of `p` (by definition of the normal form),so their `(z - p) * ·` limits coincide.
private lemma zfL
    {f:ℂ → ℂ} {U:Set ℂ} {p:ℂ}
    (hpU:p ∈ U)
    (hf_mero:MeromorphicOn f U)
    (hf_simple:zaE f U)
    (hpneg:meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p=residue f p:=by
  have hmero:MeromorphicAt f p:=hf_mero p hpU
  have h_exists : ∃ c,Filter.Tendsto (fun z:ℂ ↦ (z - p)*f z) (nhdsWithin p ({p}ᶜ)) (nhds c):=by
    have hmul_mero:MeromorphicAt (fun z:ℂ ↦ (z - p)*f z) p:=
      (by fun_prop:MeromorphicAt (fun z:ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg:0 ≤ meromorphicOrderAt (fun z:ℂ ↦ (z - p)*f z) p:=by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p)*f) p
      rw [meromorphicOrderAt_mul (by fun_prop:MeromorphicAt (fun z:ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        zcB hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto:Filter.Tendsto (fun z:ℂ ↦ (z - p)*f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)):=by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p)*toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p)*f z):=by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact zbf
    (h_tendsto.congr' h_eq.symm)

-- Non-constancy of horizontal paths `x ↦ x+h*I`.
private lemma zeA (h:ℝ) (x:ℝ) :
    ¬Filter.EventuallyConst (fun r:ℝ ↦ (r:ℂ)+(h:ℂ)*Complex.I) (nhds x):=by
  intro hc
  obtain ⟨c,hc⟩:=Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath:HasDerivAt (fun r:ℝ ↦ (r:ℂ)+(h:ℂ)*Complex.I) 1 x:=by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((h:ℂ)*Complex.I)
  have hconst:HasDerivAt (fun r:ℝ ↦ (r:ℂ)+(h:ℂ)*Complex.I) 0 x:=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)

-- Non-constancy of vertical paths `y ↦ r+y*I`.
lemma zgM (r:ℝ) (x:ℝ) :
    ¬Filter.EventuallyConst (fun y:ℝ ↦ (r:ℂ)+(y:ℂ)*Complex.I) (nhds x):=by
  intro hc
  obtain ⟨c,hc⟩:=Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath:HasDerivAt (fun y:ℝ ↦ (r:ℂ)+(y:ℂ)*Complex.I) Complex.I x:=by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=x)).mul_const Complex.I).const_add (r:ℂ)
  have hconst:HasDerivAt (fun y:ℝ ↦ (r:ℂ)+(y:ℂ)*Complex.I) 0 x:=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)

-- Helper for horizontal integral congruence on codiscrete set
private lemma zbJ {f g:ℂ → ℂ} {R:Set ℂ} {a b c:ℝ}
    (h_eq : {s:ℂ | f s=g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b,(↑x + ↑c*Complex.I) ∈ R) :
    HIntegral f a b c=HIntegral g a b c:=by
  unfold HIntegral
  exact zcu h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ zeA c x) hmaps

-- Helper for vertical integral congruence on codiscrete set
private lemma zbV {f g:ℂ → ℂ} {R:Set ℂ} {c a b:ℝ}
    (h_eq : {s:ℂ | f s=g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b,(↑c + ↑y*Complex.I) ∈ R) :
    VIntegral f c a b=VIntegral g c a b:=by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact zcu h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ zgM c x) hmaps

-- At the boundary,`f` and its normal-form representative differ only at a discrete set
-- of poles,so their boundary integrals coincide.
private lemma zfv {f:ℂ → ℂ} {z w:ℂ}
    (f_mero:MeromorphicOn f (Rectangle z w)) :
    zad f z w=zad (toMeromorphicNFOn f (Rectangle z w)) z w:=by
  classical
  let R:Set ℂ:=Rectangle z w
  let fNF:ℂ → ℂ:=toMeromorphicNFOn f R
  have h_eq : {s:ℂ | f s=fNF s} ∈ Filter.codiscreteWithin R:=by
    simpa [Filter.EventuallyEq,Filter.Eventually,fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f:=f) (U:=R) f_mero)
  have hbot:=zbJ h_eq (by simpa [R] using! zeM z w)
  have htop:=zbJ h_eq (by simpa [R] using! zeO z w)
  have hright:=zbV h_eq (by simpa [R] using! zeP z w)
  have hleft:=zbV h_eq (by simpa [R] using! zeN z w)
  unfold zad; congr 1; unfold zab
  rw [hbot,htop,hright,hleft]

private lemma zcH {R:Set ℂ} {polesFin:Finset ℂ} {c:ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin,c p/(s - p)) R:=by
  intro x _
  refine MeromorphicAt.fun_sum (G:=fun p s ↦ c p/(s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))

private lemma zcU
    {f:ℂ → ℂ} {polesFin:Finset ℂ} {x:ℂ}
    (h_nf:MeromorphicNFAt f x)
    (hxnp:x ∉ polesFin)
    (hxneg:0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin,residue f p/(s - p)) x:=by
  have h_f_analytic:AnalyticAt ℂ f x:=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic:AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin,residue f p/(s - p)) x:=by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp:x ≠ p:=by
      intro heq
      subst heq
      exact hxnp hp
    have:AnalyticAt ℂ (fun z:ℂ ↦ residue f p/(z - p)) x:=by
      fun_prop (disch:=exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic

private lemma zeQ
    {f:ℂ → ℂ} {polesFin:Finset ℂ} {p:ℂ}
    (hpFin:p ∈ polesFin)
    (h_mero:MeromorphicAt f p)
    (h_ord:meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin,residue f q/(s - q)) p:=by
  have hcore:(f - fun z ↦ residue f p/(z - p)) =O[nhdsWithin p ({p}ᶜ)] (1:ℂ → ℂ):=by
    exact zfW h_mero h_ord
  let rest:ℂ → ℂ:=fun z ↦ ∑ q ∈ polesFin.erase p,residue f q/(z - q)
  have hrest_cont:ContinuousAt rest p:=by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq:p - q ≠ 0:=sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont:ContinuousAt (fun z:ℂ ↦ residue f q/(z - q)) p:=by
      fun_prop (disch:=exact hpq)
    exact h_cont
  have hrest:rest =O[nhdsWithin p ({p}ᶜ)] (1:ℂ → ℂ):=by
    have hbig:rest =O[nhds p] (1:ℂ → ℂ):=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big:(f - fun s ↦ ∑ q ∈ polesFin,residue f q/(s - q)) =O[nhdsWithin p ({p}ᶜ)] (1:ℂ → ℂ):=by
    have htmp:(fun z:ℂ ↦ (f z - residue f p/(z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1:ℂ → ℂ):=
      hcore.sub hrest
    have hdecomp:(f - fun s ↦ ∑ q ∈ polesFin,residue f q/(s - q)) =
        (fun z:ℂ ↦ (f z - residue f p/(z - p)) - rest z):=by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s:=polesFin) (f:=fun q ↦ residue f q/(z - q)) hpFin]
      simp [sub_eq_add_neg,add_assoc,add_comm]
    simpa [hdecomp,rest] using htmp
  by_contra hneg
  have hnorm:Filter.Tendsto (fun z:ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin,residue f q/(s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop:=by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le

private lemma zcn {f:ℂ → ℂ} {z w:ℂ}
    (f_mero:MeromorphicOn f (Rectangle z w))
    (f_simple_poles:zaE f (Rectangle z w))
    (f_poles_finite:(Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    zaf (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset,residue (toMeromorphicNFOn f (Rectangle z w)) p/(s - p)) (Rectangle z w)) (Rectangle z w):=by
  classical
  let R:=Rectangle z w
  let poles:=R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin:=f_poles_finite.toFinset
  let fNF:=toMeromorphicNFOn f R
  let principalPart:=fun s ↦ ∑ p ∈ polesFin,residue fNF p/(s - p)
  let holoPart:=toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero:MeromorphicOn fNF R:=by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f:=f) (U:=R)).meromorphicOn
  have h_principalPart_mero:MeromorphicOn principalPart R:=zcH
  have h_raw_mero:MeromorphicOn (fNF - principalPart) R:=h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg:0 ≤ meromorphicOrderAt (fNF - principalPart) x:=by
    by_cases hxp:x ∈ poles
    · have hpFin:x ∈ polesFin:=by simpa [polesFin,poles] using hxp
      have hord:meromorphicOrderAt f x=(-1:ℤ):=
        zcB hxp.1 f_simple_poles hxp.2
      have hordNF:meromorphicOrderAt fNF x=(-1:ℤ):=by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f:=f) (U:=R) f_mero hxp.1)]
        exact hord
      exact zeQ hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp:x ∉ polesFin:=by
        intro h
        exact hxp (by simpa [polesFin,poles] using h)
      have h_fNF_nonneg:0 ≤ meromorphicOrderAt fNF x:=by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f:=f) (U:=R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx,hxneg⟩
      have h_fNF_nf:MeromorphicNFAt fNF x:=by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f:=f) (U:=R) hx)
      exact (zcU h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf:MeromorphicNFAt holoPart x:=by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f:=fNF - principalPart) (U:=R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x:=by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f:=fNF - principalPart) (U:=R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt

-- Since no poles lie on the boundary of the rectangle,the principal part is continuous
-- on the boundary and therefore integrable.
private lemma zfi {f:ℂ → ℂ} {z w:ℂ}
    (f_no_poles_boundary:Disjoint (zag z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite:(Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    zak (fun s ↦ ∑ p ∈ f_poles_finite.toFinset,residue (toMeromorphicNFOn f (Rectangle z w)) p/(s - p)) z w:=by
  classical
  let R:=Rectangle z w
  let poles:=R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin:=f_poles_finite.toFinset
  let fNF:=toMeromorphicNFOn f R
  let principalPart:=fun s ↦ ∑ p ∈ polesFin,residue fNF p/(s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp:s ≠ p:=fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin,poles] using hp:p ∈ poles).2) (hsp ▸ hs)
  have:ContinuousAt (fun z:ℂ ↦ residue fNF p/(z - p)) s:=by
    fun_prop (disch:=exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

private lemma zfx {z w p:ℂ}
    (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    (hpR:p ∈ Rectangle z w) (hpnot:p ∉ zag z w) :
    Rectangle z w ∈ nhds p:=by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left:z.re < p.re:=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [zag,hEq,hpR.2.2.1,hpR.2.2.2,zIm_le_wIm,mem_reProdIm])
  have hp_re_right:p.re < w.re:=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [zag,hEq,hpR.2.2.1,hpR.2.2.2,zIm_le_wIm,mem_reProdIm])
  have hp_im_left:z.im < p.im:=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [zag,hEq,hpR.1,hpR.2.1,zRe_le_wRe,mem_reProdIm])
  have hp_im_right:p.im < w.im:=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [zag,hEq,hpR.1,hpR.2.1,zRe_le_wRe,mem_reProdIm])
  rw [zaV,mem_reProdIm,Set.uIoo_of_le zRe_le_wRe,Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left,hp_re_right⟩,⟨hp_im_left,hp_im_right⟩⟩

private lemma zgE {z w:ℂ} {S:Finset ℂ}
    (hS_disjoint:Disjoint (zag z w) S) (c:ℂ → ℂ) :
    zak (fun s ↦ ∑ p ∈ S,c p/(s - p)) z w:=by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp:s ≠ p:=fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have:ContinuousAt (fun z:ℂ ↦ c p/(z - p)) s:=by
    fun_prop (disch:=exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

-- The integral of a sum of simple pole terms `c p/(s - p)` along the boundary of the rectangle
-- equals the sum of the coefficients `c p` for all points `p` in the interior.
private lemma zfu {z w:ℂ} (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    {S:Finset ℂ} (hS_subset:(S:Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint:Disjoint (zag z w) S)
    (c:ℂ → ℂ) :
    zad (fun s ↦ ∑ p ∈ S,c p/(s - p)) z w = ∑ p ∈ S,c p:=by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ),S' ⊆ S → zak (fun s ↦ ∑ p ∈ S',c p/(s - p)) z w:=by
    intro S' hS'
    exact zgE (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p:ℂ},p ∈ S → zad (fun s ↦ c p/(s - p)) z w=c p:=
    fun {p} hp => zbU zRe_le_wRe zIm_le_wIm
      (zfx zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ),S' ⊆ S →
        zad (fun s ↦ ∑ p ∈ S',c p/(s - p)) z w =
          ∑ p ∈ S',c p:=by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [zad,zab,HIntegral,VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin,hSsub⟩:=Finset.insert_subset_iff.mp hS'
      have hterm_border :
          zak (fun s ↦ c a/(s - a)) z w:=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S',c p/(s - p)) =
            (fun s ↦ c a/(s - a)) +
              (fun s ↦ ∑ p ∈ S',c p/(s - p)):=by
        funext s; simp [Finset.sum_insert,ha]
      have h_add_primed :
          zad ((fun s ↦ c a/(s - a))+(fun s ↦ ∑ p ∈ S',c p/(s - p))) z w =
            zad (fun s ↦ c a/(s - a)) z w +
              zad (fun s ↦ ∑ p ∈ S',c p/(s - p)) z w:=by
        unfold zad
        rw [zak.add hterm_border (h_partial_border S' hSsub),smul_add]
      rw [hfun,h_add_primed,h_term_integral haFin,ih hSsub,Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)

-- Splits the integral of `fNF` into the integral of its holomorphic part and its principal part.
private lemma zgH {f:ℂ → ℂ} {z w:ℂ}
    (f_mero:MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary:Disjoint (zag z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite:(Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles:zaE f (Rectangle z w)) :
    zad (toMeromorphicNFOn f (Rectangle z w)) z w =
      zad (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset,residue (toMeromorphicNFOn f (Rectangle z w)) p/(s - p)) (Rectangle z w)) z w +
      zad (fun s ↦ ∑ p ∈ f_poles_finite.toFinset,residue (toMeromorphicNFOn f (Rectangle z w)) p/(s - p)) z w:=by
  let R:Set ℂ:=Rectangle z w
  let poles:Set ℂ:=R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin:Finset ℂ:=f_poles_finite.toFinset
  let fNF:ℂ → ℂ:=toMeromorphicNFOn f R
  let principalPart:ℂ → ℂ:=fun s ↦ ∑ p ∈ polesFin,residue fNF p/(s - p)
  let holoPart:ℂ → ℂ:=toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border:zak holoPart z w:=
    (zcn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart+principalPart) (zag z w):=by
    intro s hs
    have hsR:s ∈ R:=zaH z w hs
    have hsnp:s ∉ poles:=fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic:AnalyticAt ℂ (fNF - principalPart) s:=by
      have h_fNF_nonneg:0 ≤ meromorphicOrderAt fNF s:=by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f:=f) (U:=R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR,hsneg⟩
      exact zcU
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f:=f) (U:=R) hsR)
        (fun h => hsnp (by simpa [polesFin,poles] using h))
        h_fNF_nonneg
    have hs_eq:holoPart s=(fNF - principalPart) s:=by
      rw [show holoPart=toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero:MeromorphicOn fNF R:=by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f:=f) (U:=R)).meromorphicOn
      have hf_sub_mero:MeromorphicOn (fNF - principalPart) R:=
        h_fNF_mero.sub zcH
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f:=fNF - principalPart) (U:=R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s=(fNF - principalPart) s+principalPart s:=by simp
      _=holoPart s+principalPart s:=by rw [← hs_eq]
  rw [zbO h_fNF_eq,zad,
    zak.add h_holoPart_border
      (zfi f_no_poles_boundary f_poles_finite),smul_add]

/-- The Residue Theorem on a rectangle for functions with simple poles. -/
lemma zgT {f:ℂ → ℂ} {z w:ℂ}
    (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
    (f_mero:MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary:Disjoint (zag z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite:(Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles:zaE f (Rectangle z w)) :
    zad f z w=zay f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}):=by
  let R:Set ℂ:=Rectangle z w
  let poles:Set ℂ:=R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin:Finset ℂ:=f_poles_finite.toFinset
  let fNF:ℂ → ℂ:=toMeromorphicNFOn f R
  let principalPart:ℂ → ℂ:=fun s ↦ ∑ p ∈ polesFin,residue fNF p/(s - p)
  let holoPart:ℂ → ℂ:=toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr:zay f poles=zay fNF poles:=by
    rw [zay,zay]
    apply tsum_congr
    intro p
    exact (zfL p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral:zad principalPart z w=zay fNF poles:=by
    have h_sum:zad principalPart z w = ∑ p ∈ polesFin,residue fNF p:=by
      apply zfu zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin,poles,R] at hp
        simp only [Finset.mem_coe,Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles:poles = ↑polesFin:=by
      dsimp [poles,polesFin,R]
      exact f_poles_finite.coe_toFinset.symm
    rw [zay,h_eq_poles,
      tsum_fintype (f:=fun p:(polesFin:Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    zad f z w=zad fNF z w:=zfv f_mero
    _=zad holoPart z w+zad principalPart z w:=
      zgH f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _=0+zay fNF poles:=by
      rw [h_principalPart_integral]
      rw [zad,
        (zcn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _=zay fNF poles:=by simp
    _=zay f poles:=h_residue_congr.symm

lemma zho {F:ℂ → ℂ} {s:ℂ}
    (hs_mero:MeromorphicAt F s) (hs_not_pole:0 ≤ meromorphicOrderAt F s) :
    residue F s=0:=by
  apply zbf
  obtain ⟨c,hc⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg hs_mero hs_not_pole
  have hsub:Filter.Tendsto (fun z:ℂ ↦ z - s) (nhdsWithin s {s}ᶜ) (nhds 0):=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc

lemma zhp {F:ℂ → ℂ} {Rn S2 P:Set ℂ}
    (h_set_eq:Rn ∩ P=S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2,s ∉ P → residue F s=0) :
    zay F (Rn ∩ P)=zay F S2:=by
  rw [zay,zay,tsum_subtype,tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2:s ∈ S2
  · by_cases hs_pole:s ∈ P
    · have hs_rect_pole:s ∈ Rn ∩ P:=h_set_eq.symm ▸ ⟨hs_S2,hs_pole⟩
      simp [hs_S2,hs_rect_pole]
    · have hs_not_rect_pole:s ∉ Rn ∩ P:=fun hs => hs_pole hs.2
      have hres0:residue F s=0:=h_residue_zero s hs_S2 hs_pole
      simp [hs_S2,hs_not_rect_pole,hres0]
  · have hs_not_rect_pole:s ∉ Rn ∩ P:=fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2,hs_not_rect_pole]

end

section
open Asymptotics Complex ComplexConjugate Topology Filter Real MeasureTheory Set

open scoped Interval

/- TODO:move to general section. -/
lemma zgO (L₁ L₂:ℂ) (f:ℝ → ℂ) (h : ∀ᶠ T in atTop,f T=0)
    (h' : Tendsto f atTop (𝓝 (L₂ - L₁))):L₁=L₂:=by
  rw [← zero_add L₁,← @eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (EventuallyEq.tendsto h) h'

/- TODO:Move this to general section. -/
lemma zbR {σ σ' : ℝ} {f:ℂ → ℂ}
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (htop:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atTop (𝓝 0))
    (hleft:Integrable (fun (y:ℝ) ↦ f (σ+y*I)))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    Tendsto (fun (T:ℝ) ↦ zab f (σ - I*T) (σ' + I*T)) atTop
      (𝓝 (zai f σ' - zai f σ)):=by
  simp only [zab,sub_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,
    mul_zero,sub_self,sub_zero,add_re,add_zero,sub_im,mul_im,one_mul,zero_add,zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (zai _ _),← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma zgL {σ σ' : ℝ} {f:ℂ → ℂ}
    (hf:zaf f ([[σ,σ']] ×ℂ univ))
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (htop:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atTop (𝓝 0))
    (hleft:Integrable (fun (y:ℝ) ↦ f (σ+y*I)))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    zai f σ=zai f σ':=by
  refine zgO _ _ _ (univ_mem' fun _ ↦ ?_)
    (zbR hbot htop hleft hright)
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1,trivial⟩)

lemma zda
    {σ σ' : ℝ} {f:ℂ → ℂ} {p:ℂ} (hσ:σ < p.re ∧ p.re < σ')
    (hf:zaf f (Icc σ σ' ×ℂ univ \ {p}))
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (htop :
      Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atTop (𝓝 0))
    (hleft:Integrable (fun (y:ℝ) ↦ f (σ+y*I)))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    ∀ᶠ (c:ℝ) in 𝓝[>] 0,zai f σ' - zai f σ =
    zab f (-c - c*I+p) (c+c*I+p):=by
  have:Icc σ σ' ×ℂ univ ∈ 𝓝 p:=by
    rw [← mem_interior_iff_mem_nhds,Complex.interior_reProdIm,interior_Icc,interior_univ]
    refine ⟨⟨?_,?_⟩,trivial⟩ <;> linarith
  obtain ⟨c',hc'0,hc'⟩:=((nhds_hasBasis_square p).1 _).mp this
  filter_upwards [Ioo_mem_nhdsGT hc'0] with c ⟨hc0,hcc'⟩
  have hsub:Square p c ⊆ Icc σ σ' ×ℂ univ:=(zby hc0 hcc'.le).trans hc'
  apply tendsto_nhds_unique (zbR hbot htop hleft hright)
  apply Filter.EventuallyEq.tendsto
  filter_upwards [Filter.Ioi_mem_atTop ((c - p.im) ⊔ (c+p.im))] with y hy
  have:c - p.im < y ∧ c+p.im < y:=sup_lt_iff.mp hy
  have:c+σ≤p.re:=by simpa using (hsub ⟨left_mem_uIcc,left_mem_uIcc⟩).1.1
  have:c+p.re ≤ σ':=by simpa using (hsub ⟨right_mem_uIcc,right_mem_uIcc⟩).1.2
  apply zbS
  · simpa using ⟨by linarith,by linarith,by linarith⟩
  · exact zbg p (ne_of_gt hc0)
  · apply zbc <;> simpa using by linarith
  · refine hf.mono (Set.sdiff_subset_sdiff ?_ subset_rfl)
    simpa [Rectangle,uIcc_of_lt (hσ.1.trans hσ.2)] using! fun x ⟨hx,_⟩ ↦ ⟨hx,trivial⟩

/-- Truncated contour shift through a simple pole. The left vertical side stays as the
symmetric truncation; only the right vertical side is required to be Bochner integrable. -/
theorem zcX
    {σ σ' : ℝ} {f:ℂ → ℂ} {p A:ℂ} (hσ:σ < p.re ∧ p.re < σ')
    (hf:zaf f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole:(f - (fun s ↦ A/(s - p))) =O[𝓝[≠] p] (1:ℂ → ℂ))
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (htop:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atTop (𝓝 0))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    Tendsto (fun T:ℝ ↦ (1/(2*π*I):ℂ) • VIntegral f σ (-T) T)
      atTop (𝓝 (zac f σ' - A)):=by
  have hrect : ∀ᶠ T:ℝ in atTop,
      zad f ((σ:ℂ) - I*(T:ℂ)) ((σ' : ℂ)+I*(T:ℂ))=A:=by
    filter_upwards [eventually_gt_atTop (|p.im| + 1)] with T hT
    have hTabs : |p.im| < T:=by linarith
    have hTpos:0 < T:=lt_of_le_of_lt (abs_nonneg p.im) hTabs
    refine zdu ?_ ?_ ?_ ?_ hpole
    · simp [le_of_lt (hσ.1.trans hσ.2)]
    · simp only [sub_im,ofReal_im,mul_im,I_re,zero_mul,I_im,ofReal_re,one_mul,
        zero_add,zero_sub,add_im]
      linarith
    · rw [zaV]
      simp only [mem_reProdIm,sub_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,
        mul_zero,sub_self,sub_zero,add_re,add_zero,sub_im,mul_im,one_mul,zero_add,
        zero_sub,add_im]
      constructor
      · rw [uIoo_of_lt (hσ.1.trans hσ.2)]
        exact ⟨hσ.1,hσ.2⟩
      · rw [uIoo_of_lt (by linarith)]
        exact abs_lt.mp hTabs
    · refine hf.mono (sdiff_subset_sdiff ?_ subset_rfl)
      intro z hz
      rw [Rectangle] at hz
      simp only [sub_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,
        sub_self,sub_zero,add_re,add_zero,uIcc_of_le (le_of_lt (hσ.1.trans hσ.2)),
        mem_reProdIm] at hz
      exact ⟨hz.1,trivial⟩
  have hleft_eq : ∀ᶠ T:ℝ in atTop,
      (1/(2*π*I):ℂ) • VIntegral f σ (-T) T =
        (1/(2*π*I):ℂ) • HIntegral f σ σ' (-T) -
          (1/(2*π*I):ℂ) • HIntegral f σ σ' T +
          (1/(2*π*I):ℂ) • VIntegral f σ' (-T) T - A:=by
    filter_upwards [hrect] with T hT
    have hT' : (1/(2*π*I):ℂ) •
        zab f ((σ:ℂ) - I*(T:ℂ)) ((σ' : ℂ)+I*(T:ℂ))=A:=by
      simpa [zad] using hT
    calc
      (1/(2*π*I):ℂ) • VIntegral f σ (-T) T
          = (1/(2*π*I):ℂ) • HIntegral f σ σ' (-T) -
              (1/(2*π*I):ℂ) • HIntegral f σ σ' T +
              (1/(2*π*I):ℂ) • VIntegral f σ' (-T) T -
              (1/(2*π*I):ℂ) •
                zab f ((σ:ℂ) - I*(T:ℂ)) ((σ' : ℂ)+I*(T:ℂ)):=by
            simp only [zab,sub_re,ofReal_re,mul_re,I_re,zero_mul,I_im,
              ofReal_im,mul_zero,sub_self,sub_zero,sub_im,mul_im,one_mul,zero_add,
              zero_sub,add_re,add_zero,add_im]
            module
      _=(1/(2*π*I):ℂ) • HIntegral f σ σ' (-T) -
              (1/(2*π*I):ℂ) • HIntegral f σ σ' T +
              (1/(2*π*I):ℂ) • VIntegral f σ' (-T) T - A:=by
            rw [hT']
  have hbotT :
      Tendsto (fun T:ℝ ↦ (1/(2*π*I):ℂ) • HIntegral f σ σ' (-T))
        atTop (𝓝 0):=by
    simpa [HIntegral] using
      (hbot.comp tendsto_neg_atTop_atBot).const_smul (1/(2*π*I):ℂ)
  have htopT :
      Tendsto (fun T:ℝ ↦ (1/(2*π*I):ℂ) • HIntegral f σ σ' T)
        atTop (𝓝 0):=by
    simpa [HIntegral] using htop.const_smul (1/(2*π*I):ℂ)
  have hrightT :
      Tendsto (fun T:ℝ ↦ (1/(2*π*I):ℂ) • VIntegral f σ' (-T) T)
        atTop (𝓝 (zac f σ')):=by
    simpa [VIntegral,zac,zai] using
      ((intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul
        I).const_smul (1/(2*π*I):ℂ)
  have hA:Tendsto (fun _:ℝ => A) atTop (𝓝 A):=tendsto_const_nhds
  have hsum:=((hbotT.sub htopT).add hrightT).sub hA
  have hleft_eq_symm:=hleft_eq.mono (fun _ hT => hT.symm)
  simpa [sub_eq_add_neg,add_assoc] using (hsum.congr' hleft_eq_symm)

/-- Set-integral form of `zcX`,normalized
as `(2π)⁻¹ ∫ f(σ+it) dt`. -/
theorem zhq
    {σ σ' : ℝ} {f:ℂ → ℂ} {p A:ℂ} (hσ:σ < p.re ∧ p.re < σ')
    (hf:zaf f (Icc σ σ' ×ℂ univ \ {p}))
    (hpole:(f - (fun s ↦ A/(s - p))) =O[𝓝[≠] p] (1:ℂ → ℂ))
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (htop:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atTop (𝓝 0))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    Tendsto (fun T:ℝ ↦ (1/(2*π):ℂ) * ∫ t in Set.Ioo (-T) T,
        f (σ+t*I)) atTop (𝓝 (zac f σ' - A)):=by
  have hbase:=zcX hσ hf hpole hbot htop hright
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [VIntegral]
  rw [intervalIntegral.integral_of_le (by linarith : -T≤T),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp only [smul_eq_mul]
  field_simp [Complex.I_ne_zero,Real.pi_ne_zero]

lemma zds {σ σ' T:ℝ} {f:ℂ → ℂ}
    (htop:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atTop (𝓝 0))
    (hleft:Integrable (fun (y:ℝ) ↦ f (σ+y*I)))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    Tendsto (fun (U:ℝ) ↦ zab f (σ+I*T) (σ' + I*U)) atTop
      (𝓝 (zaR f σ σ' T)):=by
  have h_re  (s:ℝ) (t:ℝ):(s+I*t).re = s:=by simp
  have h_im  (s:ℝ) (t:ℝ):(s+I*t).im=t:=by simp
  have hbot:Tendsto (fun (_:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+T*I)) atTop
      (𝓝 <| ∫ (x:ℝ) in σ..σ',f (x+T*I)):=by exact tendsto_const_nhds
  have hvert (s:ℝ) (int:Integrable (fun (y:ℝ) ↦ f (s+y*I))) :
      Tendsto (fun (U:ℝ) ↦ I * ∫ (y:ℝ) in T..U,f (s+y*I)) atTop
        (𝓝 <| I * ∫ (y:ℝ) in Ioi T,f (s+y*I)):=by
    exact (intervalIntegral_tendsto_integral_Ioi T int.restrict tendsto_id).const_smul I
  have:=((hbot.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  simpa only [zab,zaR,h_re,h_im,sub_zero,
    ← integral_Ici_eq_integral_Ioi]

lemma zdr {σ σ' T:ℝ} {f:ℂ → ℂ}
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (hleft:Integrable (fun (y:ℝ) ↦ f (σ+y*I)))
    (hright:Integrable (fun (y:ℝ) ↦ f (σ' + y*I))) :
    Tendsto (fun (U:ℝ) ↦ zab f (σ - I*U) (σ' - I*T)) atTop
      (𝓝 (- zaL f σ σ' T)):=by
  have h_re  (s:ℝ) (t:ℝ):(s  - I*t).re = s:=by simp
  have h_im  (s:ℝ) (t:ℝ):(s  - I*t).im = -t:=by simp
  have hbot' :
      Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x - y*I)) atTop (𝓝 0):=by
    convert (hbot.comp tendsto_neg_atTop_atBot) using 1
    ext; simp only [Function.comp_apply,ofReal_neg,neg_mul]; rfl
  have htop:Tendsto (fun (_:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x - T*I)) atTop
      (𝓝 <| ∫ (x:ℝ) in σ..σ',f (x - T*I)):=tendsto_const_nhds
  have hvert (s:ℝ) (int:Integrable (fun (y:ℝ) ↦ f (s+y*I))) :
      Tendsto (fun (U:ℝ) ↦ I * ∫ (y:ℝ) in -U..-T,f (s+y*I)) atTop
        (𝓝 <| I * ∫ (y:ℝ) in Iic (-T),f (s+y*I)):=by
    have:=(intervalIntegral_tendsto_integral_Iic (-T) int.restrict tendsto_id).const_smul I
    convert! (this.comp tendsto_neg_atTop_atBot) using 1
  have:=((hbot'.sub htop).add (hvert σ' hright)).sub (hvert σ hleft)
  rw [zero_sub] at this
  simp_rw [zab,zaL,HIntegral,VIntegral,h_re,h_im,ofReal_neg,neg_mul,
    neg_add_rev,neg_sub]
  have final :
      (((-∫ (x:ℝ) in σ..σ',f (↑x - ↑T*I)) +
          I * ∫ (y:ℝ) in Iic (-T),f (↑σ' + ↑y*I)) -
          I * ∫ (y:ℝ) in Iic (-T),f (↑σ + ↑y*I)) =
      (-(I * ∫ (y:ℝ) in Iic (-T),f (↑σ + ↑y*I)) +
        ((I * ∫ (y:ℝ) in Iic (-T),f (↑σ' + ↑y*I)) -
          ∫ (x:ℝ) in σ..σ',f (↑x - ↑T*I))):=by
    ring_nf
    congr
    ext
    ring_nf
  exact final ▸ this
--%\end{proof}

lemma zeK {a:ℝ → ℂ} {σ:ℝ} (σpos:0 < σ)
    (ha : ∀ (σ' : ℝ) (σ'' : ℝ) (_:0 < σ') (_:0 < σ''),a σ' = a σ'')
    (ha' : Tendsto a atTop (𝓝 0)):a σ=0:=by
  /-
  \begin{align*}
  \lim_{\sigma'\to\infty}a(\sigma) &= \lim_{\sigma'\to\infty}a(\sigma') \\
  &= 0
  \end{align*}
  -/
  have:=eventuallyEq_of_mem (mem_atTop σ) fun σ' h ↦ ha σ' σ (σpos.trans_le h) σpos
  exact tendsto_const_nhds_iff.mp (ha'.congr' this)

lemma zeL {a:ℝ → ℂ} {σ:ℝ} (σlt:σ ≤ -3/2)
    (ha : ∀ (σ' : ℝ) (σ'' : ℝ) (_:σ' ≤ -3/2) (_:σ'' ≤ -3/2),a σ' = a σ'')
    (ha' : Tendsto a atBot (𝓝 0)):a σ=0:=by
  /-
  \begin{align*}
    \lim_{\sigma'\to-\infty}a(\sigma) &= \lim_{\sigma'\to-\infty}a(\sigma') \\
    &= 0
  \end{align*}
  -/
  have:=eventuallyEq_of_mem (mem_atBot (-3/2)) fun σ' h ↦ ha σ' σ h σlt
  exact tendsto_const_nhds_iff.mp (ha'.congr' this)

lemma zcW {x:ℝ} (xpos:0 < x) (x_lt_one:x < 1)
    (C:ℝ) :
    Tendsto (fun (σ:ℝ) ↦ x^σ*C) atTop (𝓝 0):=by
  have:=Tendsto.mul_const C (tendsto_rpow_atTop_of_base_lt_one x (by linarith) x_lt_one)
  simpa only [rpow_eq_pow,zero_mul] using this

lemma zgF {x:ℝ} (x_gt_one:1 < x) (C:ℝ) :
    Tendsto (fun (σ:ℝ) ↦ x^σ*C) atBot (𝓝 0):=by
  have:=(zero_lt_one.trans x_gt_one)
  have h:=zcW (inv_pos.mpr this)
    (inv_lt_one_of_one_lt₀ x_gt_one) C
  convert (h.comp tendsto_neg_atBot_atTop) using 1
  ext; simp only [this.le,inv_rpow,Function.comp_apply,rpow_neg,inv_inv]

lemma Complex.cpow_eq_exp_log_ofReal (x:ℝ) (hx:0 < x) (y:ℂ) :
    (x:ℂ)^y=Complex.exp (Real.log x*y):=by
  simp [← Complex.cpow_eq_pow,Complex.cpow,hx.ne.symm,← Complex.ofReal_log hx.le]

-- TODO:move near `Complex.mul_cpow_ofReal_nonneg`
lemma Complex.cpow_neg_eq_inv_pow_ofReal_pos {a:ℝ} (ha:0 < a) (r:ℂ) :
    (a:ℂ)^(-r)=(a⁻¹:ℂ)^r:=by
  rw [cpow_neg,← Complex.inv_cpow]
  exact slitPlane_arg_ne_pi (Or.inl ha)

namespace Perron

variable {x σ σ' σ'' T:ℝ}

noncomputable abbrev f (x:ℝ):=fun (s:ℂ) ↦ x^s/(s*(s+1))

lemma f_mul_eq_f {x t:ℝ} (tpos:0 < t) (xpos:0 < x) (s:ℂ) :
    f t s*(x:ℂ)^(-s)=f (t/x) s:=by
  by_cases s_eq_zero:s=0
  · simp [f,s_eq_zero]
  by_cases s_eq_neg_one:s = -1
  · simp [f,s_eq_neg_one]
  field_simp [f,s_eq_zero,
    show s+1 ≠ 0 from fun hs ↦ add_eq_zero_iff_eq_neg.mp hs |> s_eq_neg_one]
  convert (Complex.mul_cpow_ofReal_nonneg tpos.le (inv_pos.mpr xpos).le s).symm using 2
  · convert Complex.cpow_neg_eq_inv_pow_ofReal_pos xpos s
    exact ofReal_inv x
  · norm_cast

lemma zaN (xpos:0 < x):zaf (f x) {0,-1}ᶜ:=by
  /- Composition of differentiabilities. -/
  unfold f
  simp_rw [Complex.cpow_def_of_ne_zero <| ofReal_ne_zero.mpr <| ne_of_gt xpos]
  apply DifferentiableOn.div
    <| DifferentiableOn.cexp <| DifferentiableOn.const_mul differentiableOn_id _
  · exact DifferentiableOn.mul differentiableOn_id
      <| DifferentiableOn.add_const _ differentiableOn_id
  · intro x hx
    obtain ⟨h0,h1⟩:=not_or.mp hx
    exact mul_ne_zero h0 <| add_ne_add_left 1 |>.mpr h1 |>.trans_eq (neg_add_cancel 1)

lemma zct (c:ℝ) (hc:0 < c) :
    0 < ∫ (t:ℝ),1/(c+t^2):=by
  have hfun_eq (t:ℝ):1/(c+t^2)=c⁻¹*(1+(c.sqrt⁻¹*t)^2)⁻¹:=by
    field_simp [hc.ne.symm]
    simp [hc.le]
    ring
  simp_rw [hfun_eq,integral_const_mul,
    Measure.integral_comp_mul_left (fun t ↦ (1+t^2)⁻¹) (a:=c.sqrt⁻¹)]
  simp [abs_eq_self.mpr <| Real.sqrt_nonneg c,
    mul_pos (inv_pos.mpr hc) <| mul_pos (sqrt_pos.mpr hc) Real.pi_pos]

lemma Integrable.one_div_const_add_sq (c:ℝ) (hc:0 < c) :
    Integrable fun (t:ℝ) ↦ 1/(c+t^2):=
  .of_integral_ne_zero (zct c hc).ne'

lemma zcr (c₁ c₂:ℝ) (c₁_pos:0 < c₁) (hle:c₁≤c₂) :
    0 < ∫ (t:ℝ),1/((c₁+t^2).sqrt*(c₂+t^2).sqrt):=by
  have c₂_pos:0 < c₂:=by linarith
  have hlower (t:ℝ) :
      1/(c₂+t^2)≤1/((c₁+t^2).sqrt*(c₂+t^2).sqrt):=by
    gcongr
    calc
      _≤(c₂+t^2).sqrt*(c₂+t^2).sqrt:=by gcongr
      _≤c₂+t^2:=by rw [← Real.sqrt_mul,sqrt_mul_self] <;> positivity
  have hupper (t:ℝ) :
      1/((c₁+t^2).sqrt*(c₂+t^2).sqrt)≤1/(c₁+t^2):=by
      gcongr
      calc
        _≥(c₁+t^2).sqrt*(c₁+t^2).sqrt:=by gcongr
        _≥c₁+t^2:=by rw [← Real.sqrt_mul,sqrt_mul_self] <;> positivity
  calc 0 < ∫ t,1/(c₂+t^2):=zct c₂ c₂_pos
       _ ≤ ∫ t,1/(Real.sqrt (c₁+t^2)*Real.sqrt (c₂+t^2)):=?_
  refine integral_mono (Integrable.one_div_const_add_sq c₂ c₂_pos) ?_ hlower
  apply MeasureTheory.Integrable.mono (g:=fun t:ℝ ↦ 1/(c₁+t^2))
    <| Integrable.one_div_const_add_sq c₁ c₁_pos
  · refine (measurable_const.div <| Measurable.mul ?_ ?_).aestronglyMeasurable <;>
      exact (measurable_const.add <| measurable_id'.pow_const 2).sqrt
  · refine ae_of_all _ (fun x ↦ ?_)
    repeat rewrite [norm_of_nonneg (by positivity)]
    exact hupper x

lemma zcq (c₁ c₂:ℝ) (c₁_pos:0 < c₁) (c₂_pos:0 < c₂) :
    0 < ∫ (t:ℝ),1/((c₁+t^2).sqrt*(c₂+t^2).sqrt):=by
  by_cases hc:c₁≤c₂
  · exact zcr c₁ c₂ c₁_pos hc
  · convert zcr c₂ c₁ c₂_pos (by linarith) using 4; rw [mul_comm]

lemma zcp:0 < ∫ (t:ℝ),1/((1+t^2).sqrt*(2+t^2).sqrt):=by
  /- This integral is between $\frac{1}{2}$ and $1$ of the integral of $\frac{1}{1+t^2}$,
  which is $\pi$. -/
  apply zcq <;> norm_num

lemma zcZ (xpos:0 < x) (σ_gt_one:1 < σ) :
    ‖zai (f x) σ‖ ≤
      x^σ * ∫ (t:ℝ),1/((1+t^2).sqrt*(2+t^2).sqrt):=by
  calc
    _ = ‖∫ (t:ℝ),x^(σ+t*I)/((σ+t*I)*(σ+t*I+1))‖:=?_
    _ ≤ ∫ (t:ℝ),‖x^(σ+t*I)/((σ+t*I)*(σ+t*I+1))‖:=
        norm_integral_le_integral_norm _
    _ = ∫ (t:ℝ),x^σ / ‖((σ+t*I)*(σ+t*I+1))‖:=?_
    _=x^σ * ∫ (t:ℝ),1/(‖σ+t*I‖ * ‖σ+t*I+1‖):=?_
    _≤x^σ * ∫ (t:ℝ),1/((1+t^2).sqrt*(2+t^2).sqrt):=
        mul_le_mul_of_nonneg_left ?_ (rpow_nonneg xpos.le _)
  · simp [zai]
  · simp [Complex.norm_cpow_eq_rpow_re_of_pos xpos]
  · simp [integral_const_mul,div_eq_mul_inv]
  · by_cases hint:Integrable fun (a:ℝ) ↦ 1/(‖σ+a*I‖ * ‖σ+a*I+1‖)
    swap
    · rw [integral_undef hint]; exact integral_nonneg <| fun t ↦ by positivity
    conv => rhs; rhs; intro a; rhs
    apply integral_mono hint
    · have:=zcp
      contrapose! this
      simp_rw [integral_undef this,le_rfl]
    rw [Pi.le_def]
    intro t
    gcongr <;> apply sqrt_le_sqrt
    · simp_rw [normSq_add_mul_I,add_le_add_iff_right,one_le_pow₀ σ_gt_one.le]
    · rw [add_right_comm,← ofReal_one,← ofReal_add,normSq_add_mul_I,add_le_add_iff_right]
      nlinarith
  rfl

lemma zgJ (xpos:0 < x) :
    ∃ C,∀ (σ:ℝ) (_:σ < -3/2),‖zac (f x) σ‖ ≤ C*x^σ:=by

  /- This proof is adapted from `zcZ` -/
  use 1/(2*π) *
    ‖(∫ (t:ℝ),1/((4⁻¹+t^2).sqrt*(4⁻¹+t^2).sqrt:ℂ))‖
  intro σ hσ
  simp only [zac,smul_eq_mul,norm_mul]
  rw [(by simp [Real.pi_pos.le] : ‖1/(2 * ↑π*I)‖ = 1/(2*π)),mul_assoc]
  apply (mul_le_mul_iff_right₀ (by simp [pi_pos])).mpr
  calc
    _ = ‖∫ (t:ℝ),x^(σ+t*I)/((σ+t*I)*(σ+t*I+1))‖:=?_
    _ ≤ ∫ (t:ℝ),‖x^(σ+t*I)/((σ+t*I)*(σ+t*I+1))‖:=
        norm_integral_le_integral_norm _
    _ = ∫ (t:ℝ),x^σ / ‖((σ+t*I)*(σ+t*I+1))‖:=?_
    _=x^σ * ∫ (t:ℝ),1/(‖σ+t*I‖ * ‖σ+t*I+1‖):=?_
    _≤x^σ * ∫ (t:ℝ),1/((4⁻¹+t^2).sqrt*(4⁻¹+t^2).sqrt):=?_
    _ ≤ _:=?_
  · simp [zai]
  · congr with t
    rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos xpos,add_re,ofReal_re,
      re_ofReal_mul,I_re,mul_zero,add_zero]
  · simp_rw [div_eq_mul_inv,integral_const_mul,one_mul,norm_mul]
  · gcongr x^σ * ?_
    by_cases hint:Integrable fun (a:ℝ) ↦ 1/(‖σ + ↑a*I‖ * ‖σ + ↑a*I+1‖)
    swap
    · rw [integral_undef hint]
      exact integral_nonneg <| fun t ↦ by simp only [Pi.zero_apply]; positivity
    apply integral_mono hint
    · have:=zcq (4⁻¹) (4⁻¹) (by norm_num) (by norm_num)
      contrapose! this
      simp_rw [integral_undef this,le_rfl]
    rw [Pi.le_def]
    intro t
    gcongr <;> apply sqrt_le_sqrt
    · rw [normSq_add_mul_I,add_le_add_iff_right]; ring_nf; nlinarith
    · rw [(by push_cast; ring:σ+t*I+1=ofReal (σ+1)+t*I),
        normSq_add_mul_I,add_le_add_iff_right]; ring_nf; nlinarith
  · rw [mul_comm]
    gcongr
    · have:0 ≤ ∫ (t:ℝ),1/(Real.sqrt (4⁻¹+t^2)*Real.sqrt (4⁻¹+t^2)):=
        by positivity
      rw [← norm_of_nonneg this,← Complex.norm_real]
      apply le_of_eq; congr; norm_cast

lemma map_conj (hx:0≤x) (s:ℂ):f x (conj s)=conj (f x s):=by
  simp only [f,map_div₀,map_mul,map_add,map_one]
  congr
  rw [cpow_conj,Complex.conj_ofReal]
  rw [Complex.arg_ofReal_of_nonneg hx]
  exact pi_ne_zero.symm

theorem zcv {x:ℝ} (xpos:0 < x) (σ' σ'' : ℝ) :
    (fun (σ,(y:ℝ)) ↦ f x (σ+y*I)) =Θ[𝓟 [[σ',σ'']] ×ˢ (atBot ⊔ atTop)]
    ((fun y ↦ 1/y^2) ∘ Prod.snd):=by
  set l:=𝓟 [[σ',σ'']] ×ˢ (atBot ⊔ atTop:Filter ℝ) with hl
  refine IsTheta.div (isTheta_norm_left.mp ?_) ?_
  · suffices (fun (σ,_y) ↦ |x| ^ σ) =Θ[l] fun _ ↦ (1:ℝ) by
      simpa [Complex.norm_cpow_of_ne_zero <| ofReal_ne_zero.mpr (ne_of_gt xpos),
        arg_ofReal_of_nonneg xpos.le] using this
    exact (continuousOn_const.rpow continuousOn_id fun _ _ ↦
        Or.inl <| ne_of_gt (abs_pos_of_pos xpos))
      |>.const_isThetaUniformlyOn_isCompact isCompact_uIcc (by norm_num)
      (fun i _ ↦ ne_of_gt <| rpow_pos_of_pos (abs_pos_of_pos xpos) _) _
  · have h_c {c:ℂ} : (fun (_:ℝ × ℝ) ↦ c) =o[l] Prod.snd:=by
      rewrite [hl,Filter.prod_sup,isLittleO_sup]
      exact ⟨zeF c _,zeG c _⟩
    have h_yI:(fun ((_σ,y):ℝ × ℝ) ↦ y*I) =Θ[l] Prod.snd:=
      IsTheta.of_norm_eventuallyEq_norm (by simp)
    have h_σ_yI:(fun (σy:ℝ × ℝ) ↦ σy.1+σy.2*I) =Θ[l] Prod.snd:=by
      refine IsLittleO.add_isTheta ?_ h_yI
      exact continuous_ofReal.continuousOn.const_isBigOUniformlyOn_isCompact isCompact_uIcc
        (by norm_num : ‖(1:ℂ)‖ ≠ 0) _ |>.trans_isLittleO h_c
    simp_rw [sq]; exact h_σ_yI.mul (h_σ_yI.add_isLittleO h_c)

theorem zeI {x:ℝ} (xpos:0 < x) (σ' σ'' : ℝ) :
    (fun (σ,(y:ℝ)) ↦ f x (σ+y*I)) =Θ[𝓟 (uIoc σ' σ'') ×ˢ (atBot ⊔ atTop)]
    fun (_,y) ↦ 1/y^2:=by
  refine (𝓟 (uIoc σ' σ'')).eq_or_neBot.casesOn (fun hbot ↦ by simp [hbot]) (fun _ ↦ ?_)
  have:NeBot (atBot (α:=ℝ) ⊔ atTop):=sup_neBot.mpr (Or.inl atBot_neBot)
  exact (zcv xpos σ' σ'').mono (by simpa using! Ioc_subset_Icc_self)

lemma isTheta (xpos:0 < x) :
    ((fun (y:ℝ) ↦ f x (σ+y*I)) =Θ[atBot] fun (y:ℝ) ↦ 1/y^2) ∧
    (fun (y:ℝ) ↦ f x (σ+y*I)) =Θ[atTop] fun (y:ℝ) ↦ 1/y^2:=
  isTheta_sup.mp <| zeH (zcv xpos σ σ) left_mem_uIcc

lemma isIntegrable (xpos:0 < x) (σ_ne_zero:σ ≠ 0) (σ_ne_neg_one:σ ≠ -1) :
    Integrable fun (t:ℝ) ↦ f x (σ+t*I):=by
  /- By \ref{zaN},$f$ is continuous,so it is integrable on any interval. -/
  have:Continuous (fun (y:ℝ) ↦ f x (σ+y*I)):=by
    refine (zaN xpos).continuousOn.comp_continuous (by continuity) fun x ↦
      not_or.mpr ?_
    simp [Complex.ext_iff,σ_ne_zero,σ_ne_neg_one]
  /- Also,$|f(x)| = \Theta(x^{-2})$ as $x\to\infty$,-/
  refine this.locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
    (univ_mem' fun y ↦ ?_) (isTheta xpos).2.isBigO ⟨Ioi 1,Ioi_mem_atTop 1,?_⟩
  · /- and $|f(-x)| = \Theta(x^{-2})$ as $x\to\infty$. -/
    change ‖f x (↑σ + ↑y*I)‖ = ‖f x (↑σ + ↑(-y)*I)‖
    have:(↑σ + ↑(-y)*I)=conj (↑σ + ↑y*I):=Complex.ext (by simp) (by simp)
    simp_rw [this,map_conj xpos.le,norm_conj]
  · /- Since $g(x)=x^{-2}$ is integrable on $[a,\infty)$ for any $a>0$,we conclude. -/
    refine integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num)
      (show (0:ℝ) < 1 by norm_num) |>.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0:(0:ℝ) < y:=(show (0:ℝ) < 1 by norm_num).trans hy
    change (y:ℝ)^(-2:ℝ)=1/y^2
    rw [eq_div_iff (pow_ne_zero 2 hy0.ne'),← rpow_natCast y 2,← rpow_add hy0]
    norm_num

theorem zco {x:ℝ} (xpos:0 < x) (σ' σ'' : ℝ) (μ:Measure ℝ)
    [IsLocallyFiniteMeasure μ] :
    (fun (y:ℝ) ↦ ∫ (σ:ℝ) in σ'..σ'',f x (σ+y*I) ∂μ) =O[atBot ⊔ atTop]
      fun y ↦ 1/y^2:=by
  let g:=fun ((σ,y):ℝ × ℝ) ↦ f x (σ+y*I)
  calc
    _ =Θ[atBot ⊔ atTop] fun (y:ℝ) ↦ ∫ (σ:ℝ) in uIoc σ' σ'',g (σ,y) ∂μ:=
        IsTheta.of_norm_eventuallyEq_norm <| univ_mem'
          fun _ ↦ intervalIntegral.norm_intervalIntegral_eq _ _ _ _
    _ =O[atBot ⊔ atTop] fun y ↦ 1/y^2:=
      (zeI xpos σ' σ'').isBigO.set_integral_isBigO
        (g:=fun x => 1/(x^2))
        measure_Ioc_lt_top

lemma zbG (xpos:0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun (t:ℝ) ↦ ∫ (σ:ℝ) in σ'..σ'',f x (σ+t*I)) atBot (𝓝 0):=by

  have hcast:(fun (y:ℝ) ↦ 1/y^2) =ᶠ[atBot] fun y ↦ (-y)^(-2:ℝ):=by
    filter_upwards [Iic_mem_atBot 0] with y hy using
      by rw [rpow_neg (neg_nonneg.mpr hy),inv_eq_one_div,rpow_two,neg_sq]
  exact isBigO_sup.mp (zco xpos σ' σ'' volume)
    |>.1.trans_eventuallyEq hcast |>.trans_tendsto
    <| tendsto_rpow_neg_atTop (by norm_num) |>.comp tendsto_neg_atBot_atTop

lemma zbH (xpos:0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun (t:ℝ) ↦ ∫ (σ:ℝ) in σ'..σ'',f x (σ+t*I)) atTop (𝓝 0):=by

  have hcast:(fun (y:ℝ) ↦ 1/y^2) =ᶠ[atTop] fun y ↦ y^(-2:ℝ):=by
    filter_upwards [Ici_mem_atTop 0] with y hy using by rw [rpow_neg hy,inv_eq_one_div,rpow_two]
  refine isBigO_sup.mp (zco xpos σ' σ'' volume)
    |>.2.trans_eventuallyEq hcast |>.trans_tendsto <| tendsto_rpow_neg_atTop (by norm_num)

lemma zcj {σ' σ'' : ℝ} (xpos:0 < x) (hσ0:0 ∉ [[σ',σ'']])
    (hσ1 : -1 ∉ [[σ',σ'']]) :
    zai (f x) σ' = zai (f x) σ'':=by
  refine zgL ((zaN xpos).mono ?_)
    (zbG xpos σ' σ'') (zbH xpos σ' σ'')
    (isIntegrable xpos (fun h ↦ hσ0 (h ▸ left_mem_uIcc))
      (fun h ↦ hσ1 (h ▸ left_mem_uIcc)))
    (isIntegrable xpos (fun h ↦ hσ0 (h ▸ right_mem_uIcc))
      (fun h ↦ hσ1 (h ▸ right_mem_uIcc)))
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨hc | hc⟩ <;> simp_all [Complex.ext_iff]

lemma formulaLtOne (xpos:0 < x) (x_lt_one:x < 1) (σ_pos:0 < σ)
    : zai (f x) σ=0:=by
  /-
  Let $f(s)=x^s/(s(s+1))$. Then $f$ is holomorphic on the half-plane
  $\{s\in\mathbb{C}:\Re(s)>0\}$. The rectangle integral of $f$ with corners $\sigma-iT$ and
  $\sigma+iT$ is zero. The limit of this rectangle integral as $T\to\infty$ is
  $\int_{(\sigma')}-\int_{(\sigma)}$. Therefore,$\int_{(\sigma')}=\int_{(\sigma)}$.
  -/
  have h_contourPull (σ' σ'' : ℝ) (σ'pos:0 < σ') (σ''pos:0 < σ'') :
      zai (f x) σ' = zai (f x) σ'':=
    zcj xpos (notMem_uIcc_of_lt σ'pos σ''pos)
      (notMem_uIcc_of_lt (by linarith) (by linarith))
  /-
  But we also have the bound $\int_{(\sigma')} \leq x^{\sigma'} * C$,where
  $C=\int_\R\frac{1}{|(1+t)(1+t+1)|}dt$.
  -/
  have VertIntBound : ∃ C > 0,∀ σ' > 1,‖zai (f x) σ'‖ ≤ x^σ' * C:=by
    let C:=∫ (t:ℝ),1/((1+t^2).sqrt*(2+t^2).sqrt)
    exact ⟨C,zcp,fun _ ↦ zcZ xpos⟩
  /- Therefore $\int_{(\sigma')}\to 0$ as $\sigma'\to\infty$. -/
  have AbsVertIntTendsto :
      Tendsto ((‖·‖ : ℂ → ℝ) ∘ (zai (f x))) atTop (𝓝 0):=by
    obtain ⟨C,_,hC⟩:=VertIntBound
    have:=zcW xpos x_lt_one C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    · filter_upwards; exact fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_gt_atTop 1]; exact hC
  have VertIntTendsto:Tendsto (zai (f x)) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr AbsVertIntTendsto
  /- So pulling contours gives $\int_{(\sigma)}=0$. -/
  exact zeK σ_pos h_contourPull VertIntTendsto

theorem zaf.upperUIntegral_eq_zero {f:ℂ → ℂ} {σ σ' T:ℝ} (hσ:σ ≤ σ')
    (hf:zaf f {z:ℂ | σ≤z.re ∧ z.re ≤ σ' ∧ T≤z.im})
    (htop:Tendsto (fun y:ℝ ↦ ∫ (x:ℝ) in σ..σ',f (↑x + ↑y*I)) atTop (𝓝 0))
    (hleft:Integrable fun y:ℝ ↦ f (↑σ + ↑y*I))
    (hright:Integrable fun y:ℝ ↦ f (↑σ' + ↑y*I)) :
    zaR f σ σ' T=0:=by
  apply tendsto_nhds_unique (zds htop hleft hright)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop T]
  refine fun _ hTU ↦ hf.vanishesOnRectangle fun _ ↦ ?_
  rw [mem_Rect (by simp [hσ]) (by simp [hTU])]
  simpa using by tauto

theorem zaf.lowerUIntegral_eq_zero {f:ℂ → ℂ} {σ σ' T:ℝ} (hσ:σ ≤ σ')
    (hf:zaf f {z:ℂ | σ≤z.re ∧ z.re ≤ σ' ∧ z.im ≤ -T})
    (hbot:Tendsto (fun (y:ℝ) ↦ ∫ (x:ℝ) in σ..σ',f (x+y*I)) atBot (𝓝 0))
    (hleft:Integrable fun y:ℝ ↦ f (↑σ + ↑y*I))
    (hright:Integrable fun y:ℝ ↦ f (↑σ' + ↑y*I)) :
    zaL f σ σ' T=0:=by
  suffices h : - zaL f σ σ' T=0 by exact neg_eq_zero.mp h
  apply tendsto_nhds_unique (zdr hbot hleft hright)
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop T]
  refine fun _ hTU ↦ hf.vanishesOnRectangle fun _ ↦ ?_
  rw [mem_Rect (by simp [hσ]) (by simp [hTU])]
  simpa using by tauto

lemma zcO {s:ℂ} (s_ne_neg_one:s ≠ -1):s+1 ≠ 0:=
  fun h ↦ s_ne_neg_one (add_eq_zero_iff_eq_neg.mp h)

lemma zcw (x:ℝ) {s:ℂ} (s_ne_zero:s ≠ 0) (s_ne_neg_one:s ≠ -1) :
    (x:ℂ)^s/(s*(s+1))
      = (x:ℂ)^s/s - (x:ℂ)^s/(s+1):=by
    field_simp [zcO,mul_ne_zero]; ring_nf

variable {α β:Type*} [LinearOrder β] [NoMaxOrder β] [TopologicalSpace β]
  [ClosedIciTopology β] {y:β} {l:Filter α}

lemma _root_.Filter.Tendsto.eventually_bddAbove {f:α → β} (hf:Tendsto f l (𝓝 y)) :
    ∀ᶠ s in l.smallSets,BddAbove (f '' s):=by
  obtain ⟨y',hy'⟩:=exists_gt y
  obtain ⟨s,hsl,hs⟩:=(Tendsto.eventually_le_const hy' hf).exists_mem
  simp_rw [Filter.eventually_smallSets,bddAbove_def]
  refine ⟨s,hsl,fun t ht ↦ ⟨y',fun y hy ↦ ?_⟩⟩
  obtain ⟨x,hxt,hxy⟩:=hy
  exact hxy ▸ hs x (ht hxt)

lemma zbW {f:ℂ → β} {x:ℂ}
    (hf:Tendsto f (𝓝[≠] x) (𝓝 y)) :
    ∀ᶠ (c:ℝ) in 𝓝[>] 0,BddAbove (f '' (Square x c \ {x})):=by
  obtain ⟨t,htf,ht⟩:=eventually_smallSets.mp hf.eventually_bddAbove
  obtain ⟨ε,hε0,hε⟩:=nhdsWithin_hasBasis (nhds_hasBasis_square x) {x}ᶜ |>.1 t |>.mp htf
  filter_upwards [Ioo_mem_nhdsGT hε0] with ε' ⟨hε'0,hε'⟩
  exact ht _ <| (Set.sdiff_subset_sdiff (zby hε'0 hε'.le) subset_rfl).trans hε

lemma zck {x:ℝ} (xpos:0 < x) :
    ∀ᶠ (c:ℝ) in 𝓝[>] 0,
      BddAbove ((norm ∘ (fun (s:ℂ) ↦ (x:ℂ)^s/(s*(s+1)) - 1/s)) ''
        (Square 0 c \ {0})):=by

  apply zbW
  suffices
      Tendsto
        (norm ∘ (fun (s:ℂ) ↦ ↑x^s/s - ↑x^(0:ℂ)/s - ↑x^s/(1+s)))
        (𝓝[≠] 0)
        (𝓝 (‖(deriv (fun (s:ℂ) ↦ (x:ℂ)^s) 0) -
          x^(0:ℂ)/(1+0)‖))
    by
    apply this.congr'
    filter_upwards
      [sdiff_mem_nhdsWithin_compl (isOpen_compl_singleton.mem_nhds
        (Set.mem_compl_singleton_iff.mpr (by norm_num:(0:ℂ) ≠ -1))) {0}]
    with s hs
    rw [Function.comp_apply,Function.comp_apply,zcw _ hs.2 hs.1,cpow_zero]; ring_nf
  have hx0:(x:ℂ) ≠ 0:=slitPlane_ne_zero (.inl xpos)
  refine (Tendsto.sub ?_ (tendsto_nhdsWithin_of_tendsto_nhds ?_)).norm
  · convert hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_fun_id.const_cpow (.inl hx0)).hasDerivAt using 2
    rw [slope_def_field]; ring
  · exact (continuous_id.const_cpow (.inl hx0)).tendsto 0
      |>.div (tendsto_const_nhds.add tendsto_id) (by norm_num)

lemma zes {x:ℝ} (xpos:0 < x) :
    ∀ᶠ (c:ℝ) in 𝓝[>] 0,
      BddAbove ((norm ∘ (fun (s:ℂ) ↦ (x:ℂ)^s/(s*(s+1)) -
          (-x⁻¹)/(s+1))) '' (Square (-1) c \ {-1})):=by

  apply zbW
  suffices
      Tendsto (norm ∘ (fun (s:ℂ) ↦ ↑x^s/s - (↑x^s/(s+1) - x⁻¹/(s+1))))
        (𝓝[≠] (-1))
        (𝓝 (‖x^(-1:ℂ) / -1 - (deriv (fun (s:ℂ) ↦ (x:ℂ)^s) (-1))‖))
    by
    apply this.congr'
    filter_upwards
      [sdiff_mem_nhdsWithin_compl (isOpen_compl_singleton.mem_nhds
        (Set.mem_compl_singleton_iff.mpr (by norm_num:(-1:ℂ) ≠ 0))) {-1}]
    with s hs
    rw [Function.comp_apply,Function.comp_apply,zcw _ hs.1 hs.2]
    ring_nf
  have hx0:(x:ℂ) ≠ 0:=slitPlane_ne_zero (.inl xpos)
  refine (Tendsto.sub (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_).norm
  · exact ((continuous_id.const_cpow (.inl hx0)).tendsto _).div tendsto_id (by norm_num)
  · convert hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_fun_id.const_cpow (.inl hx0)).hasDerivAt using 2
    rw [slope_def_field,cpow_neg_one,ofReal_inv]; ring

lemma zfG (xpos:0 < x) : ∀ᶠ (c:ℝ) in 𝓝[>] 0,
    zad (f x) (-c - c*I) (c+c*I)=1:=by
  /- For $c>0$ sufficiently small,-/
  filter_upwards
    [Ioo_mem_nhdsGT (by linarith:(0:ℝ) < 1/2),zck xpos]
  intro c hc bddAbove
  obtain ⟨cpos,_⟩:=hc
  have RectSub:Square 0 c \ {0} ⊆ {0,-1}ᶜ:=by
    refine fun s ⟨hs,hs0⟩ ↦ not_or.mpr ⟨hs0,?_⟩
    rw [Square,mem_Rect (by simpa using by linarith) (by simp [cpos.le])] at hs
    replace hs : -c ≤ s.re ∧ s.re≤c ∧ -c ≤ s.im ∧ s.im≤c:=by simpa using hs
    simpa [Complex.ext_iff] using fun h ↦ by linarith
  have fHolo:zaf (f x) (Square 0 c \ {0}):=(zaN xpos).mono RectSub
  have f1Holo:zaf ((f x) - (fun (s:ℂ) ↦ 1/s)) (Square 0 c \ {0}):=
    fHolo.sub (by simpa using differentiableOn_inv.mono fun s hs ↦ hs.2)

  have RectMemNhds:Square 0 c ∈ 𝓝 0:=zbg 0 (ne_of_gt cpos)
  /-
  $x^s/(s(s+1))$ is equal to $1/s$ plus a function,$g$,say,
  holomorphic in the whole rectangle (by Lemma \ref{zck}).
  -/
  obtain ⟨g,gHolo,g_eq_fDiff⟩:=
    zbo RectMemNhds f1Holo bddAbove
  simp_rw [Square,add_zero] at fHolo gHolo RectMemNhds
  /- Now apply Lemma \ref{zbd}. -/
  refine zbd ?_ ?_ RectMemNhds gHolo ?_
  any_goals simpa using cpos.le
  convert g_eq_fDiff using 3 <;> simp [Square]

lemma zfF (xpos:0 < x) : ∀ᶠ (c:ℝ) in 𝓝[>] 0,
    zad (f x) (-c - c*I - 1) (c+c*I - 1) = -x⁻¹:=by
  filter_upwards [Ioo_mem_nhdsGT (by linarith:(0:ℝ) < 1/2),zes xpos]
  intro c hc bddAbove
  obtain ⟨cpos,_⟩:=hc
  have h_mem {s:ℂ} (hs:s ∈ Square (-1) c) :
      -c ≤ s.re+1 ∧ s.re+1≤c ∧ -c ≤ s.im ∧ s.im≤c:=by
    rw [Square,mem_Rect (by simpa using by linarith) (by simp [cpos.le])] at hs
    simpa using hs
  have RectSub:Square (-1) c \ {-1} ⊆ {0,-1}ᶜ:=by
    refine fun s ⟨hs,hs1⟩ ↦ not_or.mpr ⟨?_,hs1⟩
    simpa [Complex.ext_iff] using fun _ _ ↦ by linarith [h_mem hs]
  have fHolo:zaf (f x) (Square (-1) c \ {-1}):=(zaN xpos).mono RectSub
  have f1Holo :
      zaf ((f x) - (fun (s:ℂ) ↦ -x⁻¹/(s+1))) (Square (-1) c \ {-1}):=by
    refine fHolo.sub <| (differentiableOn_const _).neg.div ?_
      fun x hx ↦ zcO hx.2
    exact differentiableOn_id.add (differentiableOn_const 1)
  have RectMemNhds:Square (-1) c ∈ 𝓝 (-1):=zbg (-1) (ne_of_gt cpos)
  obtain ⟨g,gHolo,g_eq_fDiff⟩:=
    zbo RectMemNhds f1Holo bddAbove
  simp_rw [Square] at fHolo gHolo RectMemNhds
  refine zbd ?_ ?_ RectMemNhds gHolo ?_
  · simpa using cpos.le
  · simpa using cpos.le
  · convert! g_eq_fDiff using 3; simp

lemma zfH (x_gt_one:1 < x) (σ_pos:0 < σ) :
    zac (f x) σ=1+zac (f x) (-1/2):=by

  apply eq_add_of_sub_eq
  have xpos:0 < x:=zero_lt_one.trans x_gt_one
  have hf:zaf (f x) (Icc (-1/2) σ ×ℂ univ \ {0}):=
    (zaN xpos).mono fun s ⟨⟨⟨_,_⟩,_⟩,hs0⟩ hc ↦ hc.casesOn
      (fun hc ↦ hs0 hc) (fun hc ↦ by linarith [show s.re = -1 from congrArg _ hc])
  have:=(zfG xpos).and <| zda
    (by simpa using ⟨by linarith,by linarith⟩) hf
    (zbG xpos _ _) (zbH xpos _ _)
    (isIntegrable xpos (by norm_num) (by norm_num))
    (isIntegrable xpos (by linarith) (by linarith))
  obtain ⟨c,hcf,hc⟩:=this.exists_mem
  obtain ⟨ε,hε,hεc⟩:=Metric.mem_nhdsWithin_iff.mp hcf
  obtain hε:=hc (ε/2)
    (hεc ⟨mem_ball_iff_norm.mpr (by simp [abs_of_pos hε,hε]),half_pos hε⟩)
  rw [zac,← smul_sub,hε.2,← zad,add_zero,add_zero,hε.1]

lemma zfI (x_gt_one:1 < x) :
    zac (fun s ↦ x^s/(s*(s+1))) (-1/2)
    = -1/x+zac (fun s ↦ x^s/(s*(s+1))) (-3/2):=by
  apply eq_add_of_sub_eq
  have xpos:0 < x:=zero_lt_one.trans x_gt_one
  have hf:zaf (f x) (Icc (-3/2) (-1/2) ×ℂ univ \ {-1}):=
    (zaN xpos).mono fun s ⟨⟨⟨_,_⟩,_⟩,hs1⟩ hc ↦ hc.casesOn
      (fun hc ↦ by linarith [show s.re=0 from congrArg _ hc]) (fun hc ↦ hs1 hc)
  have:=(zfF xpos).and <| zda
    (by simpa using ⟨by linarith,by linarith⟩) hf
    (zbG xpos _ _) (zbH xpos _ _)
    (isIntegrable xpos (by norm_num) (by norm_num))
    (isIntegrable xpos (by norm_num) (by norm_num))
  obtain ⟨c,hcf,hc⟩:=this.exists_mem
  obtain ⟨ε,hε,hεc⟩:=Metric.mem_nhdsWithin_iff.mp hcf
  replace hε:=hc (ε/2)
    (hεc ⟨mem_ball_iff_norm.mpr (by simp [abs_of_pos,hε]),half_pos hε⟩)
  rw [zac,← smul_sub,hε.2,← zad,neg_div,one_div,
    ← ofReal_inv]
  exact hε.1

lemma zeq (x_gt_one:1 < x) (σ'le:σ' ≤ -3/2) (σ''le:σ'' ≤ -3/2) :
    zac (fun s ↦ x^s/(s*(s+1))) σ' =
      zac (fun s ↦ x^s/(s*(s+1))) σ'':=by

  unfold zac
  congr 1
  exact zcj (by linarith) (notMem_uIcc_of_gt (by linarith) (by linarith))
    (notMem_uIcc_of_gt (by linarith) (by linarith))

lemma formulaGtOne (x_gt_one:1 < x) (σ_pos:0 < σ) :
    zac (fun s ↦ x^s/(s*(s+1))) σ=1 - 1/x:=by
  /- Let $f(s)=x^s/(s(s+1))$. Then $f$ is holomorphic on $\C \setminus {0,-1}$. -/
  set f:ℂ → ℂ:=(fun s ↦ x^s/(s*(s+1)))
  /- First pull the contour from $(\sigma)$ to $(-1/2)$,picking up a residue $1$ at $s=0$. -/
  rw [zfH x_gt_one σ_pos]
  /- Next pull the contour from $(-1/2)$ to $(-3/2)$,picking up a residue $-1/x$ at
  $s=-1$. -/
  rw [zfI x_gt_one]
  /- Then pull the contour all the way to $(\sigma')$ with $\sigma'<-3/2$. -/
  have contourPull₃ (σ' σ'' : ℝ) (hσ' : σ' ≤ -3/2) (hσ'' : σ'' ≤ -3/2) :
      zac f σ' = zac f σ'':=
    zeq x_gt_one hσ' hσ''
  /- For $\sigma' < -3/2$,the integral is bounded by
  $x^{\sigma'}\int_\R\frac{1}{|(1+t^2)(2+t^2)|^{1/2}}dt$. -/
  have VertIntBound : ∃ C,∀ σ' < -3/2,‖zac f σ'‖ ≤ C*x^σ':=
    zgJ (by linarith:0 < x)
  /- Therefore $\int_{(\sigma')}\to 0$ as $\sigma'\to\infty$. -/
  have AbsVertIntTendsto :
      Tendsto ((‖·‖ : ℂ → ℝ) ∘ (zac f)) atBot (𝓝 0):=by
    obtain ⟨C,hC⟩:=VertIntBound
    have:=zgF x_gt_one C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
    · filter_upwards using fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_lt_atBot (-3/2)]
      (conv at hC => intro σ hσ; rw [mul_comm]); exact fun _ ↦ hC _
  /- So pulling contours gives $\int_{(-3/2)}=0$. -/
  rw [zeL (σ:=-3/2) (Eq.le rfl) contourPull₃ ?_]
  · ring
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr AbsVertIntTendsto

end Perron

end

namespace OAI
namespace JointDickman
open ArithmeticFunction Finset
noncomputable def zaa (z:ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
@[simp] theorem zgy (z:ℝ):zaa z 1=1:=by
  simp [zaa]
theorem zgx (z:ℝ) :
    (zaa z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨zgy z,fun {m n} hm hn hmn => ?_⟩
  simp only [zaa,coe_mk,Nat.squarefree_mul hmn,
    ite_zero_mul_ite_zero,cardFactors_mul hm hn,pow_add]
theorem zcT (z:ℝ) {p k:ℕ} (hp:p.Prime) (hk:k ≠ 0) :
    zaa z (p^k)=if k=1 then z else 0:=by
  by_cases hk1:k=1
  · simp [hk1,zaa,hp.squarefree,cardFactors_apply_prime hp]
  · have hsq : ¬Squarefree (p^k):=by
      rw [Nat.squarefree_pow_iff hp.ne_one hk]
      simp [hk1]
    simp [zaa,hsq,hk1]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaD {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z Y:ℝ):ℂ:=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊,(zaa z n:ℂ)*χ (n:ZMod q)
namespace PublishedInputs
def SquarefreeCharacterEstimateInput:Prop:=
  ∀ z:ℝ,z=1/4 ∨ z=1/2 →
    ∀ C D:ℝ,0 < C → 0≤D → ∃ K:ℝ,0≤K ∧
      ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],
        (q:ℝ)≤(Real.log Y)^C →
        ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
          ‖zaD χ z Y‖ ≤ K*Y*(Real.log Y)^(-D)
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def zaw (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
  ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma zbm {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
  have hp:(-(s+1)).re < -1:=by simp only [neg_re,add_re,one_re]; linarith
  have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma zcl {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0≤D)
    (_hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    ‖zaw A u s‖ ≤ D*u^(-s.re)/s.re:=by
  have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u,D*t^(-s.re-1):=by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1:=by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _:=by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma zeu {A:ℝ → ℂ} {u:ℝ} (hu:0≤u) (s:ℂ) :
    zaw A u s = mellin ((Ioi u).indicator A) (-s):=by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he:Ioi u ∩ Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold zaw
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma zet {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (zaw A u) s:=by
  let B:=(Ioi u).indicator A
  have hm:Measurable B:=hA.indicator measurableSet_Ioi
  have hb : ∀ t,‖B t‖ ≤ D:=by
    intro t
    by_cases ht:u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc:LocallyIntegrableOn B (Ioi 0):=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):=by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):=by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd:=mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs:(-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he:zaw A u=fun z => mellin B (-z):=funext (zeu hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma zeX {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n ∈ range q,f n=0)
    (hb : ∀ n,‖f n‖ ≤ 1) (N:ℕ) : ‖∑ n ∈ range N,f n‖ ≤ q:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN:N < q
    · calc
        _ ≤ ∑ n ∈ range N,‖f n‖:=norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N,(1:ℝ):=sum_le_sum (fun n _ => hb n)
        _=N:=by simp
        _≤q:=by exact_mod_cast hN.le
    · have he:q+(N-q)=N:=Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma zcb {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) : ∑ n ∈ range q,χ (n:ZMod q)=0:=by
  rw [←Fin.sum_univ_eq_sum_range]
  have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i:Fin (q+1),χ i)=0 at hz
    calc
      _ = ∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _=0:=hz
lemma zdE {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (N:ℕ) : ‖∑ n ∈ Icc 1 N,χ (n:ZMod q)‖ ≤ q+1:=by
  have hr:=zeX (NeZero.pos q)
    (f:=fun n => χ (n:ZMod q)) (by intro n; simp)
    (zcb hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1),χ (n:ZMod q) =
      χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q):=by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q)) - χ 0‖:=by congr 1; ring
    _ ≤ ‖χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q)‖ + ‖χ 0‖:=norm_sub_le _ _
    _≤q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def zae (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
  (∑ n ∈ Icc 1 ⌊t⌋₊,f n) - c*t
lemma zaT (f:ℕ → ℂ) (c:ℂ) :
    Measurable (zae f c):=by
  exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N,f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def zaq (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
  c+s*zaw (zae f c) 1 s
lemma zbt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
    (hb : ∀ t,1 < t → ‖zae f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (zaq f c) s:=by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (zet zero_lt_one hD (zaT f c) hb hs))
lemma zbu {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
    (hf : ∀ n,‖f n‖ ≤ 1) (hD:0≤D)
    (hb : ∀ t,1 < t → ‖zae f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
    zaq f c s=LSeries f s - c/(s-1):=by
  have hO:(fun n => ∑ k ∈ Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
    refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one,one_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)|:=by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA:=zbm zero_lt_one hD (zaT f c) hb
    (zero_lt_one.trans hs)
  have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
  have he (t:ℝ) (ht:1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
      zae f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
    have ht0:(t:ℂ) ≠ 0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [zae]
    rw [sub_mul,mul_assoc c,ht1]
    ring
  have hs0:s-1 ≠ 0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
    simp only [ofReal_one,one_cpow]
    have he : -s+1 = -(s-1):=by ring
    rw [he,neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c),integral_const_mul,hv]
  dsimp [zaq,zaw]
  field_simp [hs0]
  ring
lemma zcV {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ) :
    ∑ k ∈ Icc 0 N,f k = ∑ k ∈ Icc 1 N,f k:=by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
lemma zgN {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤N)
    {s:ℂ} (hs:0 < s.re) :
    ∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N,f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N,(∑ n ∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
  have hNR:(1:ℝ)≤N:=by exact_mod_cast hN
  have hs0:s ≠ 0:=Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he:(insert 1 (Finset.Ioc 1 N):Finset ℕ)=Finset.Icc 1 N:=by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊,f k) =
      (-s)*∫ t in (1:ℝ)..N,(∑ k ∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
    rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,zcV hf]
    ring
  simp only [Nat.cast_one,Complex.ofReal_natCast,Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,zcV hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma zer {N:ℝ} (hN:1≤N) (s:ℂ) :
    (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  by_cases hs:s=1
  · subst s
    simp
  · have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1=1-s:=by ring
    rw [he]
    field_simp
lemma zfz {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
    (hD:0≤D) (hb : ∀ t,1 < t → ‖zae f c t‖ ≤ D)
    {N:ℕ} (hN:1≤N) {s:ℂ} (hs:0 < s.re) :
    zaq f c s=(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
      zae f c N*(N:ℂ)^(-s) +
      s*zaw (zae f c) N s -
      c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  have hNR:(1:ℝ)≤N:=by exact_mod_cast hN
  have hn0:(N:ℂ) ≠ 0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi:=zbm zero_lt_one hD (zaT f c) hb hs
  have htail:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
    intro t ht
    have ht0:(t:ℂ) ≠ 0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N:=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA:IntervalIntegrable (fun t:ℝ => zae f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint:(∫ t in (1:ℝ)..N,(∑ n ∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N,zae f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [zae]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab:=zgN hf hN hs
  rw [hint,←htail] at hab
  have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc:=zer hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [zaq,zaw]
  rw [hab]
  simp only [zae,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma zgD {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
    {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1≤N) :
    ‖∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
      (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
  have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)):=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
      apply sum_le_sum
      intro n hn
      have hn1:(1:ℝ)≤n:=by exact_mod_cast (mem_Icc.mp hn).1
      have hnN:(n:ℝ)≤N:=by exact_mod_cast (mem_Icc.mp hn).2
      have hn0:=zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C:(n:ℂ)=((n:ℝ):ℂ):=by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _≤(n:ℝ)^(-s.re):=by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _≤(n:ℝ)^(-1+ε):=Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _=(∑ n ∈ Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [sum_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)
lemma zeW {ε N:ℝ} (hε:0 < ε) (hN:1≤N)
    {s:ℂ} (hs:1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ ≤ N^ε/ε:=by
  have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _=(N^ε-1)/ε:=by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε:=by ring
      simp [he]
    _ ≤ _:=div_le_div_of_nonneg_right (by linarith) hε.le
lemma zfC {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
    (hf0:f 0=0) (hf : ∀ n,‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD:0≤D)
    (hb : ∀ t,1≤t → ‖zae f c t‖ ≤ D)
    (hε:0 < ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤N) {s:ℂ}
    (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖)≤N) :
    ‖zaq f c s‖ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
  have hNR:(1:ℝ)≤N:=by exact_mod_cast hN
  have hNP:=zero_lt_one.trans_le hNR
  have hs0:0 < s.re:=by linarith
  have hhalf:1/2 ≤ s.re:=by linarith
  have htail:=zcl hNP hD (zaT f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖zae f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):=by
    rw [norm_mul,←Complex.ofReal_natCast N,Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖zae f c N*(N:ℂ)^(-s)‖ +
      ‖s*zaw (zae f c) N s‖ ≤ 2*(N:ℝ)^ε:=by
    have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
      apply (div_le_iff₀ hs0).mpr
      have hn:=Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _≤D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
        have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _:=by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:=by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using zeW hε hNR hs)
  have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [zfz hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
        (‖zae f c N*(N:ℂ)^(-s)‖ +
        ‖s*zaw (zae f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - zae f c N*(N:ℂ)^(-s) +
             s*zaw (zae f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
        _≤(‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - zae f c N*(N:ℂ)^(-s)‖ +
             ‖s*zaw (zae f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _:=by
          have htri:=norm_sub_le (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) (zae f c N*(N:ℂ)^(-s))
          linarith
    _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (zgD hf hε hs hN) hsmall) hi
    _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _:=by ring
lemma zbv {ε:ℝ} (hε:0 < ε) (hε1:ε≤1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
      f 0=0 → (∀ n,‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0≤D →
      (∀ t,1≤t → ‖zae f c t‖ ≤ D) →
      ∀ s:ℂ,1-ε ≤ s.re →
      ‖zaq f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
  let K₀:=(∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
  have hK₀:0 < K₀:=by
    have ht:0 ≤ ∑' n:ℕ,(n:ℝ)^(-1-ε):=tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B:=(D+1)*(‖s‖+2)
  have hB:1≤B:=by dsimp [B]; nlinarith [norm_nonneg s]
  let N:=⌈B⌉₊
  have hBN:B≤(N:ℝ):=Nat.le_ceil B
  have hN:1≤N:=by exact_mod_cast (hB.trans hBN)
  have hN2:(N:ℝ)≤2*B:=by
    have:=Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut:=zfC hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _≤K₀*(N:ℝ)^(2*ε):=hcut
    _≤K₀*(2*B)^(2*ε):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _:=by rw [Real.mul_rpow (by norm_num) (by linarith:0≤B)]; ring
def zar (f:ℕ → ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma zbr (f:ℕ → ℂ):zar f 0=0:=by simp [zar]
lemma zaU {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) (n:ℕ) :
    ‖zar f n‖ ≤ 1:=by
  by_cases hn:n=0 <;> simp [zar,hn,hf]
lemma zbF (f:ℕ → ℂ) (N:ℕ) :
    ∑ n ∈ Icc 1 N,zar f n = ∑ n ∈ Icc 1 N,f n:=by
  apply sum_congr rfl
  intro n hn
  simp [zar,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma zbi (f:ℕ → ℂ) (s:ℂ) :
    LSeries (zar f) s=LSeries f s:=by
  apply LSeries_congr
  intro n hn
  simp [zar,hn]
lemma zaS {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (t:ℝ) :
    ‖zae (zar (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:=by
  simpa [zae,zbF] using zdE hχ ⌊t⌋₊
lemma zbn {t:ℝ} (ht:1≤t) :
    ‖zae (zar (fun _ => 1)) 1 t‖ ≤ 1:=by
  simp only [zae,zbF,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0:=(show (0:ℝ)≤t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have:=Nat.lt_floor_add_one t
  linarith
lemma zaW {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
    zaq (zar (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:=by
  let f:=zar (fun n => χ (n:ZMod q))
  have hfrac:AnalyticOnNhd ℂ (zaq f 0) {s:ℂ | 0 < s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (zbt (by positivity:(0:ℝ)≤q+1)
      (fun t _ => zaS hχ t) hs).differentiableWithinAt
  have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he:zaq f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
    rw [zbu (zaU (fun n => χ.norm_le_one _))
      (by positivity:(0:ℝ)≤q+1) (fun t _ => zaS hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [zbi,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0< s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0 < ε) (hε1:ε≤1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ s:ℂ,1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=zbv hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he:=h _ 0 (q+1) (zbr _) (zaU (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => zaS hχ t) s hs
  rw [zaW hχ (by linarith)] at he
  convert! he using 1
  congr 3
  ring
lemma zfA {ε:ℝ} (hε:0 < ε) (hε1:ε≤1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
      f 0=0 → (∀ n,‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0≤D →
      (∀ t,1≤t → ‖zae f c t‖ ≤ D) →
      ∀ s:ℂ,1-ε/2 ≤ s.re →
      ‖deriv (zaq f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=zbv hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2:0 < ε/2:=by positivity
  have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε≤z.re:=by
    have hd:=Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd:DiffContOnCl ℂ (zaq f c) (Metric.ball s (ε/2)):=by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (zbt hD (fun t ht => hb t ht.le) (by
      have:=hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
      ‖zaq f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
    have hdist:=Metric.mem_sphere.mp hz
    have hzR:=hre z hdist.le
    have hnorm : ‖z‖+2≤2*(‖s‖+2):=by
      have : ‖z‖ ≤ dist z s + ‖s‖:=by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _≤K*((D+1)*(‖z‖+2))^(2*ε):=h f c D hf0 hf hc hD hb z hzR
      _≤K*(2*((D+1)*(‖s‖+2)))^(2*ε):=mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _:=by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert! hder using 1
  ring
end LargePrimeGaps
end OAI

namespace OAI
namespace JointDickman
noncomputable def zaZ (z:ℝ) (w:ℂ):ℂ:=
  Complex.log (1+(z:ℂ)*w)+(z:ℂ)*Complex.log (1-w)
theorem zch {v:ℂ} {r:ℝ} (hr:r < 1) (hv : ‖v‖ ≤ r) :
    ‖Complex.log (1+v)-v‖ ≤ ‖v‖^2/(1-r):=by
  have hv1 : ‖v‖ < 1:=hv.trans_lt hr
  have hinv:(1-‖v‖)⁻¹≤(1-r)⁻¹:=inv_anti₀ (by linarith) (by linarith)
  calc
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹/2:=Complex.norm_log_one_add_sub_self_le hv1
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹:=div_le_self (by positivity) (by norm_num)
    _ ≤ ‖v‖^2*(1-r)⁻¹:=mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = _:=rfl
theorem zgw {z r:ℝ} (hz:0≤z) (hz1:z≤1)
    (hr:r < 1) {w:ℂ} (hw : ‖w‖ ≤ r) :
    ‖zaZ z w‖ ≤ 2*‖w‖^2/(1-r):=by
  have hzw : ‖(z:ℂ)*w‖ ≤ ‖w‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact mul_le_of_le_one_left (norm_nonneg _) hz1
  have hv:=zch hr (hzw.trans hw)
  have hm:=zch hr (show ‖-w‖ ≤ r by simpa only [norm_neg] using hw)
  have heq:zaZ z w=(Complex.log (1+(z:ℂ)*w)-(z:ℂ)*w)+
      (z:ℂ)*(Complex.log (1-w)+w):=by unfold zaZ; ring
  rw [heq]
  have hq:0 ≤ ‖w‖^2/(1-r):=by positivity
  calc
    _ ≤ ‖Complex.log (1+(z:ℂ)*w)-(z:ℂ)*w‖+
        ‖(z:ℂ)*(Complex.log (1-w)+w)‖:=norm_add_le _ _
    _ ≤ ‖w‖^2/(1-r)+‖w‖^2/(1-r):=by
      apply add_le_add
      · exact hv.trans (div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hzw) (by linarith))
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
        have hm' : ‖Complex.log (1-w)+w‖ ≤ ‖w‖^2/(1-r):=by
          simpa only [norm_neg,sub_neg_eq_add,← sub_eq_add_neg] using hm
        exact (mul_le_mul_of_nonneg_left hm' hz).trans (mul_le_of_le_one_left hq hz1)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset ArithmeticFunction
theorem zbD {z:ℝ} (hz:0≤z) (hz1:z≤1) (n:ℕ) :
    |zaa z n| ≤ 1:=by
  simp only [zaa,coe_mk]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hz _)]
    exact pow_le_one₀ hz hz1
  · norm_num
noncomputable def zax (z:ℝ) (s:ℂ) (n:ℕ):ℂ:=
  (zaa z n:ℂ)*(n:ℂ)^(-s)
theorem zbB (z:ℝ) (s:ℂ) (n:ℕ) :
    zax z s n=LSeries.term (fun n => (zaa z n:ℂ)) s n:=by
  rw [LSeries.term_def₀ (by simp:(zaa z 0:ℂ)=0)]
  rfl
theorem zgv (z:ℝ) (s:ℂ):zax z s 0=0:=by
  simp [zax]
theorem zgt (z:ℝ) (s:ℂ):zax z s 1=1:=by
  simp [zax]
theorem zgs (z:ℝ) (s:ℂ) {m n:ℕ} (hmn:m.Coprime n) :
    zax z s (m*n) =
      zax z s m*zax z s n:=by
  unfold zax
  rw [(zgx z).2 hmn]
  push_cast
  rw [← Complex.ofReal_natCast m,← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem zgu {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {s:ℂ} (hs:1 < s.re):Summable (fun n => ‖zax z s n‖):=by
  have h:LSeriesSummable (fun n => (zaa z n:ℂ)) s:=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using zbD hz hz1 n) hs
  simpa only [zbB] using h.norm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped Topology
theorem zcG {σ:ℝ} (hσ:0 ≤ σ) {s:ℂ} (hs:σ ≤ s.re)
    (p:Nat.Primes) : ‖(p.val:ℂ)^(-s)‖ ≤ (2:ℝ)^(-σ):=by
  rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  calc
    _≤(p.val:ℝ)^(-σ):=Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast p.property.one_le) (by linarith)
    _ ≤ _:=Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast p.property.two_le) (by linarith)
theorem zbC {σ:ℝ} (hσ:1/2 < σ) :
    Summable (fun p:Nat.Primes => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)):=by
  have hsum:Summable (fun n:ℕ => (n:ℝ)^(-2*σ)):=Real.summable_nat_rpow.mpr (by linarith)
  exact (hsum.subtype Nat.Prime).mul_left _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def zah {q:ℕ} (χ:DirichletCharacter ℂ q)
    (s:ℂ) (p:Nat.Primes):ℂ:=χ (p.val:ZMod q)*(p.val:ℂ)^(-s)
noncomputable def zaI {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) (s:ℂ) (p:Nat.Primes):ℂ:=
  zaZ z (zah χ s p)
noncomputable def zaX {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) (s:ℂ):ℂ:=∑' p:Nat.Primes,zaI χ z s p
noncomputable def zaQ {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) (s:ℂ):ℂ:=Complex.exp (zaX χ z s)
theorem zaM {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (p:Nat.Primes) :
    ‖zah χ s p‖ ≤ ‖(p.val:ℂ)^(-s)‖:=by
  rw [zah,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
theorem zbz {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z σ:ℝ} (hz:0≤z) (hz1:z≤1) (hσ:0 < σ)
    {s:ℂ} (hs:σ ≤ s.re) (p:Nat.Primes) :
    ‖zaI χ z s p‖ ≤
      (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ):=by
  have hr:(2:ℝ)^(-σ) < 1:=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hnorm:=(zaM χ p).trans
    (zcG hσ.le hs p)
  have hn : ‖zah χ s p‖ ≤ (p.val:ℝ)^(-σ):=by
    apply (zaM χ p).trans
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)
  calc
    _≤2*‖zah χ s p‖^2/(1-(2:ℝ)^(-σ)):=
      zgw hz hz1 hr hnorm
    _≤2*((p.val:ℝ)^(-σ))^2/(1-(2:ℝ)^(-σ)):=by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr hn)
        (by norm_num)
    _ = _:=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg p.val)]
      norm_num only [Nat.cast_ofNat]
      rw [show -σ*(2:ℝ) = -2*σ by ring]
      ring
theorem zcR {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) {s:ℂ} (hs:1/2 < s.re) :
    Summable (fun p:Nat.Primes => zaI χ z s p):=by
  apply Summable.of_norm
  exact (zbC hs).of_nonneg_of_le
    (fun p => norm_nonneg _) (fun p => zbz χ hz hz1
      (by linarith) le_rfl p)
theorem zgf {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {s:ℂ} (hs:0 < s.re) (p:Nat.Primes) :
    DifferentiableAt ℂ (fun t => zaI χ z t p) s:=by
  have hw : ‖zah χ s p‖ < 1:=
    ((zaM χ p).trans (zcG hs.le le_rfl p)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hzw : ‖(z:ℂ)*zah χ s p‖ < 1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt hw
  have hp0:(p.val:ℂ) ≠ 0:=by exact_mod_cast p.property.ne_zero
  have hf:DifferentiableAt ℂ (fun t => zah χ t p) s:=
    (differentiableAt_id.neg.const_cpow (Or.inl hp0)).const_mul _
  have h₁:=((differentiableAt_const (1:ℂ)).add
    ((differentiableAt_const (z:ℂ)).mul hf)).clog (Complex.mem_slitPlane_of_norm_lt_one hzw)
  have hslit:1-zah χ s p ∈ Complex.slitPlane:=by
    have hh : ‖-zah χ s p‖ < 1:=by simpa only [norm_neg] using hw
    simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hh
  exact h₁.add ((differentiableAt_const (z:ℂ)).mul
    (((differentiableAt_const (1:ℂ)).sub hf).clog hslit))
theorem zge {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z σ:ℝ} (hz:0≤z) (hz1:z≤1)
    (hσ:1/2 < σ) :
    DifferentiableOn ℂ (zaX χ z) {s:ℂ | σ < s.re}:=by
  apply Complex.differentiableOn_tsum_of_summable_norm (zbC hσ)
  · intro p s hs
    exact (zgf χ hz hz1
      (by dsimp at hs; linarith) p).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact zbz χ hz hz1 (by linarith) hs.le p
theorem zgd {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    AnalyticOnNhd ℂ (zaX χ z) {s:ℂ | 1/2 < s.re}:=by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hσ:1/2 < (s.re+1/2)/2:=by dsimp at hs; linarith
  have hmem:s ∈ {t:ℂ | (s.re+1/2)/2 < t.re}:=by dsimp at hs ⊢; linarith
  have hopen:IsOpen {t:ℂ | (s.re+1/2)/2 < t.re}:=
    isOpen_lt continuous_const Complex.continuous_re
  exact ((zge χ hz hz1 hσ).differentiableAt
    (hopen.mem_nhds hmem)).differentiableWithinAt
theorem zfY {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    AnalyticOnNhd ℂ (zaQ χ z) {s:ℂ | 1/2 < s.re}:=
  (zgd χ hz hz1).cexp
theorem zfZ {z σ:ℝ}
    (hz:0≤z) (hz1:z≤1) (hσ:1/2 < σ) : ∃ C:ℝ,0 < C ∧
    ∀ {q:ℕ} (χ:DirichletCharacter ℂ q) (s:ℂ),σ ≤ s.re →
      ‖zaQ χ z s‖ ≤ C:=by
  let b:Nat.Primes → ℝ:=fun p => (2/(1-(2:ℝ)^(-σ)))*(p.val:ℝ)^(-2*σ)
  have hb:Summable b:=zbC hσ
  refine ⟨Real.exp (∑' p,b p),Real.exp_pos _,fun χ s hs => ?_⟩
  have hf:=zcR χ hz hz1 (hσ.trans_le hs)
  have hl : ‖zaX χ z s‖ ≤ ∑' p,b p:=by
    calc
      _ ≤ ∑' p,‖zaI χ z s p‖:=norm_tsum_le_tsum_norm hf.norm
      _ ≤ _:=hf.norm.tsum_le_tsum
        (fun p => zbz χ hz hz1 (by linarith) hs p) hb
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hl)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zas {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z:ℝ) (s:ℂ) (n:ℕ):ℂ:=
  zax z s n*χ (n:ZMod q)
theorem zcQ {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z:ℝ) (s:ℂ) (n:ℕ) :
    zas χ z s n =
      LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s n:=by
  rw [LSeries.term_def₀ (f:=fun n:ℕ => (zaa z n:ℂ)*χ (n:ZMod q)) (by simp)]
  dsimp [zas,zax]
  ring
theorem zgb {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {s:ℂ} (hs:1 < s.re) :
    Summable (fun n => ‖zas χ z s n‖):=by
  apply (zgu hz hz1 hs).of_nonneg_of_le
    (fun n => norm_nonneg _)
  intro n
  rw [zas,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
theorem zga {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {s:ℂ} (hs:1 < s.re) :
    HasProd (fun p:Nat.Primes => 1+(z:ℂ)*zah χ s p)
      (LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s):=by
  have hmul {m n:ℕ} (hmn:m.Coprime n) :
      zas χ z s (m*n) =
        zas χ z s m *
        zas χ z s n:=by
    rw [zas,zgs z s hmn]
    simp only [Nat.cast_mul,map_mul,zas]
    ring
  have hone:zas χ z s 1=1:=by
    simp [zas,zgt]
  have hzero:zas χ z s 0=0:=by
    simp [zas,zgv]
  have h:=EulerProduct.eulerProduct_hasProd hone (fun {m n} hmn => hmul hmn)
    (zgb χ hz hz1 hs) hzero
  have he (p:Nat.Primes) :
      (∑' e:ℕ,zas χ z s (p.val^e)) =
        1+(z:ℂ)*zah χ s p:=by
    have hpw:zaa z p.val=z:=by
      simpa only [pow_one,ite_true] using
        zcT z p.property (by omega:(1:ℕ) ≠ 0)
    rw [tsum_eq_sum (s:={0,1})]
    · simp [zas,zax,
        hpw,zah]
      ring
    · intro e he
      have he0:e ≠ 0:=by intro h; apply he; simp [h]
      have he1:e ≠ 1:=by intro h; apply he; simp [h]
      simp [zas,zax,
        zcT z p.property he0,he1]
  rw [show (fun p:Nat.Primes => ∑' e:ℕ,
    zas χ z s (p.val^e)) =
      (fun p => 1+(z:ℂ)*zah χ s p) from funext he] at h
  simpa only [zcQ,LSeries] using h
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def zaz {q:ℕ} (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,-Complex.log (1-zah χ s p)
theorem zff {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => -Complex.log (1-zah χ s p)):=by
  convert! (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1
theorem zbs {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re):Complex.exp (zaz χ s) = χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_exp_log hs
theorem zfg {q:ℕ} (χ:DirichletCharacter ℂ q)
    {σ:ℝ} (hσ:1 < σ) {s:ℂ} (hs:σ ≤ s.re) (p:Nat.Primes) :
    ‖-Complex.log (1-zah χ s p)‖ ≤ (3/2:ℝ)*(p.val:ℝ)^(-σ):=by
  have hhalf : ‖zah χ s p‖ ≤ 1/2:=
    (zaM χ p).trans
      (Complex.norm_prime_cpow_le_one_half p (hσ.trans_le hs))
  have hh:=Complex.norm_log_one_add_half_le_self
    (z:=-zah χ s p) (by simpa only [norm_neg] using hhalf)
  rw [norm_neg]
  calc
    _≤(3/2:ℝ)*‖zah χ s p‖:=by
      simpa only [sub_eq_add_neg,norm_neg] using hh
    _≤(3/2:ℝ)*‖(p.val:ℂ)^(-s)‖:=
      mul_le_mul_of_nonneg_left (zaM χ p) (by norm_num)
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (by linarith)
theorem zfe {q:ℕ} (χ:DirichletCharacter ℂ q)
    {σ:ℝ} (hσ:1 < σ) :
    DifferentiableOn ℂ (zaz χ) {s:ℂ | σ < s.re}:=by
  have hsum:Summable (fun p:Nat.Primes => (3/2:ℝ)*(p.val:ℝ)^(-σ)):=
    ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime).mul_left _
  apply Complex.differentiableOn_tsum_of_summable_norm hsum
  · intro p s hs
    have hw : ‖-zah χ s p‖ < 1:=by
      rw [norm_neg]
      exact ((zaM χ p).trans
        (Complex.norm_prime_cpow_le_one_half p (by dsimp at hs; linarith))).trans_lt (by norm_num)
    have hc:DifferentiableAt ℂ (fun t => zah χ t p) s:=
      (differentiableAt_id.neg.const_cpow (Or.inl
        (by exact_mod_cast p.property.ne_zero))).const_mul _
    exact (((differentiableAt_const (1:ℂ)).sub hc).clog
      (by simpa only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using
        Complex.mem_slitPlane_of_norm_lt_one hw)).neg.differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro p s hs
    exact zfg χ hσ hs.le p
theorem zfd {q:ℕ} (χ:DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (zaz χ) {s:ℂ | 1 < s.re}:=by
  intro s hs
  have hσ:1 < (1+s.re)/2:=by dsimp at hs; linarith
  have hm:s ∈ {t:ℂ | (1+s.re)/2 < t.re}:=by dsimp at hs ⊢; linarith
  exact (zfe χ hσ).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re) s hm
theorem zcP {q:ℕ}
    (χ:DirichletCharacter ℂ q) {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {s:ℂ} (hs:1 < s.re) :
    LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s =
      zaQ χ z s*Complex.exp ((z:ℂ)*zaz χ s):=by
  have hG:=zcR χ hz hz1 (show 1/2 < s.re by linarith)
  have hZ:=(zff χ hs).mul_left (z:ℂ)
  have hsum:=(hG.add hZ).hasSum.cexp
  rw [Summable.tsum_add hG hZ,tsum_mul_left,Complex.exp_add] at hsum
  have heq (p:Nat.Primes) :
      Complex.exp (zaI χ z s p+
        (z:ℂ)*(-Complex.log (1-zah χ s p))) =
      1+(z:ℂ)*zah χ s p:=by
    have hn : ‖(z:ℂ)*zah χ s p‖ < 1:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans_lt
        (((zaM χ p).trans
          (Complex.norm_prime_cpow_le_one_half p hs)).trans_lt (by norm_num))
    have hne:1+(z:ℂ)*zah χ s p ≠ 0:=by
      intro he
      have hv:(z:ℂ)*zah χ s p = -1:=by linear_combination he
      rw [hv,norm_neg,norm_one] at hn
      exact lt_irrefl _ hn
    have hcancel:zaI χ z s p+
        (z:ℂ)*(-Complex.log (1-zah χ s p)) =
        Complex.log (1+(z:ℂ)*zah χ s p):=by
      unfold zaI zaZ
      ring
    rw [hcancel,Complex.exp_log hne]
  have hp:HasProd (fun p:Nat.Primes => 1+(z:ℂ)*zah χ s p)
      (zaQ χ z s*Complex.exp ((z:ℂ)*zaz χ s)):=by
    have hf:(Complex.exp ∘ (fun p:Nat.Primes => zaI χ z s p+
        (z:ℂ)*(-Complex.log (1-zah χ s p)))) =
        (fun p => 1+(z:ℂ)*zah χ s p):=funext heq
    rw [hf] at hsum
    simpa only [zaQ,zaX,
      zaz] using hsum
  exact (zga χ hz hz1 hs).unique hp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Set
open scoped Topology
theorem zdw {f:ℂ → ℂ} {x:ℂ}
    (hf:ContinuousAt f x) (he:AnalyticAt ℂ (fun y => Complex.exp (f y)) x) :
    AnalyticAt ℂ f x:=by
  have hE:AnalyticAt ℂ Complex.exp (f x):=analyticAt_cexp
  have hd:deriv Complex.exp (f x) ≠ 0:=by
    rw [Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  let r:=hE.hasStrictDerivAt.localInverse _ _ _ hd
  have hr:AnalyticAt ℂ r (Complex.exp (f x)):=hE.analyticAt_localInverse hd
  have hi:(fun y => r (Complex.exp (f y))) =ᶠ[𝓝 x] f:=
    hf.eventually (hE.hasStrictDerivAt.eventually_left_inverse hd)
  have har:AnalyticAt ℂ (fun y => r (Complex.exp (f y))) x:=
    AnalyticAt.comp (f:=fun y => Complex.exp (f y)) hr he
  exact har.congr hi
theorem zev {U:Set ℂ} (hUc:IsSimplyConnected U) (hUo:IsOpen U)
    {g:ℂ → ℂ} (hg:AnalyticOnNhd ℂ g U) (hne : ∀ x ∈ U,g x ≠ 0) :
    ∃ f:ℂ → ℂ,AnalyticOnNhd ℂ f U ∧ ∀ x ∈ U,Complex.exp (f x)=g x:=by
  obtain ⟨f,hf,he⟩:=Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn
    (by rintro ⟨x,hx,heq⟩; exact hne x hx heq)
  refine ⟨f,fun x hx => ?_,he⟩
  apply zdw (hf.continuousAt (hUo.mem_nhds hx))
  apply (hg x hx).congr
  exact (Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) (fun y hy => he hy)).symm
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
theorem zeV (z:ℝ) {w v:ℂ} (he:Complex.exp w=v) :
    ‖Complex.exp ((z:ℂ)*w)‖ = ‖v‖^z:=by
  rw [←he,Complex.norm_exp,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,←Real.exp_mul]
  congr 1
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set Filter
open scoped Topology
theorem zdx {U:Set ℂ} (hU:IsOpen U) (hc:IsPreconnected U)
    {f g:ℂ → ℂ} (hf:AnalyticOnNhd ℂ f U) (hg:AnalyticOnNhd ℂ g U)
    (he : ∀ s ∈ U,Complex.exp (f s)=Complex.exp (g s))
    {x₀:ℂ} (hx₀:x₀ ∈ U) (h₀:f x₀=g x₀):EqOn f g U:=by
  have hd : ∀ s ∈ U,deriv f s=deriv g s:=by
    intro s hs
    have heq:(fun t => Complex.exp (f t)) =ᶠ[𝓝 s] (fun t => Complex.exp (g t)):=by
      filter_upwards [hU.mem_nhds hs] with t ht
      exact he t ht
    have hh:=((hf s hs).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq heq.symm).unique
      (hg s hs).differentiableAt.hasDerivAt.cexp
    rw [he s hs] at hh
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hh
  exact hU.eqOn_of_deriv_eq hc hf.differentiableOn hg.differentiableOn hd hx₀ h₀
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
def zaj (δ T:ℝ):Set ℂ:=
  (Complex.re ⁻¹' Ioo (1-δ) 2) ∩ (Complex.im ⁻¹' Ioo (-T) T)
theorem zdc (δ T:ℝ):IsOpen (zaj δ T):=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
theorem zdb (δ T:ℝ):Convex ℝ (zaj δ T):=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory
theorem zbE (z:ℝ) {x:ℝ} (hx:0 < x) {n:ℕ} (hn:n ≠ 0)
    (s:ℂ) :
    LSeries.term (fun n => (zaa z n:ℂ)) s n*Perron.f x s =
      (zaa z n:ℂ)*Perron.f (x/(n:ℝ)) s:=by
  rw [←zbB,zax]
  calc
    _=(zaa z n:ℂ)*(Perron.f x s*(n:ℂ)^(-s)):=by ring
    _ = _:=congrArg ((zaa z n:ℂ) * ·) (by
      simpa only [Complex.ofReal_natCast] using
        (Perron.f_mul_eq_f hx (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn) s))
theorem zgz (z:ℝ) {x σ:ℝ} (hx:0 < x) (hσ:1 < σ)
    (n:ℕ) :
    Integrable (fun t:ℝ => LSeries.term (fun n => (zaa z n:ℂ))
      ((σ:ℂ)+(t:ℂ)*I) n*Perron.f x ((σ:ℂ)+(t:ℂ)*I)):=by
  by_cases hn:n=0
  · subst n
    simp
  · simp_rw [zbE z hx hn]
    exact (Perron.isIntegrable (div_pos hx (by exact_mod_cast Nat.pos_of_ne_zero hn))
      (by linarith:σ ≠ 0) (by linarith:σ ≠ -1)).const_mul _
theorem zgA (z:ℝ) {x σ:ℝ} (hx:0 < x) (hσ:1 < σ)
    (n:ℕ) (hxn:x ≠ (n:ℝ)) :
    zac (fun s =>
      LSeries.term (fun n => (zaa z n:ℂ)) s n*Perron.f x s) σ =
      if (n:ℝ) < x then (zaa z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0:=by
  by_cases hn:n=0
  · subst n
    simp [zac,zai]
  have hn0:0 < (n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
  have he:(fun s => LSeries.term (fun n => (zaa z n:ℂ)) s n*Perron.f x s) =
      (fun s => (zaa z n:ℂ)*Perron.f (x/(n:ℝ)) s):=
    funext (zbE z hx hn)
  rw [he]
  have hc:zac (fun s => (zaa z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (zaa z n:ℂ)*zac (Perron.f (x/(n:ℝ))) σ:=by
    simp only [zac,zai,integral_const_mul,smul_eq_mul]
    ring
  rw [hc]
  by_cases hnx:(n:ℝ) < x
  · rw [if_pos hnx,Perron.formulaGtOne ((one_lt_div hn0).mpr hnx) (by linarith:0 < σ)]
    congr 1
    push_cast
    field_simp
  · rw [if_neg hnx]
    have hlt:x < (n:ℝ):=lt_of_le_of_ne (le_of_not_gt hnx) hxn
    have hv:=Perron.formulaLtOne (div_pos hx hn0) ((div_lt_one hn0).mpr hlt)
      (by linarith:0 < σ)
    simp only [zac,hv,smul_zero,mul_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zcN (s:ℂ) :
    s.im^2 ≤ ‖s‖*‖s+1‖:=by
  have h1:=Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s+1‖:=by simpa using Complex.abs_im_le_norm (s+1)
  have h:=mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs s.im]
theorem zfM {s:ℂ} (hs:1/2 ≤ s.re) :
    (1+s.im^2)/5 ≤ ‖s‖*‖s+1‖:=by
  have h1:(1/2:ℝ) ≤ ‖s‖:=hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have h2:(1/2:ℝ) ≤ ‖s+1‖:=by
    have h:=Complex.abs_re_le_norm (s+1)
    have hle:=le_abs_self (s+1).re
    simp only [Complex.add_re,Complex.one_re] at h hle
    linarith
  have hprod:(1/2:ℝ)*(1/2) ≤ ‖s‖*‖s+1‖:=
    mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
  nlinarith [zcN s]
theorem zbw {s:ℂ} (hs:1/2 ≤ s.re) :
    1/(‖s‖*‖s+1‖)≤5/(1+s.im^2):=by
  have hp:0 < (1+s.im^2)/5:=by positivity
  have h:=one_div_le_one_div_of_le hp (zfM hs)
  convert! h using 1; field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem zcD :
    ‖(1/(2*(Real.pi:ℂ)*I):ℂ)‖ = 1/(2*Real.pi):=by
  simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set MeasureTheory
theorem zgK {f:ℂ → ℂ} {σ T D:ℝ}
    (hT:0≤T) (hD:0≤D)
    (hf : ∀ t ∈ Ioc (-T) T,‖f ((σ:ℂ)+(t:ℂ)*I)‖ ≤ D/(1+t^2)) :
    ‖VIntegral f σ (-T) T‖ ≤ D*Real.pi:=by
  have hi:Integrable (fun t:ℝ => D/(1+t^2)):=by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul D
  rw [VIntegral,norm_smul,Complex.norm_I,one_mul,
    intervalIntegral.integral_of_le (by linarith : -T≤T)]
  calc
    _ ≤ ∫ t:ℝ in Ioc (-T) T,D/(1+t^2):=by
      apply norm_integral_le_of_norm_le hi.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf t ht
    _ ≤ ∫ t:ℝ,D/(1+t^2):=by
      apply setIntegral_le_integral hi
      filter_upwards with t
      positivity
    _=D*Real.pi:=by
      simp only [div_eq_mul_inv,integral_const_mul,integral_univ_inv_one_add_sq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory Set Filter Asymptotics
open scoped Topology
theorem zgC {a α:ℝ} (ha:0 < a) (hα:0 < α) (b:ℝ) :
    (fun L:ℝ => Real.exp (-a*L^α)) =o[atTop] (fun L => L^b):=by
  have h:=(isLittleO_exp_neg_mul_rpow_atTop ha (b/α)).comp_tendsto
    (tendsto_rpow_atTop hα)
  apply h.congr' (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  dsimp only [Function.comp_apply]
  rw [←Real.rpow_mul hL.le]
  congr 1
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter MeasureTheory Set
open scoped Topology
theorem zfa {σ:ℝ} (hσ:1 < σ) :
    ContinuousAt (fun x:ℝ => zac (Perron.f x) σ) 1:=by
  let B:ℝ → ℝ:=fun t => 5*(2:ℝ)^σ/(1+t^2)
  have hi:Integrable B:=by
    simpa only [B,div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*(2:ℝ)^σ)
  have hnear:Ioo (0:ℝ) 2 ∈ 𝓝 (1:ℝ):=Ioo_mem_nhds (by norm_num) (by norm_num)
  have hc:ContinuousAt (fun x:ℝ => ∫ t:ℝ,Perron.f x ((σ:ℂ)+(t:ℂ)*I)) 1:=by
    apply continuousAt_of_dominated
    · filter_upwards [hnear] with x hx
      exact (Perron.isIntegrable hx.1 (by linarith) (by linarith)).aestronglyMeasurable
    · filter_upwards [hnear] with x hx
      filter_upwards with t
      have hs:1/2≤((σ:ℂ)+(t:ℂ)*I).re:=by simp; linarith
      have hd:=zbw hs
      have hb:x^σ≤(2:ℝ)^σ:=Real.rpow_le_rpow hx.1.le hx.2.le (by linarith)
      change ‖(x:ℂ)^((σ:ℂ)+(t:ℂ)*I) /
        (((σ:ℂ)+(t:ℂ)*I)*((σ:ℂ)+(t:ℂ)*I+1))‖ ≤ _
      rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero] at *
      have hd' : 1/(‖(σ:ℂ)+(t:ℂ)*I‖*‖(σ:ℂ)+(t:ℂ)*I+1‖)≤5/(1+t^2):=by
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
          zero_add,add_zero] using hd
      calc
        _=x^σ*(1/(‖(σ:ℂ)+(t:ℂ)*I‖*‖(σ:ℂ)+(t:ℂ)*I+1‖)):=by ring
        _≤(2:ℝ)^σ*(5/(1+t^2)):=
          mul_le_mul hb hd' (by positivity) (by positivity)
        _=B t:=by dsimp [B]; ring
    · exact hi
    · filter_upwards with t
      unfold Perron.f
      apply ContinuousAt.div_const
      exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (by simpa only [ofReal_one] using one_mem_slitPlane)
  simpa only [zac,zai,smul_eq_mul,mul_assoc] using
    hc.const_mul ((1/(2*(Real.pi:ℂ)*I))*I)
theorem zeZ {σ:ℝ} (hσ:1 < σ) :
    zac (Perron.f 1) σ=0:=by
  have hcont:=(zfa hσ).continuousWithinAt (s:=Ioi (1:ℝ))
  have hright:(fun x:ℝ => zac (Perron.f x) σ) =ᶠ[𝓝[>] 1]
      (fun x => 1-1/(x:ℂ)):=by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Perron.formulaGtOne hx (by linarith)
  have hlim:Tendsto (fun x:ℝ => (1:ℂ)-1/(x:ℂ)) (𝓝[>] 1) (𝓝 0):=by
    have h:ContinuousAt (fun x:ℝ => (1:ℂ)-1/(x:ℂ)) 1:=by
      apply ContinuousAt.sub continuousAt_const
      exact continuousAt_const.div Complex.continuous_ofReal.continuousAt (by norm_num)
    simpa only [ofReal_one,div_one,sub_self] using h.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  exact tendsto_nhds_unique hcont (hlim.congr' hright.symm)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory
theorem zgB (z:ℝ) {x σ:ℝ} (hx:0 < x) (hσ:1 < σ)
    (n:ℕ) :
    zac (fun s =>
      LSeries.term (fun n => (zaa z n:ℂ)) s n*Perron.f x s) σ =
      if (n:ℝ) < x then (zaa z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0:=by
  by_cases hxn:x ≠ (n:ℝ)
  · exact zgA z hx hσ n hxn
  have hxn:x=(n:ℝ):=not_ne_iff.mp hxn
  have hn:n ≠ 0:=by intro hn; simp [hn] at hxn; linarith
  have he:(fun s => LSeries.term (fun n => (zaa z n:ℂ)) s n*Perron.f x s) =
      (fun s => (zaa z n:ℂ)*Perron.f (x/(n:ℝ)) s):=
    funext (zbE z hx hn)
  have hc:zac (fun s => (zaa z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (zaa z n:ℂ)*zac (Perron.f (x/(n:ℝ))) σ:=by
    simp only [zac,zai,integral_const_mul,smul_eq_mul]
    ring
  rw [he,hc,show x/(n:ℝ)=1 by rw [←hxn]; exact div_self hx.ne',zeZ hσ]
  simp only [mul_zero,hxn,lt_self_iff_false,ite_false]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zgI {x l B β γ μ C M:ℝ}
    (hx:0 < x) (hl:1≤l) (hC:0≤C) (hM:0≤M)
    (hβ:β+B ≤ μ) (hγ:γ-B ≤ μ) :
    (M*l^γ)*(x/l^B)+2*(C*x^2*l^β)/(x/l^B)≤(M+2*C)*x*l^μ:=by
  have hl0:0 < l:=by linarith
  have hpow:0 < l^B:=Real.rpow_pos_of_pos hl0 B
  have hfirst:(M*l^γ)*(x/l^B)=M*x*l^(γ-B):=by
    rw [Real.rpow_sub hl0]
    ring
  have hsecond:2*(C*x^2*l^β)/(x/l^B)=2*C*x*l^(β+B):=by
    rw [Real.rpow_add hl0]
    field_simp
  rw [hfirst,hsecond]
  have hb:=Real.rpow_le_rpow_of_exponent_le hl hβ
  have hg:=Real.rpow_le_rpow_of_exponent_le hl hγ
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0≤2*C*x by positivity),
    mul_le_mul_of_nonneg_left hg (show 0≤M*x by positivity)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeo {a:ℂ} {x y t:ℝ}
    (ha : ‖a‖ ≤ 1) (hxy:x≤y) :
    ‖a*((max (y-t) 0-max (x-t) 0):ℝ) -
      ((y-x):ℂ)*(if t≤x then a else 0)‖ ≤
      if x < t ∧ t≤y then y-x else 0:=by
  by_cases htx:t≤x
  · have hty:t≤y:=htx.trans hxy
    rw [if_pos htx,if_neg (by exact fun h => (not_lt_of_ge htx) h.1),
      max_eq_left (by linarith:0≤y-t),max_eq_left (by linarith:0≤x-t)]
    have he:((y-t-(x-t):ℝ):ℂ)=(y-x:ℂ):=by push_cast; ring
    rw [he,mul_comm a,sub_self,norm_zero]
  · have hxt:x < t:=lt_of_not_ge htx
    by_cases hty:t≤y
    · rw [if_neg htx,if_pos ⟨hxt,hty⟩,mul_zero,sub_zero,
        max_eq_left (by linarith:0≤y-t),max_eq_right (by linarith:x-t≤0),sub_zero,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤y-t)]
      calc
        _≤1*(y-t):=mul_le_mul_of_nonneg_right ha (by linarith)
        _ ≤ _:=by linarith
    · rw [if_neg htx,if_neg (by exact fun h => hty h.2),mul_zero,sub_zero,
        max_eq_right (by linarith:y-t≤0),max_eq_right (by linarith:x-t≤0),sub_self]
      simp
theorem zex {ι:Type*} (s:Finset ι)
    (a:ι → ℂ) (t:ι → ℝ) (ha : ∀ i ∈ s,‖a i‖ ≤ 1) {x y:ℝ} (hxy:x≤y) :
    ‖(∑ i ∈ s,a i*(max (y-t i) 0:ℝ)) -
       (∑ i ∈ s,a i*(max (x-t i) 0:ℝ)) -
       ((y-x):ℂ)*(∑ i ∈ s,if t i≤x then a i else 0)‖ ≤
      (s.filter (fun i => x < t i ∧ t i≤y)).card*(y-x):=by
  have he:(∑ i ∈ s,a i*(max (y-t i) 0:ℝ)) -
       (∑ i ∈ s,a i*(max (x-t i) 0:ℝ)) -
       ((y-x):ℂ)*(∑ i ∈ s,if t i≤x then a i else 0) =
      ∑ i ∈ s,(a i*((max (y-t i) 0-max (x-t i) 0):ℝ) -
        ((y-x):ℂ)*(if t i≤x then a i else 0)):=by
    simp only [sum_sub_distrib,mul_sum,Complex.ofReal_sub,mul_sub]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s,‖a i*((max (y-t i) 0-max (x-t i) 0):ℝ) -
        ((y-x):ℂ)*(if t i≤x then a i else 0)‖:=norm_sum_le _ _
    _ ≤ ∑ i ∈ s,if x < t i ∧ t i≤y then y-x else 0:=
      sum_le_sum (fun i hi => zeo (ha i hi) hxy)
    _ = _:=by rw [←sum_filter]; simp; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory Finset
noncomputable def zaY {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z x:ℝ):ℂ:=∑ n ∈ range (⌊x⌋₊+1),
      (zaa z n:ℂ)*χ (n:ZMod q)*(1-(n:ℂ)/(x:ℂ))
private theorem zcY {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) (s:ℂ) (n:ℕ) :
    LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s n =
      χ (n:ZMod q)*LSeries.term (fun n => (zaa z n:ℂ)) s n:=by
  rw [←zcQ,←zbB]
  dsimp [zas]
  ring
private theorem zed {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) {x σ:ℝ} (hx:0 < x) (hσ:1 < σ) (n:ℕ) :
    Integrable (fun t:ℝ =>
      LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
        ((σ:ℂ)+(t:ℂ)*I) n*Perron.f x ((σ:ℂ)+(t:ℂ)*I)):=by
  simp_rw [zcY,mul_assoc]
  exact (zgz z hx hσ n).const_mul _
theorem zgp {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z x σ:ℝ} (hz:0≤z) (hz1:z≤1) (hx:0 < x) (hσ:1 < σ) :
    zac (fun s =>
      LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s*Perron.f x s) σ =
    ∑' n:ℕ,zac (fun s =>
      LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s n*Perron.f x s) σ:=by
  have ha:LSeriesSummable (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) (σ:ℂ):=by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ (by simpa using hσ)
    intro n _
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    simpa only [Complex.norm_real,Real.norm_eq_abs] using zbD hz hz1 n
  have hn:Summable (fun n:ℕ => ∫ t:ℝ,
      ‖LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
          ((σ:ℂ)+(t:ℂ)*I) n*Perron.f x ((σ:ℂ)+(t:ℂ)*I)‖):=by
    have heq (n:ℕ) (t:ℝ) :
        ‖LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
          ((σ:ℂ)+(t:ℂ)*I) n*Perron.f x ((σ:ℂ)+(t:ℂ)*I)‖ =
        ‖LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) (σ:ℂ) n‖ *
          ‖Perron.f x ((σ:ℂ)+(t:ℂ)*I)‖:=by
      rw [norm_mul]
      congr 1
      simp [LSeries.norm_term_eq]
    simp_rw [heq,integral_const_mul]
    exact ha.norm.mul_right _
  have he:=integral_tsum_of_summable_integral_norm
    (zed χ z hx hσ) hn
  simp only [zac,zai,smul_eq_mul]
  rw [tsum_mul_left,tsum_mul_left,he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => tsum_mul_right.symm)
theorem zgr {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) {x σ:ℝ} (hx:0 < x) (hσ:1 < σ) (n:ℕ) :
    zac (fun s =>
      LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s n*Perron.f x s) σ =
      if (n:ℝ) < x then (zaa z n:ℂ)*χ (n:ZMod q)*(1-(n:ℂ)/(x:ℂ)) else 0:=by
  have hm:zac (fun s =>
      LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s n*Perron.f x s) σ =
      χ (n:ZMod q)*zac (fun s =>
        LSeries.term (fun n => (zaa z n:ℂ)) s n*Perron.f x s) σ:=by
    simp only [zcY,mul_assoc,zac,zai,
      smul_eq_mul,integral_const_mul]
    ring
  rw [hm,zgB z hx hσ n]
  split_ifs <;> ring
theorem zgq {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z x σ:ℝ} (hz:0≤z) (hz1:z≤1) (hx:0 < x) (hσ:1 < σ) :
    zac (fun s =>
      LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s*Perron.f x s) σ =
      zaY χ z x:=by
  rw [zgp χ hz hz1 hx hσ]
  simp_rw [zgr χ z hx hσ]
  rw [tsum_eq_sum (s:=range (⌊x⌋₊+1))]
  · apply sum_congr rfl
    intro n hn
    have hnle:n ≤ ⌊x⌋₊:=by simpa only [mem_range,Nat.lt_succ_iff] using hn
    have hnreal:(n:ℝ)≤x:=(Nat.le_floor_iff hx.le).mp hnle
    rcases hnreal.lt_or_eq with hlt | heq
    · exact if_pos hlt
    · rw [heq,if_neg (lt_irrefl x)]
      have heqc:(n:ℂ)=(x:ℂ):=by exact_mod_cast heq
      rw [heqc,div_self (by exact_mod_cast hx.ne'),sub_self,mul_zero]
  · intro n hn
    have hnle : ¬n ≤ ⌊x⌋₊:=by simpa only [mem_range,Nat.lt_succ_iff] using hn
    have hnreal : ¬(n:ℝ)≤x:=by simpa only [Nat.le_floor_iff hx.le] using hnle
    exact if_neg (not_lt_of_ge (le_of_lt (lt_of_not_ge hnreal)))
end JointDickman
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma zfc {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤M)
    (hr:0 < r) (hz:0≤z) (hzr:z < r)
    (hb : ∀ n,|a n| ≤ M/r^n) (N:ℕ) :
    |∑' n:ℕ,a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):=by
  have hρ:0≤z/r:=div_nonneg hz hr.le
  have hρ1:z/r < 1:=(div_lt_one hr).mpr hzr
  have hg:=(summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n:ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _≤(M/r^(n+N))*z^(n+N):=mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _=M*(z/r)^(n+N):=by rw [div_pow]; ring
      _ = _:=by rw [pow_add]; ring
  have hn:=hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n:ℕ,a (n+N)*z^(n+N)‖:=(Real.norm_eq_abs _).symm
    _ ≤ ∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum hbound hg
    _ = _:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma zfJ {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
    (hM:0≤M) (hr:0 < r) (hz:1 < z) (hzr:z < r)
    (hb : ∀ n,|a n| ≤ M/r^n) (ha0:1-R≤a 0)
    (ha : ∀ n,-R≤a n) (hN:1≤N)
    (hvalue:(∑' n:ℕ,a n*z^n)≤R/(z-1))
    (htail:M*(z/r)^N/(1-z/r)≤1/2) :
    (z-1)/2≤R*z^N:=by
  have heach : ∀ n,(if n=0 then 1 else (0:ℝ)) - R*z^n≤a n*z^n:=by
    intro n
    by_cases hn:n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum:=Finset.sum_le_sum (s:=range N) (fun n _ => heach n)
  have hzero:(∑ n ∈ range N,if n=0 then 1 else (0:ℝ))=1:=by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail':=zfc hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n:ℕ,a (n+N)*z^(n+N):=by
    have:=(abs_le.mp (htail'.trans htail)).1
    linarith
  have hs:Summable (fun n:ℕ => a n*z^n):=by
    have hρ:0≤z/r:=by positivity
    have hρ1:z/r < 1:=(div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _≤(M/r^n)*z^n:=mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _=M*(z/r)^n:=by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp:=hs.sum_add_tsum_nat_add N
  have hm:1/2≤R/(z-1)+R*(∑ n ∈ range N,z^n):=by linarith
  have hgeom:=geom_sum_mul z N
  have hv:=(le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ)≤(R+R*(∑ n ∈ range N,z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid:R+R*(∑ n ∈ range N,z^n)*(z-1)=R*z^N:=by
    rw [mul_assoc R,hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def zav (H:ℂ → ℂ) (n:ℕ):ℝ:=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma zfR {H:ℂ → ℂ} {r z:ℝ}
    (hf:DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => zav H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
  have hmem:((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r:=by
    rw [Metric.mem_ball,dist_eq_norm]
    have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs:=(Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert! hs using 1
  funext n
  dsimp [zav]
  have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
  rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
lemma zfS {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
    (hf:DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r,‖H s‖ ≤ M) (n:ℕ) :
    |zav H n| ≤ M/r^n:=by
  have hder:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact:(n.factorial:ℝ) ≠ 0:=by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
    _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [norm_pow]
    _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
    _ = _:=by field_simp
lemma zfT (R:ℝ) (n:ℕ) :
    zav (fun s:ℂ => (R:ℂ)/(s-1)) n=R:=by
  unfold zav
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi:iteratedDeriv n (fun s:ℂ => (s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf:(n.factorial:ℂ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero n
  have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow]; simp
  have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
    calc
      _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
      _ = _:=by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]
lemma zfV {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
    (hG:AnalyticAt ℂ G 2) (n:ℕ) :
    zav (fun s => F s-G s) n=zav F n-zav G n:=by
  unfold zav
  have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]
open scoped ComplexOrder in
lemma zfQ {a:ℕ → ℂ} (ha : ∀ n,0≤a n)
    (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
    0≤zav (LSeries a) n:=by
  have h:=LSeries.iteratedDeriv_alternating ha hc n
  have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
  have hr:=(Complex.nonneg_iff.mp h).1
  unfold zav
  have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma zdm {a:ℕ → ℂ} (ha : ∀ n,0≤a n)
    (ha1:1≤a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1≤(LSeries a 2).re:=by
  have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl:=hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm:LSeries.term a 2 1=a 1:=by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma zfU {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
    (ha : ∀ n,0≤a n) (ha1:1≤a 1)
    (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R≤(H 2).re ∧ ∀ n,-R≤zav H n:=by
  have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2:=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h:=zdm ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold zav
    rw [he.iteratedDeriv_eq]
    change -R≤zav (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [zfV hL hP,zfT]
    linarith [zfQ ha hc n]
lemma zfK {a:ℕ → ℝ} {R A Q z ε:ℝ}
    (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q)
    (hz:1 < z) (hz1:z≤5/4) (hzε:60*(z-1) ≤ ε)
    (hb : ∀ n,|a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0:1-R≤a 0) (ha : ∀ n,-R≤a n)
    (hv:(∑' n:ℕ,a n*z^n)≤R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε)≤R:=by
  have hQ0:0 < Q:=by linarith
  have hQ1:1≤Q:=by linarith
  have hlogQ:0 < Real.log Q:=Real.log_pos (by linarith)
  have hz0:0 < z:=by linarith
  have hlogz:0 < Real.log z:=Real.log_pos hz
  let N:ℕ:=⌈60*Real.log Q⌉₊
  have hNlo:60*Real.log Q≤(N:ℝ):=Nat.le_ceil _
  have hNhi:(N:ℝ) < 60*Real.log Q+1:=Nat.ceil_lt_add_one (by positivity)
  have hN:1≤N:=by
    have:0 < (N:ℝ):=lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1≤N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ:0≤z/(3/2):=by positivity
  have hρ1:z/(3/2)≤5/6:=by linarith
  have hlogρ:Real.log (5/6:ℝ) ≤ -(1/6:ℝ):=by
    have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 5/6)
    linarith
  have hdecay:(z/(3/2))^N≤Q^(-10:ℝ):=by
    calc
      _≤(5/6:ℝ)^N:=pow_le_pow_left₀ hρ hρ1 N
      _=Real.exp (Real.log (5/6:ℝ)*(N:ℝ)):=by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num:(0:ℝ) < 5/6)]
      _≤Real.exp (Real.log Q*(-10)):=by
        apply Real.exp_le_exp.mpr
        have hN0:(0:ℝ)≤N:=Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _:=(Real.rpow_def_of_pos hQ0 _).symm
  have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
    have hden:0 < 1-z/(3/2):=by linarith
    have hpow:Q^4*Q^(-10:ℝ)≤Q⁻¹:=by
      calc
        _=Q^(-6:ℝ):=by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _≤Q^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _=Q⁻¹:=Real.rpow_neg_one Q
    have hp:(A*Q^4)*(z/(3/2))^N≤A/Q:=by
      calc
        _≤(A*Q^4)*Q^(-10:ℝ):=mul_le_mul_of_nonneg_left hdecay (by positivity)
        _≤A*Q⁻¹:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _:=by rw [div_eq_mul_inv]
    have hAQ:A/Q≤1/12:=(div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres:=zfJ (by positivity:(0:ℝ)≤A*Q^4)
    (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb ha0 ha hN hv htail
  have hzpow:z^N≤z*Q^ε:=by
    have hlogz' : 60*Real.log z ≤ ε:=by
      have:=Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _=Real.exp (Real.log z*(N:ℝ)):=by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _≤Real.exp (Real.log z+(Real.log Q)*ε):=by
        apply Real.exp_le_exp.mpr
        have h1:=mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2:=mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _:=by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR:0≤R:=by
    by_contra! h
    have:=mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2≤R*(z*Q^ε):=hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zaB:ℂ → ℂ:=
  zaq (zar (fun _ => 1)) 1
lemma zdd {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ zaB s:=
  zbt zero_le_one (fun _ ht => zbn ht.le) hs
lemma zgP {s:ℂ} (hs:1 < s.re) :
    zaB s=riemannZeta s-1/(s-1):=by
  rw [zaB,zbu (zaU (by simp))
    zero_le_one (fun _ ht => zbn ht.le) hs,zbi]
  rw [show (fun _:ℕ => (1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma zfb {s:ℂ} (hs:0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s=(s-1)*zaB s+1:=by
  have hF:AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re}:=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*zaB s+1) {s:ℂ | 0 < s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zdd hz)).add_const 1).differentiableWithinAt
  have he:DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s:ℂ => (s-1)*zaB s+1:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
    have hz1:z ≠ 1:=by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zgP hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zde {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
    zaB s=riemannZeta s-1/(s-1):=by
  have h:=zfb hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn:s-1 ≠ 0:=sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma zcL {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
    (hb : ∀ t,1 < t → ‖zae f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    ‖zaq f c s‖ ≤ ‖c‖+‖s‖*D/s.re:=by
  have h:=zcl zero_lt_one hD (zaT f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*zaw (zae f c) 1 s‖:=norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re):=by rw [norm_mul]; gcongr
    _ = _:=by ring
lemma zbl {s:ℂ} (hs:s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:=by
  have hd:=Metric.mem_closedBall.mp hs
  have hr:=Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith
lemma zdf {s:ℂ} (hs:s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zaB s‖ ≤ 17:=by
  obtain ⟨hre,hnorm⟩:=zbl hs
  have hp:0 < s.re:=by linarith
  have h:=zcL zero_le_one (fun _ ht => zbn ht.le) hp
  change ‖zaB s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re≤16:=(div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma zba {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):=by
  obtain ⟨hre,hnorm⟩:=zbl hs
  have hp:0 < s.re:=by linarith
  have hb:=zcL (by positivity:(0:ℝ)≤q+1)
    (fun t _ => zaS hχ t) hp
  rw [zaW hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]
noncomputable def zaJ (P:ℂ → ℂ) (s:ℂ):ℂ:=
  zaB s*P s+dslope P 1 s
lemma zfE {P:ℂ → ℂ}
    (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (zaJ P) {s:ℂ | 0 < s.re}:=by
  have hs : {s:ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ):=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd:=(Complex.differentiableOn_dslope hs).mpr hP
  have hz:DifferentiableOn ℂ zaB {s:ℂ | 0 < s.re}:=
    fun s hs => (zdd hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma zcM {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
    zaJ P s=riemannZeta s*P s-P 1/(s-1):=by
  rw [zaJ,zde hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma zfD {P:ℂ → ℂ} {B:ℝ}
    (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0≤B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),‖P s‖ ≤ B) :
    DiffContOnCl ℂ (zaJ P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ),‖zaJ P s‖ ≤ 21*B:=by
  have hsRe (s:ℂ) (hs:s ∈ Metric.closedBall 2 (7/4:ℝ)):0 < s.re:=by
    have:=(zbl hs).1
    linarith
  have hder (s:ℂ) (hs:s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B:=by
    have hsub:Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ):=by
      intro z hz
      have hdist:=dist_triangle z s (2:ℂ)
      have hz':=Metric.mem_closedBall.mp hz
      have hs':=Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff:DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)):=by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert! h using 1; ring
  have hone:(1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ):=by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s:ℂ) (hs:s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B:=by
    by_cases hs1:s=1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd:=(convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
    exact (zfE hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs':=Metric.closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
    calc
      _ ≤ ‖zaB s*P s‖+‖dslope P 1 s‖:=norm_add_le _ _
      _≤17*B+4*B:=by rw [norm_mul]; gcongr; exact zdf hs'; exact hb s hs'; exact hdslope s hs
      _ = _:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def zam (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
  ∀ k:ℕ,f (p^k)=g (p^k)
lemma zam.refl (p:ℕ) (f:ArithmeticFunction ℂ):zam p f f:=fun _ => rfl
lemma zam.mul {p:ℕ} (hp:p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf:zam p f f') (hg:zam p g g'):zam p (f*g) (f'*g'):=by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩:=(Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩:=(Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma zcF {p:ℕ} (hp:p.Prime) (k:ℕ) :
    (ArithmeticFunction.zeta:ArithmeticFunction ℂ) (p^k)=1:=by
  simp [hp.ne_zero]
lemma zcE {p:ℕ} (hp:p.Prime) (k:ℕ) :
    (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
  cases k with
  | zero => simp
  | succ k =>
    have hn:p^(k+1) ≠ 1:=by
      have h:1 < p^(k+1):=one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma zaG {q p:ℕ} (χ:DirichletCharacter ℂ q) (hp:p.Prime) (k:ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:=by
  simp [toArithmeticFunction,hp.ne_zero]
lemma zbj {f g:ArithmeticFunction ℂ}
    (hf : ∀ n,0≤f n) (hg : ∀ n,0≤g n) (n:ℕ):0≤(f*g) n:=by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def zat {q r:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r):ArithmeticFunction ℂ:=
  ArithmeticFunction.zeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma zbY {q r:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) :
    (zat χ ψ).IsMultiplicative:=by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma zbX {q r:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) :
    zat χ ψ=zat ψ χ:=by
  unfold zat
  rw [ArithmeticFunction.pmul_comm]
  ring
lemma zca {q r p:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) (hp:p.Prime)
    (hχ:χ (p:ZMod q)=0) :
    zam p (zat χ ψ) ψ.zetaMul:=by
  have hf:zam p (toArithmeticFunction (χ ·)) 1:=by
    intro k
    rw [zaG χ hp,hχ,zcE hp]
  have hh:zam p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
    intro k
    rw [ArithmeticFunction.pmul_apply,zaG χ hp,zaG ψ hp,
      hχ,←mul_pow,zero_mul,zcE hp]
  have h:=((zam.refl p (ArithmeticFunction.zeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
    (zam.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,zat,DirichletCharacter.zetaMul] using h
lemma zbZ {q r p:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) (hp:p.Prime)
    (hχ:χ (p:ZMod q)=1) :
    zam p (zat χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
  have hf:zam p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta:=by
    intro k
    rw [zaG χ hp,hχ,one_pow,zcF hp]
  have hh:zam p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)):=by
    intro k
    rw [ArithmeticFunction.pmul_apply,zaG χ hp,hχ,one_pow,one_mul]
  have h:=((zam.refl p (ArithmeticFunction.zeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
    (zam.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he:(ArithmeticFunction.zeta:ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:=by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,zat] using h
lemma zdB {q r p:ℕ}
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) (hp:p.Prime)
    (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
    zam p (zat χ ψ) (χ.zetaMul*χ.zetaMul):=by
  have hg:zam p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
    intro k
    rw [zaG ψ hp,zaG χ hp,hχ,hψ]
  have hh:zam p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta:=by
    intro k
    rw [ArithmeticFunction.pmul_apply,zaG χ hp,zaG ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,zcF hp]
  have h:=((zam.refl p (ArithmeticFunction.zeta:ArithmeticFunction ℂ)).mul hp
    (zam.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he:(ArithmeticFunction.zeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul:=by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,zat] using h
lemma zdy {q r:ℕ} {χ:DirichletCharacter ℂ q}
    {ψ:DirichletCharacter ℂ r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
    0≤zat χ ψ n:=by
  have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤zat χ ψ (p^k):=by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [zca χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [zbZ χ ψ hp h1 k]
      exact zbj (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [zbX χ ψ,zca ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [zbX χ ψ,zbZ ψ χ hp h1 k]
        exact zbj (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [zdB χ ψ hp hm hm' k]
        exact zbj (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(zbY χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod,Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma zfp {q:ℕ} {χ:DirichletCharacter ℂ q} (hχ:χ^2=1)
    (a:ZMod q):(χ a).im=0:=by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma zfB {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
    (hf : ∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤D)
    (hb : ∀ t,1< t → ‖zae f c t‖ ≤ D) {x:ℝ} (hx:0< x) :
    (zaq f c x).im=0:=by
  have hi:=zbm zero_lt_one hD (zaT f c) hb
    (show 0<(x:ℂ).re from hx)
  have he:(zaw (zae f c) 1 x).im=0:=by
    unfold zaw
    change RCLike.im (∫ t in Ioi (1:ℝ),zae f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤ t)]
      rfl
    change (zae f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz:(zae f c t).im=0:=by simp [zae,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [zaq,Complex.mul_im,hc,he]
lemma zaP {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0< x):(χ.LFunction x).im=0:=by
  rw [←zaW hχ hx]
  apply zfB _ (by simp) (by positivity:(0:ℝ)≤ q+1)
    (fun t _ => zaS hχ t) hx
  intro n
  simp only [zar]
  split_ifs <;> simp [zfp hχ2]
lemma zaK {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1< s.re) :
    LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:=by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma zbb {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1< s.re) :
    LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s = χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma zbM {s:ℂ} (hs:1< s.re) :
    LSeries (ArithmeticFunction.zeta:ArithmeticFunction ℂ) s=riemannZeta s:=by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma zbL {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1< s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
  have hz:LSeriesSummable (ArithmeticFunction.zeta:ArithmeticFunction ℂ) s:=by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (zaK χ hs),zbb χ hs,zbM hs]
open scoped ComplexOrder in
lemma zfn {q:ℕ} [NeZero q]
    {χ:DirichletCharacter ℂ q} (hχ2:χ^2=1) {x:ℝ} (hx:1< x) :
    0<(χ.LFunction x).re:=by
  have hp:=LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)< x by exact_mod_cast hx))
  rw [zbL χ hx] at hp
  have hr:=(Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma zfo {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:=by
  have hc:Continuous (fun x:ℝ => (χ.LFunction x).re):=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn:0≤(χ.LFunction 1).re:=by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (zfn hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using zaP hχ hχ2 (x:=1) zero_lt_one
lemma zfm {q:ℕ} [NeZero q]
    {χ:DirichletCharacter ℂ q} (hχ:χ≠1) (hχ2:χ^2=1)
    {β:ℝ} (hβ:0<β) (hβ1:β≤1)
    (hz : ∀ x ∈ Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
  by_contra! hn
  have hc:Continuous (fun x:ℝ => (χ.LFunction x).re):=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(zfo hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using zaP hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def zap {q r:ℕ} (χ:DirichletCharacter ℂ q)
    (ψ:DirichletCharacter ℂ r):DirichletCharacter ℂ (q*r):=
  χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma zdD {q m:ℕ} (χ:DirichletCharacter ℂ q) (hqm:q∣m)
    {n:ℕ} (hn:n.Coprime m) :
    χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):=by
  have h:=χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h
lemma zfj {q r n:ℕ} (χ:DirichletCharacter ℂ q)
    (ψ:DirichletCharacter ℂ r):zap χ ψ (n:ZMod (q*r))=
      χ (n:ZMod q)*ψ (n:ZMod r):=by
  by_cases hn:n.Coprime (q*r)
  · simp only [zap,MulChar.mul_apply,zdD _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq:n.Coprime q
    · have hr : ¬n.Coprime r:=fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma zfl {q r:ℕ} {χ:DirichletCharacter ℂ q}
    {ψ:DirichletCharacter ℂ r} (hχ:χ^2=1) (hψ:ψ^2=1) :
    (zap χ ψ)^2=1:=by
  simp [zap,mul_pow,←map_pow,hχ,hψ]
lemma zfk {q r:ℕ} [NeZero q] [NeZero r]
    {χ:DirichletCharacter ℂ q} {ψ:DirichletCharacter ℂ r}
    (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
    zap χ ψ≠1:=by
  intro h
  have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [←map_pow,hψ2,map_one]
  have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):=by
    calc
      _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q):=by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc:=congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma zcI {q r:ℕ} (χ:DirichletCharacter ℂ q)
    (ψ:DirichletCharacter ℂ r) :
    toArithmeticFunction (zap χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
  ext n
  by_cases hn:n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,zfj]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zdg {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
    (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re})
    (hB:0≤ B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B)
    (hA:0≤ A) (hQ:2≤ Q) (hQA:12*A≤ Q) (hBQ:21*B≤ A*Q^4)
    (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
    (ha : ∀ n,0≤ a n) (ha1:1≤ a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s:ℂ,1< s.re → LSeries a s=riemannZeta s*P s)
    (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
  let H:=zaJ P
  have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩:=zfD hP hB hb
  have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
    have hs1:s≠1:=by intro h; simp [h] at hs
    rw [show H s=zaJ P s from rfl,zcM (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):=haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩:=zfU ha ha1 hac he
  have hz:1<2-β:=by linarith
  have hz0:0<2-β:=by linarith
  have hzr:2-β<(3/2:ℝ):=by linarith
  have hv:(∑' n:ℕ,zav H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
    rw [(zfR hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0:0<β:=by linarith
    have hβne:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (zaJ P β).re≤_
    rw [zcM hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):=by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n:ℕ) : |zav H n|≤(A*Q^4)/(3/2)^n:=by
    apply (zfS (by norm_num:(0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr:=zfK (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [zav] using ha0) han hv
  convert! hr using 1
  congr 2
  ring
lemma zgQ {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
    (riemannZeta β).re<0:=by
  have hβ0:0<β:=by linarith
  have hβne:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
  have hmem:(β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ):=by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith:β-2<0)]
    linarith
  have hb:=(Complex.re_le_norm (zaB β)).trans (zdf hmem)
  rw [zde hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd:1/(β-1)≤-100:=(div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma zbN {s:ℂ} (hs:1< s.re) :
    LSeriesSummable (ArithmeticFunction.zeta:ArithmeticFunction ℂ) s:=by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma zdz {q r:ℕ} [NeZero q] [NeZero r]
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) {s:ℂ} (hs:1< s.re) :
    LSeriesSummable (zat χ ψ) s:=by
  rw [zat,←zcI]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (zbN hs) (zaK χ hs))
      (zaK ψ hs)) (zaK (zap χ ψ) hs)
lemma zdl {q r:ℕ} [NeZero q] [NeZero r]
    (χ:DirichletCharacter ℂ q) (ψ:DirichletCharacter ℂ r) {s:ℂ} (hs:1< s.re) :
    LSeries (zat χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(zap χ ψ).LFunction s):=by
  have hz:=zbN hs
  have hχ:=zaK χ hs
  have hψ:=zaK ψ hs
  have hp:=zaK (zap χ ψ) hs
  rw [zat,←zcI,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,zbM hs,
    zbb χ hs,zbb ψ hs,
    zbb (zap χ ψ) hs]
  ring
lemma zfq {q:ℕ} [NeZero q]
    {χ:DirichletCharacter ℂ q} (hχ:χ≠1) (hχ2:χ^2=1)
    {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
    (hq:(4032:ℝ)≤ q+1) (hz : ∀ x ∈ Set.Icc β 1,χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
  have hQ:(2:ℝ)≤ q+1:=by linarith
  have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
  have hv:(riemannZeta β*χ.LFunction β).re≤0:=by
    rw [Complex.mul_re,zaP hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zgQ hβ hβ1).le
      (zfm hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zdg (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => zba hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => zbL χ hs) hv
    (by simpa using zaP hχ hχ2 (x:=1) zero_lt_one)
lemma zdA {q r:ℕ} [NeZero q] [NeZero r]
    {χ:DirichletCharacter ℂ q} {ψ:DirichletCharacter ℂ r}
    (hχ:χ≠1) (hψ:ψ≠1) (hp:zap χ ψ≠1)
    {s:ℂ} (hs:s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(zap χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
  have hq0:(0:ℝ)≤ q:=Nat.cast_nonneg q
  have hr0:(0:ℝ)≤ r:=Nat.cast_nonneg r
  have hp':=zba hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
      simp only [norm_mul]
      gcongr
      · exact zba hχ hs
      · exact zba hψ hs
    _ ≤ _:=by nlinarith [mul_nonneg hq0 hr0]
lemma zdC {q r:ℕ} [NeZero q] [NeZero r]
    {χ:DirichletCharacter ℂ q} {ψ:DirichletCharacter ℂ r}
    (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
    (hp:zap ψ χ≠1) {β ε:ℝ}
    (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
    (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤ q+1) (hq1:(2:ℝ)≤ q+1)
    (hz:ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(zap ψ χ).LFunction 1‖:=by
  let P:=fun s => ψ.LFunction s*χ.LFunction s*(zap ψ χ).LFunction s
  have hd:Differentiable ℂ P:=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs => zdA hψ hχ hp hs
  have hiψ:(ψ.LFunction 1).im=0:=by simpa using zaP hψ hψ2 (x:=1) zero_lt_one
  have hiχ:(χ.LFunction 1).im=0:=by simpa using zaP hχ hχ2 (x:=1) zero_lt_one
  have hip:((zap ψ χ).LFunction 1).im=0:=by
    simpa using zaP hp (zfl hψ2 hχ2) (x:=1) zero_lt_one
  have hreal:(P 1).im=0:=by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR:=zdg (P:=P) (a:=zat ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (zdy hψ2 hχ2)
    (by simp only [(zbY ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => zdz ψ χ hs))
    (fun s hs => zdl ψ χ hs) (by simp [P,hz]) hreal
  have:=hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this
lemma zfs {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
    ∃ c Q₀:ℝ,0< c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
  classical
  let β₀:ℝ:=1-ε/240
  have hβ₀:99/100≤β₀:=by dsimp [β₀]; linarith
  have hβ₀1:β₀<1:=by dsimp [β₀]; linarith
  by_cases hex : ∃ r:ℕ,∃ ψ:DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1,ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:=hex
    have hβ1:β<1:=lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ:99/100≤β:=hβ₀.trans hβI.1
    have hβε:60*(1-β)≤ε/2:=by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩:=LFunction_norm_small_power (by linarith:0<ε/4)
      (by linarith:ε/4≤1/2)
    let D:ℝ:=3*((r:ℝ)+3)
    let U:ℝ:=‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD:0< D:=by dsimp [D]; positivity
    have hU:0< U:=by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c:ℝ:=(1-β)/(2*(2-β))/U
    have hc:0< c:=div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1:(2:ℝ)≤ q+1:=by have:=(le_max_right _ _).trans hq; have:(0:ℝ)≤ r:=Nat.cast_nonneg r; linarith
    have hqr:r+1≠q:=by
      have hr:=(le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp:zap ψ χ≠1:=
      zfk hψprim hχprim hχ2 hqr
    have hl:=zdC hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb:=hgrowth ((r+1)*q) (zap ψ χ) hp 1 (by simp; linarith)
    have hQ0:0<(q:ℝ)+1:=by positivity
    have he:2*(ε/4)=ε/2:=by ring
    rw [he] at hb
    have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(zap ψ χ).LFunction 1‖≤ K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤K*(D*((q:ℝ)+1))^(ε/2):=by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _:=by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(zap ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
        _ = _:=by dsimp [U]; ring
    have hlow:=hl.trans hupper
    have hQp:0<((q:ℝ)+1)^(ε/2):=Real.rpow_pos_of_pos hQ0 _
    have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _≤U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply zfq hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma zey {ι:Type*} (S:Finset ι) (f:ι → ℝ)
    (hf : ∀ i∈S,0< f i) : ∃ c:ℝ,0< c ∧ ∀ i∈S,c≤ f i:=by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma zdj (N:ℕ) :
    ∃ c:ℝ,0< c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      q≤ N → χ≠1 → c≤‖χ.LFunction 1‖:=by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩:=ih
    obtain ⟨d,hd,hdb⟩:=zey
      ((Finset.univ:Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
theorem zfr {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
    ∃ c:ℝ,0< c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
  obtain ⟨c,Q₀,hc,hcb⟩:=zfs hε hε1
  obtain ⟨d,hd,hdb⟩:=zdj ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq:Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn:q≤⌈Q₀⌉₊:=by
      have:=Nat.le_ceil Q₀
      have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
      exact_mod_cast this
    have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma zeY {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0< q) (hD:0≤ D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤ D) (N:ℕ) : ‖∑ n∈range N,f n‖≤ q*D:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN:N< q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖:=norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D:=sum_le_sum (fun n _ => hb n)
        _=N*D:=by simp
        _≤q*D:=mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he:q+(N-q)=N:=Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def zaC {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ:=
  (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma zbk {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) :
    ‖zaC χ‖≤1:=by
  rw [zaC,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)< q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:=norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ):=sum_le_sum (fun n _ => χ.norm_le_one _)
    _=q:=by simp
lemma zdN {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q} (hχ:χ≠1) :
    zaC χ=0:=by simp [zaC,zcb hχ]
lemma zcm {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {t:ℝ} (ht:1≤ t) :
    ‖zae (zar (fun n => χ (n:ZMod q))) (zaC χ) t‖≤2*q+3:=by
  let c:=zaC χ
  have hc : ‖c‖≤1:=zbk χ
  have hb (n:ℕ) : ‖χ (n:ZMod q)-c‖≤2:=(norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
  have hz : ∑ n∈range q,(χ (n:ZMod q)-c)=0:=by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,zaC]
    have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr:=zeY (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
    (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
      χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0:0≤ t:=by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have:=Nat.lt_floor_add_one t
    linarith
  have heq:zae (zar (fun n => χ (n:ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
    rw [he]
    simp only [zae,zbF,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _≤(q:ℝ)*2+2+1:=by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _:=by ring
lemma zdk {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1< s.re) :
    χ.LFunction s=zaq (zar (fun n => χ (n:ZMod q))) (zaC χ) s+
      zaC χ/(s-1):=by
  rw [zbu (zaU (fun n => χ.norm_le_one _))
    (by positivity:(0:ℝ)≤2*q+3) (fun t ht => zcm χ ht.le) hs,
    sub_add_cancel,zbi,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
    ∃ K:ℝ,0< K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 →
      ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=zfA hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he:zaq (zar (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0< s.re))] with z hz
    exact zaW hχ hz
  rw [←he.deriv_eq]
  have hb:=h _ 0 (q+1) (zbr _) (zaU (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => zaS hχ t) s hs
  convert! hb using 1
  congr 3
  ring
noncomputable def zaF {q:ℕ} (χ:DirichletCharacter ℂ q):ℂ → ℂ:=
  zaq (zar (fun n => χ (n:ZMod q))) (zaC χ)
lemma zcg {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
    ∃ K:ℝ,1≤ K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (t:ℝ),
      (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖zaF χ s‖≤ K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤ K*((q+2)*(|t|+2))^(2*ε)):=by
  obtain ⟨K₀,hK₀,h₀⟩:=zbv hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=LFunction_deriv_norm_small_power hε hε1
  let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀:0≤ K₀*8^(2*ε):=by positivity
  have hp₁:0≤ K₁*4^(2*ε):=by positivity
  have hK:1≤ K:=by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq:(0:ℝ)≤ q:=Nat.cast_nonneg q
  have ht:0≤|t|:=abs_nonneg t
  have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
  have he:0≤2*ε:=by positivity
  constructor
  · intro s hs hn
    have hb:=h₀ _ (zaC χ) (2*q+3) (zbr _)
      (zaU (fun n => χ.norm_le_one _)) (zbk χ)
      (by positivity) (fun t ht => zcm χ ht) s (by linarith)
    change ‖zaF χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _≤K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
      _≤K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _:=by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb:=h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
      nlinarith [mul_nonneg (show (0:ℝ)≤ q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _≤K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
      _≤K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _:=by gcongr; dsimp [K]; linarith
lemma zbq {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
    (hb : ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
    {z w:ℂ} (hz:1≤z.re) (hw:1≤w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤ D*‖z-w‖:=by
  let S:={s:ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS:Convex ℝ S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have:=hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
end
lemma zgG {a D E:ℝ} (ha:0≤ a) (hD:1≤ D) (hE:1≤ E)
    (h : ∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤ a:=by
  have hD0:0< D:=by linarith
  have hE0:0< E:=by linarith
  let δ:=1/(256*D^7*E)
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hδ1:δ≤1:=by
    have hp:(1:ℝ)≤ D^7:=one_le_pow₀ hD
    have hp' : (1:ℝ)≤ D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he:1/(256*D^6*E)=D*δ:=by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb:a+D*δ≤2*D*δ:=by linarith
  have hh:=h δ hδ hδ1
  have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
  have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma zaO {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
  have h:=Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]
lemma zbh {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1< s.re) :
    ‖χ.LFunction s‖≤‖zaF χ s‖+1/‖s-1‖:=by
  rw [zdk χ hs]
  apply (norm_add_le _ _).trans
  dsimp [zaF]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (zbk χ) (norm_nonneg _)
lemma zdY {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {s:ℂ} (hs:0< s.re):zaF χ s=χ.LFunction s:=by
  rw [zaF,zdN hχ,zaW hχ hs]
lemma zeT {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {t c K P:ℝ} (hc:0< c) (_hc1:c≤1) (hK:1≤ K) (hP:1≤ P)
    (hr : ∀ ψ:DirichletCharacter ℂ q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖zaF ψ s‖≤ K*P)
    (hd : ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
    (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
  have hK0:0< K:=by linarith
  have hP0:0< P:=by linarith
  have hhc:0< K+K/c:=by positivity
  have hKP:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
    simpa using zaO (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num; linarith [abs_nonneg t]
  by_cases hsmall:χ^2=1 ∧ |t|≤ c/(2*K*P^2)
  · have hdiff:=zbq (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t|:=by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤ c/(2*P):=by
      calc
        _≤K*P*|t|:=hdiff
        _≤K*P*(c/(2*K*P^2)):=mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _:=by field_simp
    have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
      have htri:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he:c/P=2*(c/(2*P)):=by ring
      have hsi':=hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8:P≤ P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _≤(c/2)/P^8:=div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _≤(c/2)/P:=div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _=c/(2*P):=by ring
      _ ≤ _:=hval
  · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:=by
      apply zgG (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ:((1:ℂ)+δ+I*t).re=1+δ:=by simp
      have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
      have hnδ:=zaO hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          zaO hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:=by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by
          simpa using zaO hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg:=hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp:=zbh (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ:=by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd:(K*P)*δ≤ K*P:=mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
        have hl:=zbq (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
        by_cases hχ2:χ^2=1
        · have ht:c/(2*K*P^2)< |t|:=lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0:0< |t|:=(by positivity:0< c/(2*K*P^2)).trans ht
          have hp:=zbh (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
            have h:=Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤ K*P^2/c:=by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity:0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
            have ht':=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2:P≤ P^2:=by nlinarith
          have h:=hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c≤K*P^2+K*P^2/c:=add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _:=by ring
        · have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [zdY hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2:P≤ P^2:=by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod:=χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _≤(1/(256*K^6*(K+K/c)))/P^8:=div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
      _ ≤ _:=hLo
lemma zeS {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
    ∃ c:ℝ,0< c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
  obtain ⟨K,hK,hgrowth⟩:=zcg (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩:=zfr (by linarith:0<ε/8) (by linarith:ε/8≤1)
  let c:=min c₀ 1
  have hc:0< c:=lt_min hc₀ zero_lt_one
  have hc1:c≤1:=min_le_right _ _
  let d:=min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0:0< K:=by linarith
  have hd:0< d:=by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X:ℝ:=((q:ℝ)+2)*(|t|+2)
  let P:ℝ:=X^(ε/8)
  have hX:1≤ X:=by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0:0< X:=by linarith
  have hP:1≤ P:=Real.one_le_rpow hX (by positivity)
  have he:2*(ε/16)=ε/8:=by ring
  have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:=by
    intro hχ2
    have hq:(q:ℝ)+1≤ X:=by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P=c*X^(-(ε/8)):=by rw [Real.rpow_neg hX0.le]; rfl
      _≤c₀*((q:ℝ)+1)^(-(ε/8)):=by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _:=hsiegel q χ hχp hχ hχ2
  have hh:=zeT hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8:P^8=X^ε:=by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma zec {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {t K P δ:ℝ} (hK:1≤ K) (hP:1≤ P) (hδ:0<δ) (hδ1:δ≤1)
    (hr : ∀ ψ:DirichletCharacter ℂ q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖zaF ψ s‖≤ K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
  have hKP:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hKP0:0< K*P:=by linarith
  have hb (ψ:DirichletCharacter ℂ q) (u:ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
    have hp:=zbh ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg:=hr ψ (1+δ+I*u) (by simp; linarith) (zaO hδ.le hδ1 hu)
    have hfrac:=div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd:=mul_le_of_le_one_right hKP0.le hδ1
    have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:=by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh:=χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
  have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert! hu using 1 <;> ring
  have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
  have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma zeU {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ≠1) {t c K P δ:ℝ} (hc:0< c) (hK:1≤ K) (hP:1≤ P)
    (hδ:0≤δ) (hδ1:δ≤1)
    (hr : ∀ ψ:DirichletCharacter ℂ q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖zaF ψ s‖≤ K*P)
    (hd : ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
    (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
  have hK0:0< K:=by linarith
  have hP0:0< P:=by linarith
  by_cases hnear:δ≤ c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
      simpa using zaO (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ:=zaO hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif:=zbq (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤ c/(2*P):=by
      apply hdif.trans
      calc
        K*P*δ≤K*P*(c/(2*K*P^2)):=mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _:=by field_simp
    have htri:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
      have he:c/P=2*(c/(2*P)):=by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2:1≤ K^2:=one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0:0<δ:=(by positivity:0< c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (zec χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
      _ ≤ δ/(2*K*P):=div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
    ∃ c:ℝ,0< c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
  obtain ⟨K,hK,hg⟩:=zcg (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
  obtain ⟨c,hc,hl⟩:=zeS (by linarith:0<ε/3) (by linarith:ε/3≤1)
  have hK0:0< K:=by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X:ℝ:=((q:ℝ)+2)*(|t|+2)
  let P:ℝ:=X^(ε/3)
  have hX:1≤ X:=by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0:0< X:=by linarith
  have hP:1≤ P:=Real.one_le_rpow hX (by positivity)
  have he:2*(ε/6)=ε/3:=by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖:=by
    have hh:=hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb:=zeU hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3:P^3=X^ε:=by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI

namespace OAI
namespace JointDickman
open Complex Set
private theorem zez {f:ℂ → ℂ} {a R D:ℝ}
    (hf:Differentiable ℂ f)
    (hb : ∀ s:ℂ,a ≤ s.re → ‖s‖ ≤ R → ‖deriv f s‖ ≤ D)
    {z w:ℂ} (hz:a≤z.re) (hw:a≤w.re)
    (hzn : ‖z‖ ≤ R) (hwn : ‖w‖ ≤ R) :
    ‖f z - f w‖ ≤ D * ‖z-w‖:=by
  let S:={s:ℂ | a ≤ s.re} ∩ Metric.closedBall 0 R
  have hS:Convex ℝ S:=(convex_halfSpace_re_ge a).inter (convex_closedBall 0 R)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
    ⟨hw,by simpa only [Metric.mem_closedBall,dist_zero_right] using hwn⟩
    ⟨hz,by simpa only [Metric.mem_closedBall,dist_zero_right] using hzn⟩
  intro s hs
  exact hb s hs.1 (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs.2)
theorem zfh {ε:ℝ} (hε:0 < ε) (hε1:ε≤1) :
    ∃ A:ℝ,0 < A ∧ A≤1/4 ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → ∀ σ t:ℝ,
          1 - A*(((q:ℝ)+2)*(|t|+2))^(-ε) ≤ σ → σ≤2 →
          A*(((q:ℝ)+2)*(|t|+2))^(-ε) ≤ ‖χ.LFunction (σ+I*t)‖:=by
  obtain ⟨c,hc,hl⟩:=LargePrimeGaps.nonprincipal_strip_lower
    (show 0 < ε/2 by positivity) (show ε/2≤1 by linarith)
  obtain ⟨K,hK,hd⟩:=LargePrimeGaps.LFunction_deriv_norm_small_power
    (show 0 < ε/4 by positivity) (show ε/4≤1/2 by linarith)
  let D:=K*(4:ℝ)^(ε/2)
  have hD:0 < D:=by dsimp [D]; positivity
  let A:=min (ε/8) (min (1/4) (min (c/2) (c/(2*D))))
  have hA:0 < A:=by dsimp [A]; positivity
  have hAe:A ≤ ε/8:=min_le_left _ _
  have hA4:A≤1/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hAc:A≤c/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAD:A≤c/(2*D):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨A,hA,hA4,?_⟩
  intro q _ χ hp hn σ t hσ hσ2
  let W:ℝ:=((q:ℝ)+2)*(|t|+2)
  have hW:1≤W:=by dsimp [W]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hW0:0 < W:=lt_of_lt_of_le zero_lt_one hW
  have hpw:0 < W^(-ε):=Real.rpow_pos_of_pos hW0 _
  have hpw1:W^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hW (by linarith)
  have hpw2:W^(-ε)≤W^(-(ε/2)):=
    Real.rpow_le_rpow_of_exponent_le hW (by linarith)
  have hsmall:A*W^(-ε) ≤ ε/8:=
    (mul_le_of_le_one_right hA.le hpw1).trans hAe
  have hσ0:0 ≤ σ:=by change 1-A*W^(-ε) ≤ σ at hσ; linarith
  have hwanted:A*W^(-ε)≤(c/2)*W^(-(ε/2)):=
    mul_le_mul hAc hpw2 hpw.le (by positivity)
  by_cases hσ1:1 ≤ σ
  · exact hwanted.trans ((mul_le_mul_of_nonneg_right (by linarith:c/2≤c)
      (Real.rpow_nonneg hW0.le _)).trans (hl q χ hp hn σ t hσ1 hσ2))
  have hσlt:σ < 1:=lt_of_not_ge hσ1
  let w:ℂ:=1+I*t
  let z:ℂ:=σ+I*t
  have hnorm (u:ℝ) (hu:0≤u) (hu1:u≤1) :
      ‖(u:ℂ)+I*t‖+2≤4*(|t|+2):=by
    have hh:=Complex.norm_le_abs_re_add_abs_im ((u:ℂ)+I*t)
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,
      Complex.add_im,Complex.mul_im,one_mul,zero_add] at hh
    rw [abs_of_nonneg hu] at hh
    linarith [abs_nonneg t]
  have hb (s:ℂ) (hs:1-ε/8 ≤ s.re) (hsn : ‖s‖ ≤ 4*(|t|+2)-2) :
      ‖deriv χ.LFunction s‖ ≤ D*W^(ε/2):=by
    have hbase:((q:ℝ)+2)*(‖s‖+2)≤4*W:=by
      dsimp [W]
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity)
        (show 0≤4*(|t|+2)-(‖s‖+2) by linarith)]
    have he:=hd q χ hn s (by linarith)
    rw [show 2*(ε/4) = ε/2 by ring] at he
    calc
      _≤K*(((q:ℝ)+2)*(‖s‖+2))^(ε/2):=he
      _≤K*(4*W)^(ε/2):=mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hK.le
      _=D*W^(ε/2):=by rw [Real.mul_rpow (by norm_num) hW0.le]; dsimp [D]; ring
  have hzre:1-ε/8≤z.re:=by
    have hh:1-ε/8 ≤ σ:=by
      change 1-A*W^(-ε) ≤ σ at hσ
      linarith
    simpa [z] using hh
  have hwre:1-ε/8≤w.re:=by
    simpa [w] using (show 1-ε/8≤(1:ℝ) by linarith)
  have hzN : ‖z‖ ≤ 4*(|t|+2)-2:=by dsimp [z]; linarith [hnorm σ hσ0 hσlt.le]
  have hwN : ‖w‖ ≤ 4*(|t|+2)-2:=by
    have hh:=hnorm 1 zero_le_one le_rfl
    norm_num only [ofReal_one] at hh
    dsimp [w]
    linarith
  have hdiff:=zez (DirichletCharacter.differentiable_LFunction hn)
    hb hzre hwre hzN hwN
  have hdist : ‖z-w‖ = 1-σ:=by
    have he:z-w=((σ-1:ℝ):ℂ):=by dsimp [z,w]; push_cast; ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    ring
  rw [hdist] at hdiff
  have hdiff' : ‖χ.LFunction z-χ.LFunction w‖ ≤ (c/2)*W^(-(ε/2)):=by
    calc
      _≤D*W^(ε/2)*(1-σ):=hdiff
      _≤D*W^(ε/2)*(A*W^(-ε)):=mul_le_mul_of_nonneg_left
        (by change 1-A*W^(-ε) ≤ σ at hσ; linarith) (by positivity)
      _=(D*A)*W^(-(ε/2)):=by
        rw [mul_mul_mul_comm,←Real.rpow_add hW0]
        congr 2
        ring
      _≤(c/2)*W^(-(ε/2)):=by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hW0.le _)
        have hh:=(le_div_iff₀ (by positivity:0 < 2*D)).mp hAD
        nlinarith
  have hline:c*W^(-(ε/2)) ≤ ‖χ.LFunction w‖:=by
    simpa only [w,ofReal_one] using hl q χ hp hn 1 t le_rfl (by norm_num)
  have htri : ‖χ.LFunction w‖ ≤ ‖χ.LFunction w-χ.LFunction z‖+‖χ.LFunction z‖:=by
    simpa only [sub_add_cancel] using norm_add_le
      (χ.LFunction w-χ.LFunction z) (χ.LFunction z)
  rw [norm_sub_rev] at hdiff'
  have hh:(c/2)*W^(-(ε/2)) ≤ ‖χ.LFunction z‖:=by linarith
  exact hwanted.trans hh
theorem zeR {ε:ℝ} (hε:0 < ε) (hε1:ε≤1) :
    ∃ A:ℝ,0 < A ∧ A≤1/4 ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 → ∀ σ t:ℝ,
        1 - A*(((q:ℝ)+2)*(|t|+2))^(-ε) ≤ σ → σ≤2 →
        χ.LFunction (σ+I*t) ≠ 0:=by
  obtain ⟨A,hA,hA4,h⟩:=zfh hε hε1
  refine ⟨A,hA,hA4,?_⟩
  intro q _ χ hn σ t hσ hσ2
  let ψ:=χ.primitiveCharacter
  let:NeZero χ.conductor:=⟨χ.conductor_ne_zero⟩
  have hψ:ψ ≠ 1:=by
    intro he
    apply hn
    rw [←χ.changeLevel_primitiveCharacter,show χ.primitiveCharacter=1 from he,
      DirichletCharacter.changeLevel_one]
  have hc:(χ.conductor:ℝ)≤q:=by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hpow:(((q:ℝ)+2)*(|t|+2))^(-ε) ≤
      (((χ.conductor:ℝ)+2)*(|t|+2))^(-ε):=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
  have hp:=h χ.conductor ψ χ.primitiveCharacter_isPrimitive hψ σ t
    (by nlinarith [mul_le_mul_of_nonneg_left hpow hA.le]) hσ2
  have hne:ψ.LFunction (σ+I*t) ≠ 0:=norm_pos_iff.mp
    (lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos (by positivity) _)) hp)
  have hbase:1≤((q:ℝ)+2)*(|t|+2):=by
    nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hpw:=Real.rpow_le_one_of_one_le_of_nonpos hbase (show -ε≤0 by linarith)
  have hσ0:0 < σ:=by
    have hh:=mul_le_of_le_one_right hA.le hpw
    linarith
  rw [←χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inl hψ)]
  apply mul_ne_zero hne
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime:=Nat.prime_of_mem_primeFactors hp
  have hpn : ‖(p:ℂ)^(-((σ:ℂ)+I*t))‖ < 1:=by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
    simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_self,add_zero]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (by linarith)
  have hb : ‖ψ (p:ZMod χ.conductor)*(p:ℂ)^(-((σ:ℂ)+I*t))‖ < 1:=by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans_lt hpn
  intro he
  have heq:ψ (p:ZMod χ.conductor)*(p:ℂ)^(-((σ:ℂ)+I*t))=1:=sub_eq_zero.mp he |>.symm
  rw [heq,norm_one] at hb
  exact lt_irrefl _ hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
noncomputable def zau (A ε:ℝ) (q:ℕ) (T:ℝ):ℝ:=
  A*(((q:ℝ)+2)*(T+2))^(-ε)
private theorem zew {U:Set ℂ}
    (hUc:IsSimplyConnected U) (hUo:IsOpen U) {x₀ v:ℂ} (hx₀:x₀ ∈ U)
    {g:ℂ → ℂ} (hg:AnalyticOnNhd ℂ g U) (hne : ∀ x ∈ U,g x ≠ 0)
    (hv:Complex.exp v=g x₀) :
    ∃ f:ℂ → ℂ,AnalyticOnNhd ℂ f U ∧ f x₀=v ∧
      ∀ x ∈ U,Complex.exp (f x)=g x:=by
  obtain ⟨f,hf,he⟩:=zev hUc hUo hg hne
  refine ⟨fun x => f x-f x₀+v,fun x hx => ((hf x hx).sub analyticAt_const).add
    analyticAt_const,by simp,?_⟩
  intro x hx
  rw [Complex.exp_add,Complex.exp_sub,he x hx,he x₀ hx₀,hv,
    div_mul_cancel₀ _ (hne x₀ hx₀)]
theorem zee {ε:ℝ} (hε:0 < ε) (hε1:ε≤1) :
    ∃ A:ℝ,0 < A ∧ A≤1/4 ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ T:ℝ,0 < T → ∀ v:ℂ,Complex.exp v = χ.LFunction (3/2) →
      ∃ f:ℂ → ℂ,
        AnalyticOnNhd ℂ f (zaj (zau A ε q T) T) ∧
        f (3/2)=v ∧ ∀ s ∈ zaj (zau A ε q T) T,
          Complex.exp (f s) = χ.LFunction s:=by
  obtain ⟨A,hA,hA4,hzero⟩:=zeR hε hε1
  refine ⟨A,hA,hA4,?_⟩
  intro q _ χ hn T hT v hv
  have hw:0 < zau A ε q T:=by
    dsimp [zau]
    exact mul_pos hA (Real.rpow_pos_of_pos (by positivity) _)
  have hx:(3/2:ℂ) ∈ zaj (zau A ε q T) T:=by
    constructor <;> constructor <;> norm_num <;> linarith
  let:ContractibleSpace (zaj (zau A ε q T) T):=
    (zdb _ _).contractibleSpace ⟨3/2,hx⟩
  have hsimp:IsSimplyConnected (zaj (zau A ε q T) T):=by
    change SimplyConnectedSpace _
    infer_instance
  apply zew hsimp (zdc _ _) hx
    (fun s _ => (DirichletCharacter.differentiable_LFunction hn).analyticAt s) ?_ hv
  intro s hs
  have habs : |s.im| ≤ T:=abs_le.mpr ⟨hs.2.1.le,hs.2.2.le⟩
  have hpow:(((q:ℝ)+2)*(T+2))^(-ε)≤(((q:ℝ)+2)*(|s.im|+2))^(-ε):=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
  have hlo:1-A*(((q:ℝ)+2)*(|s.im|+2))^(-ε) ≤ s.re:=by
    have hh:=mul_le_mul_of_nonneg_left hpow hA.le
    have hh':=hs.1.1
    change 1-A*(((q:ℝ)+2)*(T+2))^(-ε) < s.re at hh'
    linarith
  have hne:=hzero q χ hn s.re s.im hlo hs.1.2.le
  have he:(s.re:ℂ)+Complex.I*(s.im:ℂ) = s:=by
    simpa only [mul_comm Complex.I] using Complex.re_add_im s
  rwa [he] at hne
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
noncomputable def zao {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) (f:ℂ → ℂ) (s:ℂ):ℂ:=
  zaQ χ z s*Complex.exp ((z:ℂ)*f s)
theorem zef {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {δ T:ℝ} (hδ:0 < δ) (hT:0 < T) {f:ℂ → ℂ}
    (hf:AnalyticOnNhd ℂ f (zaj δ T))
    (hf0:f (3/2)=zaz χ (3/2))
    (he : ∀ s ∈ zaj δ T,Complex.exp (f s) = χ.LFunction s) :
    EqOn f (zaz χ) (zaj 0 T):=by
  have hsub:zaj 0 T ⊆ zaj δ T:=by
    intro s hs
    have hh:1 < s.re:=by simpa using hs.1.1
    exact ⟨⟨by linarith,hs.1.2⟩,hs.2⟩
  have hx:(3/2:ℂ) ∈ zaj 0 T:=by
    constructor <;> constructor <;> norm_num <;> linarith
  apply zdx (zdc 0 T)
    (zdb 0 T).isPreconnected (hf.mono hsub)
    (fun s hs => zfd χ s (by simpa using hs.1.1))
    (fun s hs => (he s (hsub hs)).trans (zbs χ
      (by simpa using hs.1.1)).symm) hx hf0
theorem zdH {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {z δ T:ℝ} (hz:0≤z) (hz1:z≤1) (hδ:0 < δ) (hT:0 < T)
    {f:ℂ → ℂ} (hf:AnalyticOnNhd ℂ f (zaj δ T))
    (hf0:f (3/2)=zaz χ (3/2))
    (he : ∀ s ∈ zaj δ T,Complex.exp (f s) = χ.LFunction s)
    {s:ℂ} (hs:s ∈ zaj 0 T) :
    zao χ z f s =
      LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s:=by
  rw [zao,zef χ hδ hT hf hf0 he hs]
  exact (zcP χ hz hz1 (by simpa using hs.1.1)).symm
theorem zdF {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z δ T:ℝ} (hz:0≤z) (hz1:z≤1) (hδ:δ≤1/4)
    {f:ℂ → ℂ} (hf:AnalyticOnNhd ℂ f (zaj δ T)) :
    AnalyticOnNhd ℂ (zao χ z f) (zaj δ T):=by
  intro s hs
  have hre:1/2 < s.re:=by have hh:1-δ < s.re:=hs.1.1; linarith
  exact (zfY χ hz hz1 s hre).mul
    ((analyticAt_const.mul (hf s hs)).cexp)
theorem zdI {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {z σ C:ℝ} {f:ℂ → ℂ}
    (hG : ∀ s:ℂ,σ ≤ s.re → ‖zaQ χ z s‖ ≤ C)
    {s:ℂ} (hs:σ ≤ s.re) (he:Complex.exp (f s) = χ.LFunction s) :
    ‖zao χ z f s‖ ≤ C * ‖χ.LFunction s‖^z:=by
  rw [zao,norm_mul,zeV z he]
  exact mul_le_mul_of_nonneg_right (hG s hs) (Real.rpow_nonneg (norm_nonneg _) _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
theorem zcc {z η:ℝ}
    (hz:0≤z) (hz1:z≤1) (hη:0 < η) (hη1:η≤1/4) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ (f:ℂ → ℂ) (s:ℂ),1-η/2 ≤ s.re →
      Complex.exp (f s) = χ.LFunction s →
      ‖zao χ z f s‖ ≤ C*(((q:ℝ)+2)*(‖s‖+2))^η:=by
  obtain ⟨G,hG,hGb⟩:=zfZ hz hz1
    (by norm_num:(1/2:ℝ) < 3/4)
  obtain ⟨K,hK,hKb⟩:=LargePrimeGaps.LFunction_norm_small_power
    (show 0 < η/2 by positivity) (show η/2≤1/2 by linarith)
  let B:=max 1 K
  have hB:1≤B:=le_max_left _ _
  refine ⟨G*B,mul_pos hG (lt_of_lt_of_le zero_lt_one hB),?_⟩
  intro q _ χ hn f s hs he
  let W:ℝ:=((q:ℝ)+2)*(‖s‖+2)
  have hW:1≤W:=by dsimp [W]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,norm_nonneg s]
  have hWp:1≤W^η:=Real.one_le_rpow hW hη.le
  have hBW:1≤B*W^η:=one_le_mul_of_one_le_of_one_le hB hWp
  have hL : ‖χ.LFunction s‖ ≤ B*W^η:=by
    have hb:=hKb q χ hn s hs
    rw [show 2*(η/2) = η by ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.rpow_nonneg (by linarith) _))
  calc
    _≤G*‖χ.LFunction s‖^z:=zdI χ
      (fun t ht => hGb χ t ht) (by linarith) he
    _≤G*(B*W^η)^z:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hL hz) hG.le
    _≤G*(B*W^η):=mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hBW hz1) hG.le
    _=(G*B)*W^η:=by ring
theorem zdJ {z η:ℝ}
    (hz:0≤z) (hz1:z≤1) (hη:0 < η) (hη1:η≤1/4) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ (f:ℂ → ℂ) (T:ℝ),0≤T → ∀ s:ℂ,
      1-η/2 ≤ s.re → s.re≤2 → |s.im| ≤ T →
      Complex.exp (f s) = χ.LFunction s →
      ‖zao χ z f s‖ ≤ C*(((q:ℝ)+2)*(T+2))^η:=by
  obtain ⟨C,hC,hb⟩:=zcc hz hz1 hη hη1
  refine ⟨C*2^η,by positivity,?_⟩
  intro q _ χ hn f T hT s hs hs2 hi he
  have hs0:0 ≤ s.re:=by linarith
  have hnS : ‖s‖+2≤2*(T+2):=by
    have hh:=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hs0] at hh
    linarith
  have hbase:((q:ℝ)+2)*(‖s‖+2)≤2*(((q:ℝ)+2)*(T+2)):=by
    nlinarith [mul_le_mul_of_nonneg_left hnS (show (0:ℝ)≤q+2 by positivity)]
  calc
    _≤C*(((q:ℝ)+2)*(‖s‖+2))^η:=hb q χ hn f s hs he
    _≤C*(2*(((q:ℝ)+2)*(T+2)))^η:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hbase hη.le) hC.le
    _=(C*2^η)*(((q:ℝ)+2)*(T+2))^η:=by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set MeasureTheory
noncomputable def zal {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z L:ℝ) (w:ℂ):ℂ:=
  LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) (1+w) *
    exp ((L:ℂ)*w)/((1+w)*(2+w))
noncomputable def zan {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z L:ℝ) (f:ℂ → ℂ) (w:ℂ):ℂ:=
  zao χ z f (1+w)*exp ((L:ℂ)*w)/((1+w)*(2+w))
theorem zeb {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z L:ℝ) (f:ℂ → ℂ) (w:ℂ) :
    ‖zan χ z L f w‖ =
      ‖zao χ z f (1+w)‖ * Real.exp (L*w.re)/(‖1+w‖*‖2+w‖):=by
  simp only [zan,norm_div,norm_mul,Complex.norm_exp,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
theorem zdO {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z L:ℝ) (w:ℂ) :
    (Real.exp L:ℂ)*zal χ z L w =
      LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) (1+w) *
        Perron.f (Real.exp L) (1+w):=by
  have he:((Real.exp L:ℝ):ℂ)^(1+w)=(Real.exp L:ℂ)*exp ((L:ℂ)*w):=by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'),
      ←Complex.ofReal_log (Real.exp_pos L).le,Real.log_exp,mul_add,mul_one,
      Complex.exp_add,←Complex.ofReal_exp]
  rw [zal,Perron.f,he]
  rw [show (1:ℂ)+w+1=2+w by ring]
  ring
theorem zdS {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z L c:ℝ} (hz:0≤z) (hz1:z≤1) (hc:0 < c) :
    (Real.exp L:ℂ)*zac (zal χ z L) c =
      zaY χ z (Real.exp L):=by
  have hp:=zgq χ hz hz1 (Real.exp_pos L)
    (show 1 < 1+c by linarith)
  rw [←hp]
  simp only [zac,zai,smul_eq_mul]
  have heq:(fun t:ℝ => (Real.exp L:ℂ)*
      zal χ z L ((c:ℂ)+(t:ℂ)*I)) =
    (fun t:ℝ => LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
      (((1+c:ℝ):ℂ)+(t:ℂ)*I)*Perron.f (Real.exp L) (((1+c:ℝ):ℂ)+(t:ℂ)*I)):=by
    funext t
    rw [zdO]
    congr 2 <;> push_cast <;> ring
  rw [←heq,integral_const_mul]
  ring
theorem zcf {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z L B:ℝ} {f:ℂ → ℂ} {w:ℂ}
    (hB:0≤B) (hs:1/2≤(1+w).re)
    (hb : ‖zao χ z f (1+w)‖ ≤ B) :
    ‖zan χ z L f w‖ ≤ 5*B*Real.exp (L*w.re)/(1+w.im^2):=by
  have hd:1/(‖1+w‖*‖2+w‖)≤5/(1+w.im^2):=by
    simpa only [add_im,one_im,zero_add,show (1:ℂ)+w+1=2+w by ring] using
      zbw hs
  rw [zeb]
  calc
    _=(‖zao χ z f (1+w)‖*Real.exp (L*w.re)) *
        (1/(‖1+w‖*‖2+w‖)):=by ring
    _≤(B*Real.exp (L*w.re))*(5/(1+w.im^2)):=
      mul_le_mul (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) hd
        (by positivity) (by positivity)
    _ = _:=by ring
theorem zea {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z L δ T B:ℝ} {f:ℂ → ℂ}
    (hδ:δ≤1/2) (hT:0≤T) (hB:0≤B)
    (hb : ∀ t ∈ Icc (-T) T,
      ‖zao χ z f (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I))‖ ≤ B) :
    ‖VIntegral (zan χ z L f) (-δ) (-T) T‖ ≤
      (5*B*Real.exp (-(L*δ)))*Real.pi:=by
  apply zgK hT (by positivity)
  intro t ht
  have hs:1/2≤(1+(((-δ:ℝ):ℂ)+(t:ℂ)*I)).re:=by simp; linarith
  have he:=zcf χ (L:=L) hB hs (hb t ⟨ht.1.le,ht.2⟩)
  simpa only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
    zero_mul,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,mul_neg] using he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
theorem zdK {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ s:ℂ,1 < s.re → s.re≤2 → 3 < |s.im| →
      ‖LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) s‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*|s.im|^(1/2:ℝ):=by
  obtain ⟨C,hC,hb⟩:=zcc hz hz1
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤1/4)
  refine ⟨C*3^(1/4:ℝ),by positivity,?_⟩
  intro q _ χ hn s hs hs2 ht
  have ht0:0 < |s.im|:=by linarith
  have hnS : ‖s‖+2≤3*|s.im|:=by
    have hh:=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith:0 ≤ s.re)] at hh
    linarith
  have hbase:((q:ℝ)+2)*(‖s‖+2)≤3*(((q:ℝ)+2)*|s.im|):=by
    nlinarith [mul_le_mul_of_nonneg_left hnS (show (0:ℝ)≤q+2 by positivity)]
  have hp : |s.im|^(1/4:ℝ) ≤ |s.im|^(1/2:ℝ):=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h:=hb q χ hn (zaz χ) s (by linarith) (zbs χ hs)
  rw [zao,←zcP χ hz hz1 hs] at h
  calc
    _≤C*(((q:ℝ)+2)*(‖s‖+2))^(1/4:ℝ):=h
    _≤C*(3*(((q:ℝ)+2)*|s.im|))^(1/4:ℝ):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hbase (by norm_num)) hC.le
    _=C*3^(1/4:ℝ)*((q:ℝ)+2)^(1/4:ℝ)*|s.im|^(1/4:ℝ):=by
      rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by positivity) ht0.le]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hp (by positivity)
theorem zcd {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z L:ℝ) (w:ℂ) :
    ‖zal χ z L w‖ =
      ‖LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) (1+w)‖ *
        Real.exp (L*w.re)/(‖1+w‖*‖2+w‖):=by
  simp only [zal,norm_div,norm_mul,Complex.norm_exp,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
theorem zdQ {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ (L:ℝ) (w:ℂ),0 < w.re → w.re≤1 → 3 < |w.im| →
      ‖zal χ z L w‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*w.re)*|w.im|^(-3/2:ℝ):=by
  obtain ⟨C,hC,hb⟩:=zdK hz hz1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn L w hw hw1 ht
  have ht0:0 < |w.im|:=by linarith
  have hs:=hb q χ hn (1+w) (by simpa using hw)
    (by simp only [add_re,one_re]; linarith) (by simpa using ht)
  simp only [add_im,one_im,zero_add] at hs
  have hd : |w.im|^2 ≤ ‖1+w‖*‖2+w‖:=by
    simpa only [add_im,one_im,zero_add,sq_abs,
      show (1:ℂ)+w+1=2+w by ring] using zcN (1+w)
  have hp : |w.im|^(1/2:ℝ)/|w.im|^2 = |w.im|^(-3/2:ℝ):=by
    rw [←Real.rpow_ofNat,←Real.rpow_sub ht0]
    norm_num
  rw [zcd]
  calc
    _≤(C*((q:ℝ)+2)^(1/4:ℝ)*|w.im|^(1/2:ℝ)*Real.exp (L*w.re))/|w.im|^2:=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
        (pow_pos ht0 2) hd
    _=C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*w.re)*
        (|w.im|^(1/2:ℝ)/|w.im|^2):=by ring
    _ = _:=by rw [hp]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory
theorem zbA {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) (n:ℕ) :
    ‖(zaa z n:ℂ)*χ (n:ZMod q)‖ ≤ 1:=by
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
  simpa only [Complex.norm_real,Real.norm_eq_abs] using zbD hz hz1 n
theorem zdL {q:ℕ} (χ:DirichletCharacter ℂ q) (z:ℝ) :
    Measurable (LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q))):=by
  apply Measurable.tsum
  intro n
  apply Continuous.measurable
  exact continuous_iff_continuousAt.mpr (fun s => (LSeries.hasDerivAt_term _ n s).continuousAt)
theorem zdM {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z σ:ℝ} (hz:0≤z) (hz1:z≤1) (hσ:1 < σ) :
    ∃ M:ℝ,0≤M ∧ ∀ t:ℝ,
      ‖LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) ((σ:ℂ)+(t:ℂ)*I)‖ ≤ M:=by
  have hs (t:ℝ):LSeriesSummable
      (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) ((σ:ℂ)+(t:ℂ)*I):=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => zbA χ hz hz1 n) (by simpa using hσ)
  let M:=∑' n,‖LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
    ((σ:ℂ)+(0:ℂ)*I) n‖
  refine ⟨M,tsum_nonneg (fun _ => norm_nonneg _),fun t => ?_⟩
  calc
    _ ≤ ∑' n,‖LSeries.term (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
        ((σ:ℂ)+(t:ℂ)*I) n‖:=norm_tsum_le_tsum_norm (hs t).norm
    _=M:=by
      apply tsum_congr
      intro n
      simp only [LSeries.norm_term_eq,add_re,ofReal_re,mul_re,ofReal_im,
        I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
theorem zdR {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z L c:ℝ} (hz:0≤z) (hz1:z≤1) (hc:0 < c) :
    Integrable (fun t:ℝ => zal χ z L ((c:ℂ)+(t:ℂ)*I)):=by
  obtain ⟨M,hM,hMb⟩:=zdM χ hz hz1 (show 1 < 1+c by linarith)
  have hm:Measurable (fun t:ℝ => zal χ z L ((c:ℂ)+(t:ℂ)*I)):=by
    unfold zal
    exact ((zdL χ z).comp (by fun_prop)).mul (by fun_prop) |>.div (by fun_prop)
  have hi:Integrable (fun t:ℝ => (5*M*Real.exp (L*c))/(1+t^2)):=by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (5*M*Real.exp (L*c))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with t
  rw [zcd]
  have hseries : ‖LSeries (fun n => (zaa z n:ℂ)*χ (n:ZMod q))
      (1+((c:ℂ)+(t:ℂ)*I))‖ ≤ M:=by
    convert! hMb t using 1
    congr 2
    push_cast
    ring
  have hden:=zbw (s:=1+((c:ℂ)+(t:ℂ)*I)) (by simp; linarith)
  have hden' : 1/(‖1+((c:ℂ)+(t:ℂ)*I)‖*‖2+((c:ℂ)+(t:ℂ)*I)‖)≤5/(1+t^2):=by
    simpa only [show (1:ℂ)+((c:ℂ)+(t:ℂ)*I)+1=2+((c:ℂ)+(t:ℂ)*I) by ring,
      add_im,one_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
      zero_add,add_zero] using hden
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
  calc
    _≤(M*Real.exp (L*c))*(5/(1+t^2)):=by
      rw [div_eq_mul_inv]
      apply mul_le_mul (mul_le_mul_of_nonneg_right hseries (Real.exp_pos _).le)
        _ (by positivity) (by positivity)
      simpa only [one_div] using hden'
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset
noncomputable def zaA {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z x:ℝ):ℂ:=(x:ℂ)*zaY χ z x
theorem zgh {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) {x:ℝ} (hx:0 < x) :
    zaA χ z x =
      ∑ n ∈ range (⌊x⌋₊+1),(zaa z n:ℂ)*χ (n:ZMod q)*(max (x-(n:ℝ)) 0:ℝ):=by
  rw [zaA,zaY,mul_sum]
  apply sum_congr rfl
  intro n hn
  have hnle:(n:ℝ)≤x:=(Nat.le_floor_iff hx.le).mp (by
    simpa only [mem_range,Nat.lt_succ_iff] using hn)
  rw [max_eq_left (sub_nonneg.mpr hnle)]
  push_cast
  field_simp [show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne']
theorem zcS {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) {x:ℝ} {N:ℕ} (hx:0 < x) (hN : ⌊x⌋₊+1≤N) :
    zaA χ z x =
      ∑ n ∈ range N,(zaa z n:ℂ)*χ (n:ZMod q)*(max (x-(n:ℝ)) 0:ℝ):=by
  rw [zgh χ z hx]
  apply sum_subset (range_mono hN)
  intro n _ hn
  have hnot : ¬(n:ℝ)≤x:=by
    intro h
    apply hn
    simpa only [mem_range,Nat.lt_succ_iff] using (Nat.le_floor_iff hx.le).mpr h
  rw [max_eq_right (by linarith:x-(n:ℝ)≤0)]
  simp
theorem zgl {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z x:ℝ) :
    zaD χ z x = ∑ n ∈ range (⌊x⌋₊+1),
      (zaa z n:ℂ)*χ (n:ZMod q):=by
  rw [Nat.range_succ_eq_Icc_zero,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊x⌋₊)]
  simp [zaD]
theorem zgm {q:ℕ} (χ:DirichletCharacter ℂ q)
    (z:ℝ) {x:ℝ} {N:ℕ} (hx:0≤x) (hN : ⌊x⌋₊+1≤N) :
    zaD χ z x =
      ∑ n ∈ range N,if (n:ℝ)≤x then (zaa z n:ℂ)*χ (n:ZMod q) else 0:=by
  rw [zgl]
  calc
    _ = ∑ n ∈ range (⌊x⌋₊+1),if (n:ℝ)≤x then
        (zaa z n:ℂ)*χ (n:ZMod q) else 0:=by
      apply sum_congr rfl
      intro n hn
      exact (if_pos ((Nat.le_floor_iff hx).mp (by
        simpa only [mem_range,Nat.lt_succ_iff] using hn))).symm
    _ = _:=by
      apply sum_subset (range_mono hN)
      intro n _ hn
      apply if_neg
      intro h
      apply hn
      simpa only [mem_range,Nat.lt_succ_iff] using (Nat.le_floor_iff hx).mpr h
theorem zgg {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z x y:ℝ} (hz:0≤z) (hz1:z≤1) (hx:0 < x) (hxy:x≤y) :
    ‖zaA χ z y-zaA χ z x-
      ((y-x):ℂ)*zaD χ z x‖ ≤ (y-x)*(y-x+1):=by
  have hy:0 < y:=hx.trans_le hxy
  have hN : ⌊x⌋₊+1 ≤ ⌊y⌋₊+1:=Nat.add_le_add_right (Nat.floor_mono hxy) _
  rw [zcS χ z hy le_rfl,
    zcS χ z hx hN,
    zgm χ z hx.le hN]
  have hb:=zex (range (⌊y⌋₊+1))
    (fun n => (zaa z n:ℂ)*χ (n:ZMod q)) (fun n => (n:ℝ))
    (fun n _ => zbA χ hz hz1 n) hxy
  have he:(range (⌊y⌋₊+1)).filter (fun n:ℕ => x < (n:ℝ) ∧ (n:ℝ)≤y)=Ioc ⌊x⌋₊ ⌊y⌋₊:=by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_Ioc,
      Nat.le_floor_iff hy.le,Nat.floor_lt hx.le]
    tauto
  rw [he,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hxy)] at hb
  have hcount:(⌊y⌋₊:ℝ)-(⌊x⌋₊:ℝ)≤y-x+1:=by
    have hl:=Nat.floor_le hy.le
    have hu:=Nat.lt_floor_add_one x
    linarith
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_right hcount (sub_nonneg.mpr hxy)])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set MeasureTheory
theorem zdZ {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z L δ c T:ℝ} (hz:0≤z) (hz1:z≤1)
    (hδ:0 < δ) (hδ4:δ≤1/4) (hc:0 < c) (hc1:c≤1/2) (hT:0 < T)
    {f:ℂ → ℂ} (hf:AnalyticOnNhd ℂ f (zaj δ (2*T))) :
    VIntegral (zan χ z L f) c (-T) T =
      VIntegral (zan χ z L f) (-δ/2) (-T) T +
      HIntegral (zan χ z L f) (-δ/2) c T -
      HIntegral (zan χ z L f) (-δ/2) c (-T):=by
  have has:=zdF χ hz hz1 hδ4 hf
  have hhol:DifferentiableOn ℂ (zan χ z L f)
      (Rectangle (-((δ/2:ℝ):ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)):=by
    intro w hw
    have hrect:=(mem_Rect (by simpa using (show -(δ/2)≤c by linarith))
      (by simpa using (show -T≤T by linarith)) w).mp hw
    have hre : -(δ/2)≤w.re ∧ w.re≤c:=by simpa using And.intro hrect.1 hrect.2.1
    have him : -T≤w.im ∧ w.im≤T:=by simpa using hrect.2.2
    have hmem:1+w ∈ zaj δ (2*T):=by
      change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧
        (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
      simp only [add_re,one_re,add_im,one_im,zero_add]
      constructor <;> constructor <;> linarith [hre.1,hre.2,him.1,him.2]
    have hne1:(1:ℂ)+w ≠ 0:=by
      intro he
      have hh:=congrArg Complex.re he
      simp only [add_re,one_re,zero_re] at hh
      linarith [hre.1]
    have hne2:(2:ℂ)+w ≠ 0:=by
      intro he
      have hh:=congrArg Complex.re he
      norm_num at hh
      linarith [hre.1]
    have ha:AnalyticAt ℂ (fun v => zao χ z f (1+v)) w:=
      (has (1+w) hmem).comp (analyticAt_const.add analyticAt_id)
    exact ((ha.mul ((analyticAt_const.mul analyticAt_id).cexp)).div
      ((analyticAt_const.add analyticAt_id).mul (analyticAt_const.add analyticAt_id))
      (mul_ne_zero hne1 hne2)).differentiableAt.differentiableWithinAt
  have he:=zaf.vanishesOnRectangle (U:=Rectangle _ _) hhol subset_rfl
  simp only [zab,add_re,sub_re,neg_re,ofReal_re,ofReal_im,
    I_re,I_im,mul_re,mul_im,neg_zero,mul_zero,mul_one,zero_add,
    add_zero,sub_zero,zero_sub,add_im,sub_im,neg_im] at he
  simp only [neg_div] at he ⊢
  linear_combination he
theorem zdP {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {z L δ c T:ℝ} (hz:0≤z) (hz1:z≤1)
    (hδ:0 < δ) (hδ4:δ≤1/4) (hc:0 < c) (hc1:c≤1/2) (hT:0 < T)
    {f:ℂ → ℂ} (hf:AnalyticOnNhd ℂ f (zaj δ (2*T)))
    (hf0:f (3/2)=zaz χ (3/2))
    (he : ∀ s ∈ zaj δ (2*T),exp (f s) = χ.LFunction s) :
    VIntegral (zal χ z L) c (-T) T =
      VIntegral (zan χ z L f) (-δ/2) (-T) T +
      HIntegral (zan χ z L f) (-δ/2) c T -
      HIntegral (zan χ z L f) (-δ/2) c (-T):=by
  rw [←zdZ χ hz hz1 hδ hδ4 hc hc1 hT hf]
  unfold VIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have htt : -T≤t ∧ t≤T:=by
    simpa only [uIcc_of_le (by linarith : -T≤T),mem_Icc] using ht
  have hmem:1+((c:ℂ)+(t:ℂ)*I) ∈ zaj 0 (2*T):=by
    change (1-0 < (1+((c:ℂ)+(t:ℂ)*I)).re ∧ (1+((c:ℂ)+(t:ℂ)*I)).re < 2) ∧
      (-(2*T) < (1+((c:ℂ)+(t:ℂ)*I)).im ∧ (1+((c:ℂ)+(t:ℂ)*I)).im < 2*T)
    simp only [sub_zero,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im,
      mul_re,mul_im,I_re,I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
    constructor <;> constructor <;> linarith [htt.1,htt.2]
  unfold zal zan
  dsimp only
  rw [zdH χ hz hz1 hδ (by linarith) hf hf0 he hmem]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set
theorem zce {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z L δ c T B ε:ℝ} {f:ℂ → ℂ}
    (hδ:0 ≤ δ) (hδ2:δ≤1/2) (hc:0≤c) (hL:0≤L)
    (hB:0≤B) (hε : |ε| = 1)
    (hb : ∀ u ∈ Icc (-δ) c,
      ‖zao χ z f (1+((u:ℂ)+((ε*T:ℝ):ℂ)*I))‖ ≤ B) :
    ‖HIntegral (zan χ z L f) (-δ) c (ε*T)‖ ≤
      (5*B*Real.exp (L*c)/(1+T^2))*(δ+c):=by
  have hac : -δ≤c:=by linarith
  unfold HIntegral
  have hbound : ‖∫ u in -δ..c,
      zan χ z L f ((u:ℂ)+((ε*T:ℝ):ℂ)*I)‖ ≤
      (5*B*Real.exp (L*c)/(1+T^2))*|c-(-δ)|:=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hu' : -δ≤u ∧ u≤c:=by
      have hh:u ∈ Ioc (-δ) c:=by simpa only [uIoc_of_le hac] using hu
      exact ⟨hh.1.le,hh.2⟩
    have hre:(((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re=u:=by simp
    have him:(((u:ℂ)+((ε*T:ℝ):ℂ)*I)).im^2=T^2:=by
      simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,
        mul_zero,zero_add,add_zero]
      have heps:ε^2=1:=by nlinarith [sq_abs ε]
      rw [mul_pow,heps,one_mul]
    have hs:1/2≤(1+((u:ℂ)+((ε*T:ℝ):ℂ)*I)).re:=by
      simp only [add_re,one_re,hre]
      linarith [hu'.1]
    have hp:=zcf χ (L:=L) hB hs (hb u hu')
    rw [hre,him] at hp
    apply hp.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 hL)) (by positivity)
  rw [abs_of_nonneg (by linarith:0≤c-(-δ))] at hbound
  simpa only [sub_neg_eq_add,add_comm c δ] using hbound
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem zdT {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ L c T ε:ℝ,0 < c → c≤1 → 3 < T → |ε| = 1 →
      ‖∫ t:ℝ in Ioi T,zal χ z L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)‖ ≤
        2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ):=by
  obtain ⟨C,hC,hb⟩:=zdQ hz hz1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn L c T ε hc hc1 hT hε
  have hT0:0 < T:=by linarith
  have hi:IntegrableOn (fun t:ℝ =>
      C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*t^(-3/2:ℝ)) (Ioi T):=
    (integrableOn_Ioi_rpow_of_lt (by norm_num:(-3/2:ℝ) < -1) hT0).const_mul _
  calc
    _ ≤ ∫ t:ℝ in Ioi T,C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*t^(-3/2:ℝ):=by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0:0 < t:=hT0.trans ht
      have hp:=hb q χ hn L ((c:ℂ)+((ε*t:ℝ):ℂ)*I)
        (by simpa using hc) (by simpa using hc1)
        (by simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,
          mul_zero,zero_add,add_zero,abs_mul,hε,one_mul,abs_of_pos ht0] using hT.trans ht)
      simpa only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
        zero_mul,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,
        abs_mul,hε,one_mul,abs_of_pos ht0] using hp
    _ = _:=by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num:(-3/2:ℝ) < -1) hT0]
      norm_num
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex MeasureTheory Set
theorem zdU {z:ℝ}
    (hz:0≤z) (hz1:z≤1) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ L c T:ℝ,0 < c → c≤1 → 3 < T →
      ‖zac (zal χ z L) c -
        (1/(2*(Real.pi:ℂ)*I))*VIntegral (zal χ z L) c (-T) T‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ):=by
  obtain ⟨C,hC,hb⟩:=zdT hz hz1
  refine ⟨4*C/(2*Real.pi),by positivity,?_⟩
  intro q _ χ hn L c T hc hc1 hT
  let P:=zal χ z L
  have hlo : ‖∫ t:ℝ in Iic (-T),P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ):=by
    rw [←integral_comp_neg_Ioi T (fun t:ℝ => P ((c:ℂ)+(t:ℂ)*I))]
    simpa only [neg_one_mul] using hb q χ hn L c T (-1) hc hc1 hT (by norm_num)
  have hhi : ‖∫ t:ℝ in Ici T,P ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ):=by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [one_mul] using hb q χ hn L c T 1 hc hc1 hT (by norm_num)
  have heq:zac P c -
      (1/(2*(Real.pi:ℂ)*I))*VIntegral P c (-T) T =
      (1/(2*(Real.pi:ℂ)*I))*I*
        ((∫ t:ℝ in Iic (-T),P ((c:ℂ)+(t:ℂ)*I)) +
         (∫ t:ℝ in Ici T,P ((c:ℂ)+(t:ℂ)*I))):=by
    rw [zac,zbI (-T) T
      (zdR χ hz hz1 hc)]
    simp only [smul_eq_mul]
    ring
  rw [heq,norm_mul,norm_mul,zcD,norm_I,mul_one]
  calc
    _≤(1/(2*Real.pi))*(
      ‖∫ t:ℝ in Iic (-T),P ((c:ℂ)+(t:ℂ)*I)‖ +
      ‖∫ t:ℝ in Ici T,P ((c:ℂ)+(t:ℂ)*I)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _≤(1/(2*Real.pi))*(2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) +
        2*C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ)):=
      mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set
theorem zdV {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ L δ c T B:ℝ,0≤L → 0 < δ → δ≤1/4 → 0 < c → c≤1/2 → 3 < T → 0≤B →
      ∀ f:ℂ → ℂ,AnalyticOnNhd ℂ f (zaj δ (2*T)) →
      f (3/2)=zaz χ (3/2) →
      (∀ s ∈ zaj δ (2*T),exp (f s) = χ.LFunction s) →
      (∀ t ∈ Icc (-T) T,
        ‖zao χ z f (1+(((-δ/2:ℝ):ℂ)+(t:ℂ)*I))‖ ≤ B) →
      (∀ u ∈ Icc (-δ/2) c,
        ‖zao χ z f (1+((u:ℂ)+(T:ℂ)*I))‖ ≤ B) →
      (∀ u ∈ Icc (-δ/2) c,
        ‖zao χ z f (1+((u:ℂ)-(T:ℂ)*I))‖ ≤ B) →
      ‖zac (zal χ z L) c‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) +
        (1/(2*Real.pi))*((5*B*Real.exp (-(L*(δ/2))))*Real.pi +
          2*((5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c))):=by
  obtain ⟨C,hC,htr⟩:=zdU hz hz1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn L δ c T B hL hδ hδ4 hc hc1 hT hB f hf hf0 he hl hu hd
  have hleft:=zea χ (z:=z) (f:=f) (L:=L) (δ:=δ/2) (T:=T) (B:=B)
    (by linarith) (by linarith) hB (by simpa only [neg_div] using hl)
  have hup:=zce χ (z:=z) (f:=f) (L:=L) (δ:=δ/2) (T:=T) (B:=B)
    (ε:=1) (by linarith) (by linarith) hc.le hL hB (by norm_num)
    (by simpa only [one_mul,neg_div] using hu)
  have hdown:=zce χ (z:=z) (f:=f) (L:=L) (δ:=δ/2) (T:=T) (B:=B)
    (ε:=-1) (by linarith) (by linarith) hc.le hL hB (by norm_num)
    (by simpa only [neg_one_mul,one_mul,ofReal_neg,neg_mul,←sub_eq_add_neg,neg_div] using hd)
  have hs:=zdP χ (L:=L) hz hz1 hδ hδ4 hc hc1 (by linarith) hf hf0 he
  have hnorm : ‖(1/(2*(Real.pi:ℂ)*I))*VIntegral (zal χ z L) c (-T) T‖ ≤
      (1/(2*Real.pi))*((5*B*Real.exp (-(L*(δ/2))))*Real.pi +
        2*((5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c))):=by
    rw [hs,norm_mul,zcD]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh:=(norm_sub_le
      (VIntegral (zan χ z L f) (-δ/2) (-T) T +
        HIntegral (zan χ z L f) (-δ/2) c T)
      (HIntegral (zan χ z L f) (-δ/2) c (-T))).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    have hp : ‖HIntegral (zan χ z L f) (-δ/2) c T‖ ≤
        (5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c):=by simpa only [one_mul,neg_div] using hup
    have hm : ‖HIntegral (zan χ z L f) (-δ/2) c (-T)‖ ≤
        (5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c):=by simpa only [neg_one_mul,neg_div] using hdown
    have hj : ‖VIntegral (zan χ z L f) (-δ/2) (-T) T‖ ≤
        (5*B*Real.exp (-(L*(δ/2))))*Real.pi:=by simpa only [neg_div] using hleft
    linarith
  have htriangle:=norm_add_le
    (zac (zal χ z L) c -
      (1/(2*(Real.pi:ℂ)*I))*VIntegral (zal χ z L) c (-T) T)
    ((1/(2*(Real.pi:ℂ)*I))*VIntegral (zal χ z L) c (-T) T)
  rw [sub_add_cancel] at htriangle
  exact htriangle.trans (add_le_add (htr q χ hn L c T hc (by linarith) hT) hnorm)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set
theorem zdG {z η:ℝ}
    (hz:0≤z) (hz1:z≤1) (hη:0 < η) (hη1:η≤1/4) :
    ∃ C:ℝ,0 < C ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ δ c T:ℝ,0 < δ → δ ≤ η → c≤1/2 → 0 < T →
      ∀ f:ℂ → ℂ,
      (∀ s ∈ zaj δ (2*T),exp (f s) = χ.LFunction s) →
      ∀ w:ℂ,-δ/2≤w.re → w.re≤c → |w.im| ≤ T →
      ‖zao χ z f (1+w)‖ ≤ C*(((q:ℝ)+2)*(T+2))^η:=by
  obtain ⟨C,hC,hb⟩:=zdJ hz hz1 hη hη1
  refine ⟨C,hC,?_⟩
  intro q _ χ hn δ c T hδ hδη hc hT f he w hw hwc hwi
  have hmem:1+w ∈ zaj δ (2*T):=by
    change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧
      (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
    simp only [add_re,one_re,add_im,one_im,zero_add]
    obtain ⟨hwmin,hwmax⟩:=abs_le.mp hwi
    constructor <;> constructor <;> linarith
  apply hb q χ hn f T hT.le (1+w) _ _ _ (he (1+w) hmem)
  · simp only [add_re,one_re]
    linarith
  · simp only [add_re,one_re]
    linarith
  · simpa only [add_im,one_im,zero_add] using hwi
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Set
theorem zdW {z ε:ℝ}
    (hz:0≤z) (hz1:z≤1) (hε:0 < ε) (hε1:ε≤1) :
    ∃ A C K:ℝ,0 < A ∧ A≤1/4 ∧ 0 < C ∧ 0 < K ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ L c T:ℝ,0≤L → 0 < c → c≤1/2 → 3 < T →
      let δ:=zau A ε q (2*T)
      let B:=K*(((q:ℝ)+2)*(T+2))^(1/4:ℝ)
      ‖zac (zal χ z L) c‖ ≤
        C*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*c)*T^(-1/2:ℝ) +
        (1/(2*Real.pi))*((5*B*Real.exp (-(L*(δ/2))))*Real.pi +
          2*((5*B*Real.exp (L*c)/(1+T^2))*(δ/2+c))):=by
  obtain ⟨A,hA,hA4,hlog⟩:=zee hε hε1
  obtain ⟨C,hC,hest⟩:=zdV hz hz1
  obtain ⟨K,hK,hbounds⟩:=zdG hz hz1
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤1/4)
  refine ⟨A,C,K,hA,hA4,hC,hK,?_⟩
  intro q _ χ hn L c T hL hc hc1 hT
  let δ:=zau A ε q (2*T)
  let B:=K*(((q:ℝ)+2)*(T+2))^(1/4:ℝ)
  have hδ:0 < δ:=by
    dsimp [δ,zau]
    exact mul_pos hA (Real.rpow_pos_of_pos (by positivity) _)
  have hδ4:δ≤1/4:=by
    have hw:1≤((q:ℝ)+2)*(2*T+2):=by
      nlinarith [Nat.cast_nonneg (α:=ℝ) q]
    have hp:=Real.rpow_le_one_of_one_le_of_nonpos hw (show -ε≤0 by linarith)
    exact (mul_le_of_le_one_right hA.le hp).trans hA4
  obtain ⟨f,hf,hf0,he⟩:=hlog q χ hn (2*T) (by linarith)
    (zaz χ (3/2)) (zbs χ (by norm_num))
  have hb (w:ℂ) (hw : -δ/2≤w.re) (hwc:w.re≤c) (hwi : |w.im| ≤ T) :
      ‖zao χ z f (1+w)‖ ≤ B:=
    hbounds q χ hn δ c T hδ hδ4 hc1 (by linarith) f he w hw hwc hwi
  apply hest q χ hn L δ c T B hL hδ hδ4 hc hc1 hT (by dsimp [B]; positivity) f hf hf0 he
  · intro t ht
    apply hb
    · simp
    · simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
        zero_mul,sub_zero,add_zero]
      linarith
    · simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_zero,
        mul_one,zero_add,add_zero] using abs_le.mpr ht
  · intro u hu
    apply hb
    · simpa using hu.1
    · simpa using hu.2
    · simp [abs_of_pos (show 0 < T by linarith)]
  · intro u hu
    have hw : |((u:ℂ)-(T:ℂ)*I).im| ≤ T:=by
      simp [abs_of_pos (show 0 < T by linarith)]
    have hh:=hb ((u:ℂ)-(T:ℂ)*I) (by simpa using hu.1) (by simpa using hu.2) hw
    simpa only [sub_eq_add_neg] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zbe {L C:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hq:(q:ℝ)≤L^C) :
    (q:ℝ)+2≤3*L^C:=by
  have hp:=Real.one_le_rpow hL hC
  linarith
theorem zek {L C B:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hB:0≤B) (hq:(q:ℝ)≤L^C) :
    ((q:ℝ)+2)*(2*L^B+2)≤12*L^(C+B):=by
  have hq':=zbe hL hC hq
  have hp:=Real.one_le_rpow hL hB
  have ht:2*L^B+2≤4*L^B:=by linarith
  calc
    _≤(3*L^C)*(4*L^B):=mul_le_mul hq' ht (by positivity) (by positivity)
    _=12*L^(C+B):=by rw [Real.rpow_add (by linarith:0 < L)]; ring
theorem zem {L C B A ε:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hB:0≤B) (hA:0≤A) (hε:0 ≤ ε)
    (hq:(q:ℝ)≤L^C) :
    A*(12:ℝ)^(-ε)*L^(-(C+B)*ε)≤zau A ε q (2*L^B):=by
  have hprod:=zek hL hC hB hq
  have hp:(12*L^(C+B))^(-ε)≤(((q:ℝ)+2)*(2*L^B+2))^(-ε):=
    Real.rpow_le_rpow_of_nonpos (by positivity) hprod (by linarith)
  have he:(12*L^(C+B))^(-ε)=(12:ℝ)^(-ε)*L^(-(C+B)*ε):=by
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul (by linarith:0≤L)]
    congr 2
    ring
  rw [he] at hp
  simpa only [zau,mul_assoc] using mul_le_mul_of_nonneg_left hp hA
theorem zen {L C B A ε:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hB:0≤B) (hA:0≤A) (hε:0 ≤ ε)
    (hq:(q:ℝ)≤L^C) (he:(C+B)*ε=1/2) :
    (A*(12:ℝ)^(-ε)/2)*L^(1/2:ℝ) ≤
      L*(zau A ε q (2*L^B)/2):=by
  have h:=mul_le_mul_of_nonneg_left (zem hL hC hB hA hε hq)
    (show 0≤L/2 by linarith)
  have hexp : -(C+B)*ε = -(1/2:ℝ):=by linarith
  rw [hexp] at h
  have hp:L*L^(-(1/2:ℝ))=L^(1/2:ℝ):=by
    nth_rw 1 [←Real.rpow_one L]
    rw [←Real.rpow_add (by linarith:0 < L)]
    norm_num
  calc
    _=(L/2)*(A*(12:ℝ)^(-ε)*L^(-(1/2:ℝ))):=by rw [←hp]; ring
    _≤(L/2)*zau A ε q (2*L^B):=h
    _ = _:=by ring
theorem zel {L C B D:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hq:(q:ℝ)≤L^C)
    (he:C/4-B/2 ≤ -D) :
    ((q:ℝ)+2)^(1/4:ℝ)*(L^B)^(-1/2:ℝ)≤(3:ℝ)^(1/4:ℝ)*L^(-D):=by
  have hq':=Real.rpow_le_rpow (show (0:ℝ)≤q+2 by positivity)
    (zbe hL hC hq) (by norm_num:(0:ℝ)≤1/4)
  calc
    _≤(3*L^C)^(1/4:ℝ)*(L^B)^(-1/2:ℝ):=
      mul_le_mul_of_nonneg_right hq' (Real.rpow_nonneg (by positivity) _)
    _=(3:ℝ)^(1/4:ℝ)*L^(C/4-B/2):=by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ←Real.rpow_mul (by linarith:0≤L),←Real.rpow_mul (by linarith:0≤L),
        mul_assoc,←Real.rpow_add (by linarith:0 < L)]
      congr 2
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL he) (by positivity)
theorem zeh {L C B D:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hB:0≤B) (hq:(q:ℝ)≤L^C)
    (he:C/4-7*B/4 ≤ -D) :
    (((q:ℝ)+2)*(L^B+2))^(1/4:ℝ)/(1+(L^B)^2)≤(9:ℝ)^(1/4:ℝ)*L^(-D):=by
  have hL0:0 < L:=by linarith
  have hq':=zbe hL hC hq
  have hpow:1≤L^B:=Real.one_le_rpow hL hB
  have ht:L^B+2≤3*L^B:=by linarith
  have hprod:((q:ℝ)+2)*(L^B+2)≤9*L^(C+B):=by
    calc
      _≤(3*L^C)*(3*L^B):=mul_le_mul hq' ht (by positivity) (by positivity)
      _ = _:=by rw [Real.rpow_add hL0]; ring
  have hsquare:(L^B)^2=L^(2*B):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hL0.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  calc
    _≤(9*L^(C+B))^(1/4:ℝ)/(L^B)^2:=div_le_div₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) hprod (by norm_num)) (by positivity) (by linarith [sq_nonneg (L^B)])
    _=(9:ℝ)^(1/4:ℝ)*L^(C/4-7*B/4):=by
      rw [hsquare,Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hL0.le,
        mul_div_assoc,←Real.rpow_sub hL0]
      congr 2
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL he) (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem zfO {a α:ℝ} (ha:0 < a) (hα:0 < α)
    (p b:ℝ) :
    (fun L:ℝ => L^p*Real.exp (-a*L^α)) =o[atTop] (fun L => L^b):=by
  have h:=(isBigO_refl (fun L:ℝ => L^p) atTop).mul_isLittleO
    (zgC ha hα (b-p))
  apply h.congr' (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [←Real.rpow_add hL]
  congr 1
  ring
theorem zej {L C B:ℝ} {q:ℕ}
    (hL:1≤L) (hC:0≤C) (hB:0≤B) (hq:(q:ℝ)≤L^C) :
    (((q:ℝ)+2)*(L^B+2))^(1/4:ℝ)≤(9:ℝ)^(1/4:ℝ)*L^((C+B)/4):=by
  have hp:=Real.one_le_rpow hL hB
  have ht:L^B+2≤3*L^B:=by linarith
  have hprod:((q:ℝ)+2)*(L^B+2)≤9*L^(C+B):=by
    calc
      _≤(3*L^C)*(3*L^B):=mul_le_mul (zbe hL hC hq) ht
        (by positivity) (by positivity)
      _ = _:=by rw [Real.rpow_add (by linarith:0 < L)]; ring
  calc
    _≤(9*L^(C+B))^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) hprod (by norm_num)
    _ = _:=by
      rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul (by linarith:0≤L)]
      congr 2
      ring
theorem zei {C B A ε:ℝ}
    (hC:0≤C) (hB:0≤B) (hA:0 < A) (hε:0 < ε)
    (he:(C+B)*ε=1/2) (D:ℝ) :
    ∀ᶠ L:ℝ in atTop,∀ q:ℕ,(q:ℝ)≤L^C →
      (((q:ℝ)+2)*(L^B+2))^(1/4:ℝ)*
        Real.exp (-(L*(zau A ε q (2*L^B)/2))) ≤
      (9:ℝ)^(1/4:ℝ)*L^(-D):=by
  let a:=A*(12:ℝ)^(-ε)/2
  have ha:0 < a:=by dsimp [a]; positivity
  have hdec:=zfO ha (by norm_num:(0:ℝ) < 1/2)
    ((C+B)/4) (-D)
  filter_upwards [eventually_ge_atTop (1:ℝ),hdec.def zero_lt_one] with L hL hdecL
  intro q hq
  have hLL:0 < L:=by linarith
  have hdecL' : L^((C+B)/4)*Real.exp (-a*L^(1/2:ℝ))≤L^(-D):=by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤L^((C+B)/4)*
      Real.exp (-a*L^(1/2:ℝ)) by positivity),
      abs_of_nonneg (Real.rpow_nonneg hLL.le _),one_mul] using hdecL
  have hg:=zen hL hC hB hA.le hε.le hq he
  have hExp:Real.exp (-(L*(zau A ε q (2*L^B)/2))) ≤
      Real.exp (-a*L^(1/2:ℝ)):=Real.exp_le_exp.mpr (by dsimp [a]; linarith)
  calc
    _≤((9:ℝ)^(1/4:ℝ)*L^((C+B)/4))*Real.exp (-a*L^(1/2:ℝ)):=
      mul_le_mul (zej hL hC hB hq) hExp
        (Real.exp_pos _).le (by positivity)
    _=(9:ℝ)^(1/4:ℝ)*(L^((C+B)/4)*Real.exp (-a*L^(1/2:ℝ))):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hdecL' (by positivity)
theorem zeg {C D:ℝ} (hC:0≤C) (hD:0≤D) :
    ∃ B ε:ℝ,0 < B ∧ 0 < ε ∧ ε≤1 ∧ (C+B)*ε=1/2 ∧
      C/4-B/2 ≤ -D ∧ C/4-7*B/4 ≤ -D:=by
  let B:=2*D+C+10
  have hB:0 < B:=by dsimp [B]; linarith
  have hCB:0 < C+B:=by linarith
  refine ⟨B,1/(2*(C+B)),hB,by positivity,?_,?_,?_,?_⟩
  · apply (div_le_one (by positivity:0 < 2*(C+B))).mpr
    dsimp [B]
    linarith
  · field_simp
  · dsimp [B]; linarith
  · dsimp [B]; linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
theorem zdX {z C D:ℝ}
    (hz:0≤z) (hz1:z≤1) (hC:0≤C) (hD:0≤D) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ L:ℝ in atTop,
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
        (q:ℝ)≤L^C → χ ≠ 1 →
        ‖zac (zal χ z L) (1/L)‖ ≤ K*L^(-D):=by
  obtain ⟨B,ε,hB,hε,hε1,hprod,hBt,hBh⟩:=zeg hC hD
  obtain ⟨A,F,G,hA,hA4,hF,hG,hest⟩:=zdW hz hz1 hε hε1
  let K:=F*Real.exp 1*(3:ℝ)^(1/4:ℝ) +
    (1/(2*Real.pi))*(5*G*Real.pi*(9:ℝ)^(1/4:ℝ) +
      10*G*Real.exp 1*(9:ℝ)^(1/4:ℝ))
  have hK:0 < K:=by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hdec:=zei hC hB.le hA hε hprod D
  have hheight : ∀ᶠ L:ℝ in atTop,3 < L^B:=
    (tendsto_rpow_atTop hB).eventually (eventually_gt_atTop 3)
  filter_upwards [eventually_ge_atTop (2:ℝ),hheight,hdec] with L hL hT hleft
  intro q _ χ hq hn
  have hL0:0 < L:=by linarith
  have hL1:1≤L:=by linarith
  let T:=L^B
  let δ:=zau A ε q (2*T)
  let W:=(((q:ℝ)+2)*(T+2))^(1/4:ℝ)
  have hc:0 < 1/L:=by positivity
  have hc2:1/L≤1/2:=(div_le_iff₀ hL0).mpr (by linarith)
  have hδ4:δ≤1/4:=by
    have hw:1≤((q:ℝ)+2)*(2*T+2):=by
      change 3 < T at hT
      nlinarith [Nat.cast_nonneg (α:=ℝ) q]
    have hp:=Real.rpow_le_one_of_one_le_of_nonpos hw (show -ε≤0 by linarith)
    exact (mul_le_of_le_one_right hA.le hp).trans hA4
  have hlen:δ/2+1/L≤1:=by linarith
  have hLc:L*(1/L)=1:=by field_simp
  have hp:=hest q χ hn L (1/L) T hL0.le hc hc2 hT
  change ‖zac (zal χ z L) (1/L)‖ ≤
    F*((q:ℝ)+2)^(1/4:ℝ)*Real.exp (L*(1/L))*T^(-1/2:ℝ) +
    (1/(2*Real.pi))*((5*(G*W)*Real.exp (-(L*(δ/2))))*Real.pi +
      2*((5*(G*W)*Real.exp (L*(1/L))/(1+T^2))*(δ/2+1/L))) at hp
  rw [hLc] at hp
  have ht:=zel hL1 hC hq hBt
  have hh:=zeh hL1 hC hB.le hq hBh
  have hl:=hleft q hq
  have htail:F*((q:ℝ)+2)^(1/4:ℝ)*Real.exp 1*T^(-1/2:ℝ) ≤
      (F*Real.exp 1*(3:ℝ)^(1/4:ℝ))*L^(-D):=by
    calc
      _=(F*Real.exp 1)*(((q:ℝ)+2)^(1/4:ℝ)*T^(-1/2:ℝ)):=by ring
      _≤(F*Real.exp 1)*((3:ℝ)^(1/4:ℝ)*L^(-D)):=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _:=by ring
  have hleft' : (5*(G*W)*Real.exp (-(L*(δ/2))))*Real.pi ≤
      (5*G*Real.pi*(9:ℝ)^(1/4:ℝ))*L^(-D):=by
    calc
      _=(5*G*Real.pi)*(W*Real.exp (-(L*(δ/2)))):=by ring
      _≤(5*G*Real.pi)*((9:ℝ)^(1/4:ℝ)*L^(-D)):=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _:=by ring
  have hhor:2*((5*(G*W)*Real.exp 1/(1+T^2))*(δ/2+1/L)) ≤
      (10*G*Real.exp 1*(9:ℝ)^(1/4:ℝ))*L^(-D):=by
    calc
      _≤2*(5*(G*W)*Real.exp 1/(1+T^2)):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_of_le_one_right (by dsimp [W]; positivity) hlen
      _=(10*G*Real.exp 1)*(W/(1+T^2)):=by ring
      _≤(10*G*Real.exp 1)*((9:ℝ)^(1/4:ℝ)*L^(-D)):=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _:=by ring
  apply hp.trans
  calc
    _≤(F*Real.exp 1*(3:ℝ)^(1/4:ℝ))*L^(-D)+(1/(2*Real.pi))*
        ((5*G*Real.pi*(9:ℝ)^(1/4:ℝ))*L^(-D) +
          (10*G*Real.exp 1*(9:ℝ)^(1/4:ℝ))*L^(-D)):=
      add_le_add htail (mul_le_mul_of_nonneg_left (add_le_add hleft' hhor) (by positivity))
    _=K*L^(-D):=by dsimp [K]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
theorem zgj {z C D:ℝ}
    (hz:0≤z) (hz1:z≤1) (hC:0≤C) (hD:0≤D) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ x:ℝ in atTop,
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
        (q:ℝ)≤(Real.log x)^C → χ ≠ 1 →
        ‖zaY χ z x‖ ≤ K*x*(Real.log x)^(-D):=by
  obtain ⟨K,hK,h⟩:=zdX hz hz1 hC hD
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually h] with x hx hh
  intro q _ χ hq hn
  have hx0:0 < x:=by linarith
  have hl:0 < Real.log x:=Real.log_pos hx
  have hp:=hh q χ hq hn
  have he:=zdS χ (L:=Real.log x) hz hz1
    (one_div_pos.mpr hl)
  rw [Real.exp_log hx0] at he
  rw [←he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _≤x*(K*(Real.log x)^(-D)):=mul_le_mul_of_nonneg_left hp hx0.le
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
theorem zep {A U V:ℂ} {h:ℝ} (hh:0 < h)
    (he : ‖U-V-(h:ℂ)*A‖ ≤ h*(h+1)) :
    ‖A‖ ≤ h+1+(‖U‖+‖V‖)/h:=by
  have hid:(U-V)-(U-V-(h:ℂ)*A)=(h:ℂ)*A:=by ring
  have ht:=norm_sub_le (U-V) (U-V-(h:ℂ)*A)
  rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] at ht
  have huv:=norm_sub_le U V
  have hb : ‖A‖*h ≤ ‖U‖+‖V‖+h*(h+1):=by linarith
  calc
    _≤(‖U‖+‖V‖+h*(h+1))/h:=(le_div_iff₀ hh).mpr hb
    _ = _:=by field_simp; ring
theorem zgi {z C H:ℝ}
    (hz:0≤z) (hz1:z≤1) (hC:0≤C) (hH:0≤H) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ x:ℝ in atTop,
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
        (q:ℝ)≤(Real.log x)^C → χ ≠ 1 →
        ∀ y:ℝ,x≤y → y≤2*x →
        ‖zaA χ z y‖ ≤ K*x^2*(Real.log x)^(-H):=by
  obtain ⟨K,hK,hR⟩:=zgj hz hz1 hC hH
  obtain ⟨X,hX⟩:=eventually_atTop.mp hR
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max X 3)] with x hx
  intro q _ χ hq hn y hxy hyx
  have hxX:X≤x:=(le_max_left _ _).trans hx
  have hx3:3≤x:=(le_max_right _ _).trans hx
  have hx0:0 < x:=by linarith
  have hy0:0 < y:=hx0.trans_le hxy
  have hlogx:0 < Real.log x:=Real.log_pos (by linarith)
  have hlog:Real.log x≤Real.log y:=Real.log_le_log hx0 hxy
  have hq' : (q:ℝ)≤(Real.log y)^C:=hq.trans
    (Real.rpow_le_rpow hlogx.le hlog hC)
  have hb:=hX y (hxX.trans hxy) q χ hq' hn
  have hp:(Real.log y)^(-H)≤(Real.log x)^(-H):=
    Real.rpow_le_rpow_of_nonpos hlogx hlog (by linarith)
  have hy2:y^2≤4*x^2:=by nlinarith
  rw [zaA,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy0]
  calc
    _≤y*(K*y*(Real.log y)^(-H)):=mul_le_mul_of_nonneg_left hb hy0.le
    _=K*y^2*(Real.log y)^(-H):=by ring
    _≤K*y^2*(Real.log x)^(-H):=mul_le_mul_of_nonneg_left hp (by positivity)
    _≤K*(4*x^2)*(Real.log x)^(-H):=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy2 hK.le) (Real.rpow_nonneg hlogx.le _)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
theorem zgn {z C D:ℝ}
    (hz:0≤z) (hz1:z≤1) (hC:0≤C) (hD:0≤D) :
    ∃ K:ℝ,0 < K ∧ ∀ᶠ x:ℝ in atTop,
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),
        (q:ℝ)≤(Real.log x)^C → χ ≠ 1 →
        ‖zaD χ z x‖ ≤ K*x*(Real.log x)^(-D):=by
  let B:=D+1
  let H:=2*B
  have hB:0≤B:=by dsimp [B]; linarith
  have hH:0≤H:=by dsimp [H]; positivity
  obtain ⟨K,hK,hbound⟩:=zgi hz hz1 hC hH
  have hsmall:=(isLittleO_log_rpow_rpow_atTop B (by norm_num:(0:ℝ) < 1)).def zero_lt_one
  refine ⟨2+2*K,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),hbound,hsmall]
    with x hx hlog hb hs
  intro q _ χ hq hn
  have hx0:0 < x:=by linarith
  have hl0:0 < Real.log x:=by linarith
  have hp:0 < (Real.log x)^B:=Real.rpow_pos_of_pos hl0 _
  have hp1:1≤(Real.log x)^B:=Real.one_le_rpow hlog hB
  have hpx:(Real.log x)^B≤x:=by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl0.le _),
      Real.rpow_one,abs_of_pos hx0,one_mul] using hs
  let h:=x/(Real.log x)^B
  have hh:0 < h:=div_pos hx0 hp
  have hh1:1≤h:=(le_div_iff₀ hp).mpr (by simpa using hpx)
  have hhx:h≤x:=div_le_self hx0.le hp1
  let E:=K*x^2*(Real.log x)^(-H)
  have he0 : ‖zaA χ z x‖ ≤ E:=
    hb q χ hq hn x le_rfl (by linarith)
  have he1 : ‖zaA χ z (x+h)‖ ≤ E:=
    hb q χ hq hn (x+h) (by linarith) (by linarith)
  have hdiff : ‖zaA χ z (x+h)-zaA χ z x-
      (h:ℂ)*zaD χ z x‖ ≤ h*(h+1):=by
    simpa only [Complex.ofReal_add,add_sub_cancel_left] using zgg χ hz hz1 hx0
      (show x≤x+h by linarith)
  have hsum:=zep hh hdiff
  have hbalance:=zgI (x:=x) (l:=Real.log x) (B:=B)
    (β:=-H) (γ:=0) (μ:=-D) (C:=K) (M:=2) hx0 hlog hK.le (by norm_num)
    (by dsimp [H,B]; linarith) (by dsimp [B]; linarith)
  calc
    _≤h+1+(‖zaA χ z (x+h)‖+
        ‖zaA χ z x‖)/h:=hsum
    _≤2*h+2*E/h:=add_le_add (by linarith)
      (div_le_div_of_nonneg_right (by linarith) hh.le)
    _≤(2+2*K)*x*(Real.log x)^(-D):=by
      simpa only [Real.rpow_zero,mul_one,h,E] using hbalance
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset Filter
theorem zgo {q:ℕ} (χ:DirichletCharacter ℂ q)
    {z Y:ℝ} (hz:0≤z) (hz1:z≤1) (hY:0≤Y) :
    ‖zaD χ z Y‖ ≤ Y:=by
  unfold zaD
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊,‖(zaa z n:ℂ)*χ (n:ZMod q)‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 ⌊Y⌋₊,(1:ℝ):=
      sum_le_sum (fun n _ => zbA χ hz hz1 n)
    _=(⌊Y⌋₊:ℝ):=by simp
    _≤Y:=Nat.floor_le hY
theorem zgk {z C D:ℝ}
    (hz:0≤z) (hz1:z≤1) (hC:0≤C) (hD:0≤D) :
    ∃ K:ℝ,0≤K ∧ ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],
      (q:ℝ)≤(Real.log Y)^C → ∀ χ:DirichletCharacter ℂ q,χ ≠ 1 →
      ‖zaD χ z Y‖ ≤ K*Y*(Real.log Y)^(-D):=by
  obtain ⟨K,hK,h⟩:=zgn hz hz1 hC hD
  obtain ⟨X,hX⟩:=eventually_atTop.mp h
  let Y₀:=max X 3
  let K':=max K ((Real.log Y₀)^D)
  have hKK:K≤K':=le_max_left _ _
  have hK' : 0≤K':=hK.le.trans hKK
  have hY₀:3≤Y₀:=le_max_right _ _
  refine ⟨K',hK',?_⟩
  intro Y hY q _ hq χ hn
  have hY0:0 < Y:=by linarith
  have hlog:0 < Real.log Y:=Real.log_pos (by linarith)
  by_cases hYY:Y₀≤Y
  · have hb:=hX Y ((le_max_left X 3).trans hYY) q χ hq hn
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK hY0.le) (Real.rpow_nonneg hlog.le _))
  · have hYY' : Y≤Y₀:=(lt_of_not_ge hYY).le
    have hp:(Real.log Y)^D≤K':=
      (Real.rpow_le_rpow hlog.le (Real.log_le_log hY0 hYY') hD).trans (le_max_right _ _)
    have hfactor:1≤K'*(Real.log Y)^(-D):=by
      rw [Real.rpow_neg hlog.le,←div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hlog D)).mpr (by simpa using hp)
    calc
      _≤Y:=zgo χ hz hz1 hY0.le
      _≤(K'*(Real.log Y)^(-D))*Y:=by
        simpa using mul_le_mul_of_nonneg_right hfactor hY0.le
      _ = _:=by ring
theorem zgc:PublishedInputs.SquarefreeCharacterEstimateInput:=by
  intro z hz C D hC hD
  have hz0:0≤z:=by rcases hz with rfl | rfl <;> norm_num
  have hz1:z≤1:=by rcases hz with rfl | rfl <;> norm_num
  exact zgk hz0 hz1 hC.le hD
end JointDickman
end OAI

open OAI.JointDickman
set_option maxHeartbeats 800000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1.H2:=
  zgc
