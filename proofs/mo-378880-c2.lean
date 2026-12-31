import OMAStatements.S_mo_378880_c2
import Mathlib

/-!
Proof. Write the simplex in barycentric coordinates. The sum of the coordinates of the vertex
number `i` is `n + 1 - 2 i`, so the hyperplane separates the first vertices (positive value)
from the last ones (negative value), and for odd `n` it passes through the middle vertex.

Even case. A point of the section has weights `μ` on the vertices with
`∑ c_a μ_a = ∑ c_b μ_b =: s > 0` (positive side `a`, negative side `b`, `c` the absolute
values). The map `μ ↦ ((c_a μ_a / s)_a, (c_b μ_b / s)_b)` is a bijection from the section to
`Δ × Δ`; it and its inverse are quotients of a linear map by a positive linear function, so
they send open segments into open segments. Such a bijection carries convex extreme subsets
to convex extreme subsets, which gives the isomorphism of the ordered sets of faces
(`combEquiv_of`, `proj_seg`, `T_combEquiv`). The vertices are affinely independent
(`vert_affineIndependent`), so the passage to barycentric coordinates keeps the faces
(`combEquiv_linear_image`).

Vertex list. Each point of the section is the convex combination, with weights
`μ_a μ_b (c_a + c_b) / s`, of the points where the edges from a positive to a negative
vertex meet the hyperplane (`sec_eq_hull`), and these are the listed points (`u_eq`).

Odd case. Splitting off the weight of the middle vertex shows that the section is the convex
hull of the middle vertex and of the section of the opposite facet of the simplex (`pyr`);
the latter is treated as in the even case. It is a face because the barycentric coordinate
of the middle vertex, here half of the difference of the two middle coordinates, is
nonnegative and vanishes exactly there (`sec_face`).
-/

open Set

open OMA.S_mo_378880_c2

namespace MidwayAux

universe u v

section General

variable {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

theorem face_image {K : Set E} {K' : Set E'} (φ : E → E') (ψ : E' → E)
    (hK' : Convex ℝ K')
    (hφ : ∀ x ∈ K, φ x ∈ K') (hψ : ∀ y ∈ K', ψ y ∈ K)
    (h1 : ∀ x ∈ K, ψ (φ x) = x) (h2 : ∀ y ∈ K', φ (ψ y) = y)
    (sψ : ∀ x ∈ K', ∀ y ∈ K', ∀ z ∈ openSegment ℝ x y, ψ z ∈ openSegment ℝ (ψ x) (ψ y))
    {F : Set E} (hF : IsFace K F) : IsFace K' (φ '' F) := by
  obtain ⟨hc, hsub, hext⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · rw [convex_iff_openSegment_subset]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    have hxK := hsub hx
    have hyK := hsub hy
    have hzK' : z ∈ K' := hK'.openSegment_subset (hφ x hxK) (hφ y hyK) hz
    have hs := sψ _ (hφ x hxK) _ (hφ y hyK) z hz
    rw [h1 x hxK, h1 y hyK] at hs
    exact ⟨ψ z, hc.openSegment_subset hx hy hs, h2 z hzK'⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hφ x (hsub hx)
  · intro x hx y hy z hz hzs
    obtain ⟨w, hw, rfl⟩ := hz
    have hs := sψ x hx y hy _ hzs
    rw [h1 w (hsub hw)] at hs
    exact ⟨ψ x, hext (hψ x hx) (hψ y hy) hw hs, h2 x hx⟩

theorem combEquiv_of {K : Set E} {K' : Set E'} (φ : E → E') (ψ : E' → E)
    (hK : Convex ℝ K) (hK' : Convex ℝ K')
    (hφ : ∀ x ∈ K, φ x ∈ K') (hψ : ∀ y ∈ K', ψ y ∈ K)
    (h1 : ∀ x ∈ K, ψ (φ x) = x) (h2 : ∀ y ∈ K', φ (ψ y) = y)
    (sφ : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ openSegment ℝ x y, φ z ∈ openSegment ℝ (φ x) (φ y))
    (sψ : ∀ x ∈ K', ∀ y ∈ K', ∀ z ∈ openSegment ℝ x y, ψ z ∈ openSegment ℝ (ψ x) (ψ y)) :
    CombEquiv K K' := by
  refine ⟨{ toFun := fun F => ⟨φ '' F.1, face_image φ ψ hK' hφ hψ h1 h2 sψ F.2⟩
            invFun := fun G => ⟨ψ '' G.1, face_image ψ φ hK hψ hφ h2 h1 sφ G.2⟩
            left_inv := ?_
            right_inv := ?_
            map_rel_iff' := ?_ }⟩
  · rintro ⟨F, hF⟩
    apply Subtype.ext
    show ψ '' (φ '' F) = F
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [h1 y (hF.2.subset hy)]
      exact hy
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, h1 x (hF.2.subset hx)⟩
  · rintro ⟨G, hG⟩
    apply Subtype.ext
    show φ '' (ψ '' G) = G
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [h2 y (hG.2.subset hy)]
      exact hy
    · intro hx
      exact ⟨ψ x, ⟨x, hx, rfl⟩, h2 x (hG.2.subset hx)⟩
  · rintro ⟨F, hF⟩ ⟨F', hF'⟩
    show φ '' F ⊆ φ '' F' ↔ F ⊆ F'
    constructor
    · intro hsub x hx
      obtain ⟨y, hy, hxy⟩ := hsub ⟨x, hx, rfl⟩
      have : x = y := by
        rw [← h1 x (hF.2.subset hx), ← h1 y (hF'.2.subset hy), hxy]
      rw [this]
      exact hy
    · exact fun hsub => Set.image_mono hsub

theorem CombEquiv.symm {K : Set E} {K' : Set E'} (h : CombEquiv K K') : CombEquiv K' K :=
  h.elim fun e => ⟨e.symm⟩

theorem CombEquiv.trans {E'' : Type*} [AddCommGroup E''] [Module ℝ E''] {K : Set E} {K' : Set E'}
    {K'' : Set E''} (h : CombEquiv K K') (h' : CombEquiv K' K'') : CombEquiv K K'' :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

/-- An injective linear map keeps the faces. -/
theorem combEquiv_linear_image (L : E →ₗ[ℝ] E') {K : Set E} (hK : Convex ℝ K)
    (hinj : Set.InjOn L K) : CombEquiv K (L '' K) := by
  classical
  by_cases hne : Nonempty E
  swap
  · exact absurd ⟨(0 : E)⟩ hne
  have hl : ∀ x ∈ K, Function.invFunOn L K (L x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  refine combEquiv_of L (Function.invFunOn L K) hK (hK.linear_image L)
    (fun x hx => ⟨x, hx, rfl⟩) ?_ hl ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
  · rintro x - y - _ ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨a, b, ha, hb, hab, rfl⟩
    have hz : a • x + b • y ∈ K := hK hx hy ha.le hb.le hab
    have : a • L x + b • L y = L (a • x + b • y) := by simp
    rw [this, hl x hx, hl y hy, hl _ hz]
    exact ⟨a, b, ha, hb, hab, rfl⟩

/-- A projective map sends open segments into open segments. -/
theorem proj_seg (N : E → E') (ℓ : E → ℝ)
    (hN : ∀ (a b : ℝ) (x y : E), N (a • x + b • y) = a • N x + b • N y)
    (hℓ : ∀ (a b : ℝ) (x y : E), ℓ (a • x + b • y) = a * ℓ x + b * ℓ y)
    {x y z : E} (hx : 0 < ℓ x) (hy : 0 < ℓ y) (hz : z ∈ openSegment ℝ x y) :
    (ℓ z)⁻¹ • N z ∈ openSegment ℝ ((ℓ x)⁻¹ • N x) ((ℓ y)⁻¹ • N y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [hN, hℓ]
  have hpos : 0 < a * ℓ x + b * ℓ y := by positivity
  refine ⟨a * ℓ x / (a * ℓ x + b * ℓ y), b * ℓ y / (a * ℓ x + b * ℓ y), by positivity,
    by positivity, ?_, ?_⟩
  · field_simp
  · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> field_simp

end General

section Prod

variable {α : Type*} {β : Type*} [Fintype α] [Fintype β] (cA : α → ℝ) (cB : β → ℝ)

/-- Points of the simplex on `α ⊕ β` whose two weighted halves balance. -/
def T : Set (α ⊕ β → ℝ) :=
  {μ | μ ∈ stdSimplex ℝ (α ⊕ β) ∧
    ∑ a, cA a * μ (Sum.inl a) = ∑ b, cB b * μ (Sum.inr b)}

def sA (μ : α ⊕ β → ℝ) : ℝ := ∑ a, cA a * μ (Sum.inl a)

def NA (μ : α ⊕ β → ℝ) : (α → ℝ) × (β → ℝ) :=
  (fun a => cA a * μ (Sum.inl a), fun b => cB b * μ (Sum.inr b))

noncomputable def dB (w : (α → ℝ) × (β → ℝ)) : ℝ := ∑ a, w.1 a / cA a + ∑ b, w.2 b / cB b

noncomputable def NB (w : (α → ℝ) × (β → ℝ)) : α ⊕ β → ℝ :=
  Sum.elim (fun a => w.1 a / cA a) (fun b => w.2 b / cB b)

variable {cA cB}

theorem T_convex : Convex ℝ (T cA cB) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
  have e1 : ∑ i, cA i * (a • x + b • y) (Sum.inl i)
      = a * ∑ i, cA i * x (Sum.inl i) + b * ∑ i, cA i * y (Sum.inl i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have e2 : ∑ i, cB i * (a • x + b • y) (Sum.inr i)
      = a * ∑ i, cB i * x (Sum.inr i) + b * ∑ i, cB i * y (Sum.inr i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  show ∑ i, cA i * (a • x + b • y) (Sum.inl i) = ∑ i, cB i * (a • x + b • y) (Sum.inr i)
  rw [e1, e2, hx.2, hy.2]

theorem sA_pos (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {μ : α ⊕ β → ℝ} (hμ : μ ∈ T cA cB) :
    0 < sA cA μ := by
  obtain ⟨⟨h0, h1⟩, heq⟩ := hμ
  have hnn : 0 ≤ sA cA μ := Finset.sum_nonneg fun a _ => mul_nonneg (hA a).le (h0 _)
  rcases hnn.lt_or_eq with h | h
  · exact h
  exfalso
  have hz : ∑ a, cA a * μ (Sum.inl a) = 0 := h.symm
  have hz' : ∑ b, cB b * μ (Sum.inr b) = 0 := by rw [← heq]; exact hz
  have ha : ∀ a, μ (Sum.inl a) = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hA a).le (h0 (Sum.inl a)))).1 hz a (Finset.mem_univ a)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hA a).ne'
    · exact h'
  have hb : ∀ b, μ (Sum.inr b) = 0 := by
    intro b
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (hB b).le (h0 (Sum.inr b)))).1 hz' b (Finset.mem_univ b)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hB b).ne'
    · exact h'
  rw [Fintype.sum_sum_type] at h1
  simp [ha, hb] at h1

theorem dB_pos (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {w : (α → ℝ) × (β → ℝ)}
    (hw : w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β) : 0 < dB cA cB w := by
  obtain ⟨⟨h0, h1⟩, ⟨h0', -⟩⟩ := hw
  have h2 : 0 ≤ ∑ b, w.2 b / cB b := Finset.sum_nonneg fun b _ => div_nonneg (h0' b) (hB b).le
  have h3 : 0 < ∑ a, w.1 a / cA a := by
    have hnn : 0 ≤ ∑ a, w.1 a / cA a := Finset.sum_nonneg fun a _ => div_nonneg (h0 a) (hA a).le
    rcases hnn.lt_or_eq with h | h
    · exact h
    exfalso
    have ha : ∀ a, w.1 a = 0 := by
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => div_nonneg (h0 a) (hA a).le)).1 h.symm a (Finset.mem_univ a)
      rcases div_eq_zero_iff.1 this with h' | h'
      · exact h'
      · exact absurd h' (hA a).ne'
    simp [ha] at h1
  unfold dB
  linarith

theorem T_combEquiv (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) :
    CombEquiv (T cA cB) (stdSimplex ℝ α ×ˢ stdSimplex ℝ β) := by
  have hNA : ∀ (a b : ℝ) (x y : α ⊕ β → ℝ),
      NA cA cB (a • x + b • y) = a • NA cA cB x + b • NA cA cB y := by
    intro a b x y
    ext i <;> simp [NA] <;> ring
  have hsA : ∀ (a b : ℝ) (x y : α ⊕ β → ℝ),
      sA cA (a • x + b • y) = a * sA cA x + b * sA cA y := by
    intro a b x y
    unfold sA
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hNB : ∀ (a b : ℝ) (x y : (α → ℝ) × (β → ℝ)),
      NB cA cB (a • x + b • y) = a • NB cA cB x + b • NB cA cB y := by
    intro a b x y
    ext i
    rcases i with i | i <;> simp [NB] <;> ring
  have hdB : ∀ (a b : ℝ) (x y : (α → ℝ) × (β → ℝ)),
      dB cA cB (a • x + b • y) = a * dB cA cB x + b * dB cA cB y := by
    intro a b x y
    unfold dB
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∑ i, (a • x + b • y).1 i / cA i = ∑ i, a * (x.1 i / cA i) + ∑ i, b * (y.1 i / cA i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have e2 : ∑ i, (a • x + b • y).2 i / cB i = ∑ i, a * (x.2 i / cB i) + ∑ i, b * (y.2 i / cB i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [e1, e2]
    ring
  -- the maps
  have hφ : ∀ μ ∈ T cA cB, (sA cA μ)⁻¹ • NA cA cB μ ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β := by
    intro μ hμ
    have hs := sA_pos hA hB hμ
    obtain ⟨⟨h0, h1⟩, heq⟩ := hμ
    refine ⟨⟨fun a => ?_, ?_⟩, ⟨fun b => ?_, ?_⟩⟩
    · show 0 ≤ (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a))
      exact mul_nonneg (inv_nonneg.2 hs.le) (mul_nonneg (hA a).le (h0 _))
    · show ∑ a, (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    · show 0 ≤ (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b))
      exact mul_nonneg (inv_nonneg.2 hs.le) (mul_nonneg (hB b).le (h0 _))
    · show ∑ b, (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) = 1
      rw [← Finset.mul_sum, ← heq]
      exact inv_mul_cancel₀ hs.ne'
  have hsψ : ∀ w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β,
      sA cA ((dB cA cB w)⁻¹ • NB cA cB w) = (dB cA cB w)⁻¹ := by
    intro w hw
    obtain ⟨⟨h0, h1⟩, -⟩ := hw
    show ∑ a, cA a * ((dB cA cB w)⁻¹ * (w.1 a / cA a)) = _
    have : ∀ a, cA a * ((dB cA cB w)⁻¹ * (w.1 a / cA a)) = (dB cA cB w)⁻¹ * w.1 a := by
      intro a
      have := (hA a).ne'
      field_simp
    simp_rw [this]
    rw [← Finset.mul_sum, h1, mul_one]
  have hψ : ∀ w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β, (dB cA cB w)⁻¹ • NB cA cB w ∈ T cA cB := by
    intro w hw
    have hd := dB_pos hA hB hw
    have hs := hsψ w hw
    obtain ⟨⟨h0, h1⟩, ⟨h0', h1'⟩⟩ := hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (a | b)
      · show 0 ≤ (dB cA cB w)⁻¹ * (w.1 a / cA a)
        exact mul_nonneg (inv_nonneg.2 hd.le) (div_nonneg (h0 a) (hA a).le)
      · show 0 ≤ (dB cA cB w)⁻¹ * (w.2 b / cB b)
        exact mul_nonneg (inv_nonneg.2 hd.le) (div_nonneg (h0' b) (hB b).le)
    · rw [Fintype.sum_sum_type]
      show ∑ a, (dB cA cB w)⁻¹ * (w.1 a / cA a) + ∑ b, (dB cA cB w)⁻¹ * (w.2 b / cB b) = 1
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      exact inv_mul_cancel₀ hd.ne'
    · show sA cA ((dB cA cB w)⁻¹ • NB cA cB w) = ∑ b, cB b * ((dB cA cB w)⁻¹ * (w.2 b / cB b))
      rw [hs]
      have : ∀ b, cB b * ((dB cA cB w)⁻¹ * (w.2 b / cB b)) = (dB cA cB w)⁻¹ * w.2 b := by
        intro b
        have := (hB b).ne'
        field_simp
      simp_rw [this]
      rw [← Finset.mul_sum, h1', mul_one]
  have hdφ : ∀ μ ∈ T cA cB, dB cA cB ((sA cA μ)⁻¹ • NA cA cB μ) = (sA cA μ)⁻¹ := by
    intro μ hμ
    obtain ⟨⟨h0, h1⟩, heq⟩ := hμ
    show ∑ a, (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) / cA a
      + ∑ b, (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) / cB b = _
    have e1 : ∀ a, (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) / cA a = (sA cA μ)⁻¹ * μ (Sum.inl a) := by
      intro a
      have := (hA a).ne'
      field_simp
    have e2 : ∀ b, (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) / cB b = (sA cA μ)⁻¹ * μ (Sum.inr b) := by
      intro b
      have := (hB b).ne'
      field_simp
    simp_rw [e1, e2]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Fintype.sum_sum_type, h1, mul_one]
  refine combEquiv_of (fun μ => (sA cA μ)⁻¹ • NA cA cB μ) (fun w => (dB cA cB w)⁻¹ • NB cA cB w)
    T_convex ((convex_stdSimplex ℝ α).prod (convex_stdSimplex ℝ β)) hφ hψ ?_ ?_ ?_ ?_
  · intro μ hμ
    have hs := sA_pos hA hB hμ
    show (dB cA cB ((sA cA μ)⁻¹ • NA cA cB μ))⁻¹ • NB cA cB ((sA cA μ)⁻¹ • NA cA cB μ) = μ
    rw [hdφ μ hμ]
    ext i
    rcases i with a | b
    · show (sA cA μ)⁻¹⁻¹ * ((sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) / cA a) = _
      have := (hA a).ne'
      field_simp
    · show (sA cA μ)⁻¹⁻¹ * ((sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) / cB b) = _
      have := (hB b).ne'
      field_simp
  · intro w hw
    have hd := dB_pos hA hB hw
    show (sA cA ((dB cA cB w)⁻¹ • NB cA cB w))⁻¹ • NA cA cB ((dB cA cB w)⁻¹ • NB cA cB w) = w
    rw [hsψ w hw]
    ext i
    · show (dB cA cB w)⁻¹⁻¹ * (cA i * ((dB cA cB w)⁻¹ * (w.1 i / cA i))) = _
      have := (hA i).ne'
      field_simp
    · show (dB cA cB w)⁻¹⁻¹ * (cB i * ((dB cA cB w)⁻¹ * (w.2 i / cB i))) = _
      have := (hB i).ne'
      field_simp
  · intro x hx y hy z hz
    exact proj_seg (NA cA cB) (sA cA) hNA hsA (sA_pos hA hB hx) (sA_pos hA hB hy) hz
  · intro x hx y hy z hz
    exact proj_seg (NB cA cB) (dB cA cB) hNB hdB (dB_pos hA hB hx) (dB_pos hA hB hy) hz

end Prod


section Sect

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem lc_image_stdSimplex {ι : Type*} [Fintype ι] (v : ι → E) :
    Fintype.linearCombination ℝ v '' stdSimplex ℝ ι = convexHull ℝ (range v) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨μ, hμ, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hμ.1 i) hμ.2
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
      rw [Fintype.linearCombination_apply]
      simp [Pi.single_apply]
    · exact (convex_stdSimplex ℝ ι).linear_image _

variable {α : Type*} {β : Type*} [Fintype α] [Fintype β] {cA : α → ℝ} {cB : β → ℝ}
variable (vA : α → E) (vB : β → E) (h : E →ₗ[ℝ] ℝ)

/-- The section of the simplex with vertices `vA`, `vB` by the hyperplane `h = 0`. -/
def Sec : Set E := convexHull ℝ (range (Sum.elim vA vB)) ∩ {x | h x = 0}

variable {vA vB h}

theorem h_lc (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b) (μ : α ⊕ β → ℝ) :
    h (Fintype.linearCombination ℝ (Sum.elim vA vB) μ)
      = ∑ a, cA a * μ (Sum.inl a) - ∑ b, cB b * μ (Sum.inr b) := by
  rw [Fintype.linearCombination_apply, map_sum, Fintype.sum_sum_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by simp [hhA]; ring
  · exact Finset.sum_congr rfl fun b _ => by simp [hhB]; ring

theorem sec_eq (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b) :
    Sec vA vB h = Fintype.linearCombination ℝ (Sum.elim vA vB) '' T cA cB := by
  unfold Sec
  rw [← lc_image_stdSimplex]
  ext x
  constructor
  · rintro ⟨⟨μ, hμ, rfl⟩, hx⟩
    refine ⟨μ, ⟨hμ, ?_⟩, rfl⟩
    have : h (Fintype.linearCombination ℝ (Sum.elim vA vB) μ) = 0 := hx
    rw [h_lc hhA hhB] at this
    linarith
  · rintro ⟨μ, ⟨hμ, heq⟩, rfl⟩
    refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
    show h (Fintype.linearCombination ℝ (Sum.elim vA vB) μ) = 0
    rw [h_lc hhA hhB, heq, sub_self]

omit [Fintype α] [Fintype β] in
theorem sec_convex : Convex ℝ (Sec vA vB h) := by
  refine (convex_convexHull ℝ _).inter ?_
  intro x hx y hy a b _ _ _
  have hx' : h x = 0 := hx
  have hy' : h y = 0 := hy
  show h (a • x + b • y) = 0
  simp [hx', hy']

theorem sec_combEquiv (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b)
    (hind : AffineIndependent ℝ (Sum.elim vA vB)) :
    CombEquiv (Sec vA vB h) (stdSimplex ℝ α ×ˢ stdSimplex ℝ β) := by
  rw [sec_eq hhA hhB]
  refine CombEquiv.trans (CombEquiv.symm (combEquiv_linear_image _ T_convex ?_)) (T_combEquiv hA hB)
  intro μ hμ ν hν heq
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hind
  apply hind μ ν hμ.1.2 hν.1.2
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ.1.2,
    Finset.affineCombination_eq_linear_combination _ _ _ hν.1.2]
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply] at heq
  exact heq

theorem sec_eq_hull (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b) :
    Sec vA vB h = convexHull ℝ (range fun p : α × β =>
      (cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2) := by
  apply Subset.antisymm
  · rw [sec_eq hhA hhB]
    rintro _ ⟨μ, hμ, rfl⟩
    have hs := sA_pos hA hB hμ
    obtain ⟨⟨h0, h1⟩, heq⟩ := hμ
    set s : ℝ := sA cA μ with hsdef
    have hsA : ∑ a, cA a * μ (Sum.inl a) = s := rfl
    have hsB : ∑ b, cB b * μ (Sum.inr b) = s := heq.symm
    rw [Fintype.sum_sum_type] at h1
    have key : Fintype.linearCombination ℝ (Sum.elim vA vB) μ
        = ∑ p : α × β, (μ (Sum.inl p.1) * μ (Sum.inr p.2) * (cA p.1 + cB p.2) / s) •
          ((cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2) := by
      have e : ∀ p : α × β, (μ (Sum.inl p.1) * μ (Sum.inr p.2) * (cA p.1 + cB p.2) / s) •
          ((cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2)
          = (μ (Sum.inl p.1) / s * (cB p.2 * μ (Sum.inr p.2))) • vA p.1
            + (μ (Sum.inr p.2) / s * (cA p.1 * μ (Sum.inl p.1))) • vB p.2 := by
        intro p
        have h3 : cA p.1 + cB p.2 ≠ 0 := (add_pos (hA p.1) (hB p.2)).ne'
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
      simp_rw [e]
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hsA, hsB]
      rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by
          congr 1
          field_simp
      · exact Finset.sum_congr rfl fun b _ => by
          congr 1
          field_simp
    rw [key]
    refine (convex_convexHull ℝ _).sum_mem (fun p _ => ?_) ?_
      (fun p _ => subset_convexHull ℝ _ ⟨p, rfl⟩)
    · exact div_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (add_pos (hA _) (hB _)).le) hs.le
    · have e : ∀ p : α × β, μ (Sum.inl p.1) * μ (Sum.inr p.2) * (cA p.1 + cB p.2) / s
          = (cA p.1 * μ (Sum.inl p.1)) * μ (Sum.inr p.2) / s
            + μ (Sum.inl p.1) * (cB p.2 * μ (Sum.inr p.2)) / s := by
        intro p
        ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hsA, hsB]
      field_simp
      linarith
  · apply convexHull_min _ sec_convex
    rintro _ ⟨p, rfl⟩
    have h3 : cA p.1 + cB p.2 ≠ 0 := (add_pos (hA p.1) (hB p.2)).ne'
    refine ⟨?_, ?_⟩
    · have hx : vA p.1 ∈ convexHull ℝ (range (Sum.elim vA vB)) :=
        subset_convexHull ℝ _ ⟨Sum.inl p.1, rfl⟩
      have hy : vB p.2 ∈ convexHull ℝ (range (Sum.elim vA vB)) :=
        subset_convexHull ℝ _ ⟨Sum.inr p.2, rfl⟩
      refine convex_convexHull ℝ _ hx hy
        (div_nonneg (hB _).le (add_pos (hA _) (hB _)).le)
        (div_nonneg (hA _).le (add_pos (hA _) (hB _)).le) ?_
      field_simp
      ring
    · show h _ = 0
      simp only [map_add, map_smul, hhA, hhB, smul_eq_mul]
      field_simp
      ring

omit [Fintype α] [Fintype β] in
theorem pyr [Nonempty α] (v0 : E) (hv0 : h v0 = 0) :
    convexHull ℝ (insert v0 (range (Sum.elim vA vB))) ∩ {x | h x = 0}
      = convexHull ℝ (insert v0 (Sec vA vB h)) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hx0⟩
    have hx0' : h x = 0 := hx0
    have hne : (range (Sum.elim vA vB)).Nonempty := ⟨_, ⟨Sum.inl (Classical.arbitrary α), rfl⟩⟩
    rw [convexHull_insert hne, mem_convexJoin] at hx
    obtain ⟨_, rfl, y, hy, p, q, hp, hq, hpq, rfl⟩ := hx
    simp only [map_add, map_smul, hv0, smul_eq_mul, mul_zero, zero_add, mul_eq_zero] at hx0'
    rcases hx0' with hq0 | hy0
    · subst hq0
      have hp1 : p = 1 := by linarith
      subst hp1
      simp only [one_smul, zero_smul, add_zero]
      exact subset_convexHull ℝ _ (mem_insert _ _)
    · exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_insert _ _))
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (show y ∈ Sec vA vB h from ⟨hy, hy0⟩))) hp hq hpq
  · apply convexHull_min
    · rintro x (rfl | ⟨hx, hx0⟩)
      · exact ⟨subset_convexHull ℝ _ (mem_insert _ _), hv0⟩
      · exact ⟨convexHull_mono (subset_insert _ _) hx, hx0⟩
    · refine (convex_convexHull ℝ _).inter ?_
      intro x hx y hy a b _ _ _
      have hx' : h x = 0 := hx
      have hy' : h y = 0 := hy
      show h (a • x + b • y) = 0
      simp [hx', hy']

omit [Fintype α] [Fintype β] in
theorem sec_face [Nonempty α] (v0 : E) (g : E →ₗ[ℝ] ℝ) (hg0 : 0 < g v0)
    (hgA : ∀ a, g (vA a) = 0) (hgB : ∀ b, g (vB b) = 0) :
    IsFace (convexHull ℝ (insert v0 (range (Sum.elim vA vB))) ∩ {x | h x = 0})
      (Sec vA vB h) := by
  have hR : ∀ y ∈ convexHull ℝ (range (Sum.elim vA vB)), g y = 0 := by
    intro y hy
    have hsub : convexHull ℝ (range (Sum.elim vA vB)) ⊆ {y | g y = 0} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        rcases i with a | b
        · exact hgA a
        · exact hgB b
      · intro x hx y hy a b _ _ _
        have hx' : g x = 0 := hx
        have hy' : g y = 0 := hy
        show g (a • x + b • y) = 0
        simp [hx', hy']
    exact hsub hy
  have hne : (range (Sum.elim vA vB)).Nonempty := ⟨_, ⟨Sum.inl (Classical.arbitrary α), rfl⟩⟩
  have hdec : ∀ x ∈ convexHull ℝ (insert v0 (range (Sum.elim vA vB))),
      0 ≤ g x ∧ (g x = 0 → x ∈ convexHull ℝ (range (Sum.elim vA vB))) := by
    intro x hx
    rw [convexHull_insert hne, mem_convexJoin] at hx
    obtain ⟨w, hw, y, hy, p, q, hp, hq, hpq, rfl⟩ := hx
    rw [mem_singleton_iff.1 hw]
    have hgy := hR y hy
    have e : g (p • v0 + q • y) = p * g v0 := by simp [hgy]
    rw [e]
    refine ⟨mul_nonneg hp hg0.le, fun h0 => ?_⟩
    have hp0 : p = 0 := by
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact h'
      · exact absurd h' hg0.ne'
    subst hp0
    have hq1 : q = 1 := by linarith
    subst hq1
    simpa using hy
  refine ⟨sec_convex, ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, hx0⟩
    exact ⟨convexHull_mono (subset_insert _ _) hx, hx0⟩
  · rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ z ⟨hz, hz0⟩ ⟨a, b, ha, hb, hab, rfl⟩
    have hgz := hR _ hz
    have e : g (a • x + b • y) = a * g x + b * g y := by simp
    rw [e] at hgz
    have h1 := (hdec x hx).1
    have h2 := (hdec y hy).1
    have h3 : a * g x = 0 := by
      linarith [mul_nonneg ha.le h1, mul_nonneg hb.le h2]
    have hgx : g x = 0 := by
      rcases mul_eq_zero.1 h3 with h' | h'
      · exact absurd h' ha.ne'
      · exact h'
    exact ⟨(hdec x hx).2 hgx, hx0⟩

end Sect


section Concrete

def hsum (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ k, LinearMap.proj k

theorem hsum_apply (n : ℕ) (x : Fin (n + 1) → ℝ) : hsum n x = ∑ k, x k := by
  simp [hsum]

theorem sum_range_step (N i : ℕ) (hi : i ≤ N) :
    ∑ k ∈ Finset.range N, (if k < i then (-1 : ℝ) else 1) = N - 2 * i := by
  induction N with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge i (N + 1) with hlt | hge
    · rw [ih (by omega)]
      have hN : ¬ N < i := by omega
      simp only [hN, if_false]
      push_cast
      ring
    · have hi' : i = N + 1 := by omega
      subst hi'
      have e : ∑ k ∈ Finset.range N, (if k < N + 1 then (-1 : ℝ) else 1) = -N := by
        rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ)) (fun k hk => by
          rw [if_pos (by have := Finset.mem_range.1 hk; omega)])]
        simp
      rw [e]
      simp only [Nat.lt_succ_self, if_true]
      push_cast
      ring

theorem hsum_vert (n : ℕ) (i : Fin (n + 2)) : hsum n (vert n i) = (n : ℝ) + 1 - 2 * (i : ℕ) := by
  rw [hsum_apply]
  unfold vert
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < (i : ℕ) then (-1 : ℝ) else 1) (n + 1),
    sum_range_step _ _ (by omega)]
  push_cast
  ring

theorem vert_affineIndependent (n : ℕ) : AffineIndependent ℝ (vert n) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w1 w2 h1 h2 heq
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
    Finset.affineCombination_eq_linear_combination _ _ _ h2] at heq
  set d : Fin (n + 2) → ℝ := fun i => w1 i - w2 i with hd
  have hd0 : ∑ i, d i = 0 := by simp [hd, Finset.sum_sub_distrib, h1, h2]
  have hdk : ∀ k : Fin (n + 1), ∑ i, d i * vert n i k = 0 := by
    intro k
    have := congrFun heq k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [hd, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hpref : ∀ j : ℕ, ∑ i : Fin (n + 2), (if (i : ℕ) ≤ j then d i else 0) = 0 := by
    intro j
    by_cases hj : j < n + 1
    · have e : ∀ i : Fin (n + 2),
          d i * vert n i ⟨j, hj⟩ = 2 * (if (i : ℕ) ≤ j then d i else 0) - d i := by
        intro i
        unfold vert
        by_cases hij : j < (i : ℕ)
        · have : ¬ (i : ℕ) ≤ j := by omega
          simp [hij, this]
        · have : (i : ℕ) ≤ j := by omega
          simp [hij, this]
          ring
      have := hdk ⟨j, hj⟩
      simp_rw [e] at this
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd0] at this
      linarith
    · rw [← hd0]
      exact Finset.sum_congr rfl fun i _ => by
        rw [if_pos (by have := i.2; omega)]
  funext i
  have hi : d i = 0 := by
    have e : d i = ∑ i' : Fin (n + 2), (if (i' : ℕ) ≤ (i : ℕ) then d i' else 0)
        - (if (i : ℕ) = 0 then 0
            else ∑ i' : Fin (n + 2), (if (i' : ℕ) ≤ (i : ℕ) - 1 then d i' else 0)) := by
      by_cases hi0 : (i : ℕ) = 0
      · rw [if_pos hi0, sub_zero, Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have : (b : ℕ) ≠ (i : ℕ) := fun h => hb (Fin.ext h)
          rw [if_neg (by omega)]
        · intro h
          exact absurd (Finset.mem_univ i) h
      · rw [if_neg hi0, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have : ¬ (i : ℕ) ≤ (i : ℕ) - 1 := by omega
          simp [this]
        · intro b _ hb
          have hne : (b : ℕ) ≠ (i : ℕ) := fun h => hb (Fin.ext h)
          by_cases hbi : (b : ℕ) ≤ (i : ℕ)
          · have : (b : ℕ) ≤ (i : ℕ) - 1 := by omega
            simp [hbi, this]
          · have : ¬ (b : ℕ) ≤ (i : ℕ) - 1 := by omega
            simp [hbi, this]
        · intro h
          exact absurd (Finset.mem_univ i) h
    rw [e, hpref, hpref]
    simp
  have : w1 i - w2 i = 0 := hi
  linarith

/-- The index map: the vertices before the middle and those after it. -/
def emb (m δ : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) → Fin (2 * m + δ + 2) :=
  Sum.elim (fun a => ⟨a, by omega⟩) (fun b => ⟨m + 1 + δ + b, by omega⟩)

theorem emb_injective (m δ : ℕ) : Function.Injective (emb m δ) := by
  rintro (a | b) (a' | b') hab <;> simp [emb, Fin.ext_iff] at hab ⊢ <;> omega

def vA (m δ : ℕ) (a : Fin (m + 1)) : Fin (2 * m + δ + 1) → ℝ := vert (2 * m + δ) (emb m δ (Sum.inl a))

def vB (m δ : ℕ) (b : Fin (m + 1)) : Fin (2 * m + δ + 1) → ℝ := vert (2 * m + δ) (emb m δ (Sum.inr b))

def cA (m δ : ℕ) (a : Fin (m + 1)) : ℝ := 2 * (m : ℝ) + δ + 1 - 2 * (a : ℕ)

def cB (m δ : ℕ) (b : Fin (m + 1)) : ℝ := 2 * ((b : ℕ) : ℝ) + 1 + δ

theorem cA_pos (m δ : ℕ) (a : Fin (m + 1)) : 0 < cA m δ a := by
  have h1 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 a.2
  have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  unfold cA
  linarith

theorem cB_pos (m δ : ℕ) (b : Fin (m + 1)) : 0 < cB m δ b := by
  have h1 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  unfold cB
  linarith

theorem hvA (m δ : ℕ) (a : Fin (m + 1)) : hsum (2 * m + δ) (vA m δ a) = cA m δ a := by
  unfold vA cA
  rw [hsum_vert]
  simp [emb]

theorem hvB (m δ : ℕ) (b : Fin (m + 1)) : hsum (2 * m + δ) (vB m δ b) = -cB m δ b := by
  unfold vB cB
  rw [hsum_vert]
  simp [emb]
  ring

theorem elim_eq (m δ : ℕ) : Sum.elim (vA m δ) (vB m δ) = vert (2 * m + δ) ∘ emb m δ := by
  funext i
  rcases i with a | b <;> rfl

theorem elim_affineIndependent (m δ : ℕ) : AffineIndependent ℝ (Sum.elim (vA m δ) (vB m δ)) := by
  rw [elim_eq]
  exact (vert_affineIndependent _).comp_embedding ⟨emb m δ, emb_injective m δ⟩

/-- The section of the simplex on the vertices away from the middle. -/
def K (m δ : ℕ) : Set (Fin (2 * m + δ + 1) → ℝ) := Sec (vA m δ) (vB m δ) (hsum (2 * m + δ))

def Sq (m : ℕ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  stdSimplex ℝ (Fin (m + 1)) ×ˢ stdSimplex ℝ (Fin (m + 1))

theorem K_combEquiv (m δ : ℕ) : CombEquiv (K m δ) (Sq m) :=
  sec_combEquiv (cA_pos m δ) (cB_pos m δ) (hvA m δ) (hvB m δ) (elim_affineIndependent m δ)

theorem u_eq (m δ : ℕ) (a b : Fin (m + 1)) :
    (cB m δ b / (cA m δ a + cB m δ b)) • vA m δ a + (cA m δ a / (cA m δ a + cB m δ b)) • vB m δ b
      = pt (2 * m + δ) a (m - b) := by
  have hb : (b : ℕ) ≤ m := Nat.lt_succ_iff.1 b.2
  have ha : (a : ℕ) ≤ m := Nat.lt_succ_iff.1 a.2
  have hpa := cA_pos m δ a
  have hpb := cB_pos m δ b
  have h3 : cA m δ a + cB m δ b ≠ 0 := (add_pos hpa hpb).ne'
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, vB, vert, pt, emb, Sum.elim_inl,
    Sum.elim_inr]
  by_cases h1 : (k : ℕ) < (a : ℕ)
  · have h2 : (k : ℕ) < m + 1 + δ + (b : ℕ) := by omega
    rw [if_pos h1, if_pos h2, if_pos h1]
    field_simp
    ring
  · by_cases h2 : (k : ℕ) < m + 1 + δ + (b : ℕ)
    · have h2' : (k : ℕ) < 2 * m + δ + 1 - (m - (b : ℕ)) := by omega
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2']
      have hc : ((m - (b : ℕ) : ℕ) : ℝ) = (m : ℝ) - (b : ℕ) := Nat.cast_sub hb
      rw [hc]
      unfold cA cB at *
      push_cast
      have h4 : (2 : ℝ) * m + δ + 1 - a - (m - b) ≠ 0 := by
        have h1 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast ha
        have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
        have h5 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
        intro h
        linarith
      field_simp
      ring
    · have h2' : ¬ (k : ℕ) < 2 * m + δ + 1 - (m - (b : ℕ)) := by omega
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2']
      field_simp
      ring

/-- The points of the source other than the middle one. -/
def S0 (m δ : ℕ) : Set (Fin (2 * m + δ + 1) → ℝ) :=
  {x | ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ x = pt (2 * m + δ) i j}

theorem K_eq_hull (m δ : ℕ) : K m δ = convexHull ℝ (S0 m δ) := by
  unfold K
  rw [sec_eq_hull (cA_pos m δ) (cB_pos m δ) (hvA m δ) (hvB m δ)]
  congr 1
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, m - p.2, Nat.lt_succ_iff.1 p.1.2, Nat.sub_le _ _, u_eq m δ p.1 p.2⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    refine ⟨(⟨i, by omega⟩, ⟨m - j, by omega⟩),
      (u_eq m δ ⟨i, by omega⟩ ⟨m - j, by omega⟩).trans ?_⟩
    show pt (2 * m + δ) i (m - (m - j)) = pt (2 * m + δ) i j
    congr 1
    omega

theorem range_even (m : ℕ) : range (Sum.elim (vA m 0) (vB m 0)) = range (vert (2 * m)) := by
  rw [elim_eq]
  apply Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact ⟨emb m 0 i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ m
    · exact ⟨Sum.inl ⟨i, by omega⟩, rfl⟩
    · refine ⟨Sum.inr ⟨(i : ℕ) - m - 1, by have := i.2; omega⟩, ?_⟩
      show vert (2 * m) (emb m 0 _) = _
      congr 1
      apply Fin.ext
      simp [emb]
      omega

theorem P_even (m : ℕ) : P (2 * m) = K m 0 := by
  unfold P K Sec
  rw [range_even]
  congr 1
  ext x
  show _ ↔ hsum (2 * m) x = 0
  rw [hsum_apply]
  rfl

def zmid (m : ℕ) : Fin (2 * m + 1 + 2) := ⟨m + 1, by omega⟩

theorem range_odd (m : ℕ) :
    insert (vert (2 * m + 1) (zmid m)) (range (Sum.elim (vA m 1) (vB m 1)))
      = range (vert (2 * m + 1)) := by
  rw [elim_eq]
  apply Subset.antisymm
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨emb m 1 i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ m
    · exact mem_insert_of_mem _ ⟨Sum.inl ⟨i, by omega⟩, rfl⟩
    · by_cases hi' : (i : ℕ) = m + 1
      · have : i = zmid m := Fin.ext hi'
        rw [this]
        exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨Sum.inr ⟨(i : ℕ) - m - 2, by have := i.2; omega⟩, ?_⟩
        show vert (2 * m + 1) (emb m 1 _) = _
        congr 1
        apply Fin.ext
        simp [emb]
        omega

theorem apex_eq (m : ℕ) : pt (2 * m + 1) (m + 1) (m + 1) = vert (2 * m + 1) (zmid m) := by
  funext k
  unfold pt vert zmid
  by_cases h1 : (k : ℕ) < m + 1
  · simp [h1]
  · have h2 : ¬ (k : ℕ) < 2 * m + 1 + 1 - (m + 1) := by omega
    show (if (k : ℕ) < m + 1 then (-1 : ℝ) else if (k : ℕ) < 2 * m + 1 + 1 - (m + 1) then _ else 1)
      = if (k : ℕ) < m + 1 then (-1 : ℝ) else 1
    rw [if_neg h1, if_neg h2, if_neg h1]

theorem hsum_zmid (m : ℕ) : hsum (2 * m + 1) (vert (2 * m + 1) (zmid m)) = 0 := by
  rw [hsum_vert]
  simp [zmid]
  ring

theorem P_odd_eq (m : ℕ) :
    P (2 * m + 1) = convexHull ℝ (insert (vert (2 * m + 1) (zmid m))
      (range (Sum.elim (vA m 1) (vB m 1)))) ∩ {x | hsum (2 * m + 1) x = 0} := by
  rw [range_odd]
  unfold P
  congr 1
  ext x
  show _ ↔ hsum (2 * m + 1) x = 0
  rw [hsum_apply]
  rfl

theorem P_odd (m : ℕ) :
    P (2 * m + 1) = convexHull ℝ (insert (pt (2 * m + 1) (m + 1) (m + 1)) (K m 1)) := by
  rw [P_odd_eq, apex_eq]
  exact pyr _ (hsum_zmid m)

theorem K_face (m : ℕ) : IsFace (P (2 * m + 1)) (K m 1) := by
  rw [P_odd_eq]
  have hm1 : m + 1 < 2 * m + 1 + 1 := by omega
  have hm0 : m < 2 * m + 1 + 1 := by omega
  refine sec_face (vert (2 * m + 1) (zmid m))
    (LinearMap.proj ⟨m + 1, hm1⟩ - LinearMap.proj ⟨m, hm0⟩ :
      (Fin (2 * m + 1 + 1) → ℝ) →ₗ[ℝ] ℝ) ?_ ?_ ?_
  · simp [vert, zmid]
  · intro a
    have ha := a.2
    have h1 : ¬ m + 1 < (a : ℕ) := by omega
    have h2 : ¬ m < (a : ℕ) := by omega
    simp [vA, vert, emb, h1, h2]
  · intro b
    have h1 : m + 1 < m + 1 + 1 + (b : ℕ) := by omega
    have h2 : m < m + 1 + 1 + (b : ℕ) := by omega
    simp [vB, vert, emb, h1, h2]

theorem apex_notMem (m : ℕ) : pt (2 * m + 1) (m + 1) (m + 1) ∉ affineSpan ℝ (K m 1) := by
  rw [apex_eq]
  intro hmem
  have hK : K m 1 ⊆ (affineSpan ℝ (vert (2 * m + 1) '' (univ \ {zmid m})) : Set _) := by
    intro x hx
    have hx' : x ∈ convexHull ℝ (range (Sum.elim (vA m 1) (vB m 1))) := hx.1
    rw [elim_eq] at hx'
    refine affineSpan_mono ℝ ?_ (convexHull_subset_affineSpan _ hx')
    rintro _ ⟨i, rfl⟩
    refine ⟨emb m 1 i, ⟨mem_univ _, ?_⟩, rfl⟩
    intro hi
    have hi' : ((emb m 1 i : Fin (2 * m + 1 + 2)) : ℕ) = m + 1 := congrArg Fin.val hi
    rcases i with a | b
    · have := a.2
      simp [emb] at hi'
      omega
    · simp [emb] at hi'
      omega
  exact (vert_affineIndependent (2 * m + 1)).notMem_affineSpan_sdiff (zmid m) univ
    (affineSpan_le.2 hK hmem)

theorem base_eq (m : ℕ) : base m = K m 1 := (K_eq_hull m 1).symm

end Concrete

end MidwayAux

open MidwayAux in
theorem OMA.solution : type_of% @OMA.S_mo_378880_c2.main := by
  refine ⟨fun m => ?_, fun m => ⟨?_, ?_, ?_, ?_⟩, fun n => ?_⟩
  · rw [P_even]
    exact K_combEquiv m 0
  · rw [base_eq]
    exact P_odd m
  · rw [base_eq]
    exact K_face m
  · rw [base_eq]
    exact apex_notMem m
  · rw [base_eq, P_even]
    exact CombEquiv.trans (K_combEquiv m 1) (CombEquiv.symm (K_combEquiv m 0))
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [P_even, K_eq_hull]
      congr 1
      ext x
      constructor
      · rintro ⟨i, j, hi, hj, rfl⟩
        exact ⟨i, j, Or.inl ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨i, j, ⟨hi, hj⟩ | ⟨hi, hj⟩, rfl⟩
        · exact ⟨i, j, by omega, by omega, rfl⟩
        · omega
    · rw [P_odd, K_eq_hull, insert_eq, convexHull_convexHull_union_right]
      congr 1
      ext x
      constructor
      · rintro (hx | ⟨i, j, hi, hj, rfl⟩)
        · exact ⟨m + 1, m + 1, Or.inr ⟨by omega, by omega⟩, hx⟩
        · exact ⟨i, j, Or.inl ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨i, j, ⟨hi, hj⟩ | ⟨hi, hj⟩, rfl⟩
        · exact Or.inr ⟨i, j, by omega, by omega, rfl⟩
        · have hi' : i = m + 1 := by omega
          have hj' : j = m + 1 := by omega
          subst hi' hj'
          exact Or.inl rfl
