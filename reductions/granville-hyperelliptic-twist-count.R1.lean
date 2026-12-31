import OMAStatements.S_granville_hyperelliptic_twist_count
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Original problem: Andrew Granville, Conjecture 1(ii)
-- https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf
-- Source: https://arxiv.org/abs/2401.14514, Conjecture 5.1
-- The count omits zero ordinates and counts each signed d just once.
-- This reduction separates a sieve for small rational parameters,
-- a tail estimate and the arithmetic of the collision surface.
-- Paper argument, including the small-diagonal height estimate:
-- https://github.com/mjkang-estrella/open-math-agents/blob/28512c9bb8cdf64176fe298fc1b92b4cda577efe/research/gln-applications/Granville.md
-- The height input is the rational-point case of truncated Vojta,
-- via constantterm/gln or OpenAI. Granville's Section 7 supplies the
-- idea of studying repeated squareclasses on a double cover.
-- No unproved height estimate is asserted as a theorem in this file.

namespace OMA.R_granville_hyperelliptic_twist_count_R1
open Filter Topology Polynomial OMA.S_granville_hyperelliptic_twist_count
open scoped Classical

private theorem count_image (T U : Finset (ℤ × ℚ)) (m : ℕ)
    (h : ∀ p ∈ T, p ∉ U → (T.filter fun q => q.1 = p.1).card = m) :
    |(T.card : ℝ) - (T.image Prod.fst).card * (m : ℝ)| ≤
      (m+1 : ℝ) * (U.card : ℝ) := by
  let D := T.image Prod.fst
  have hs (F : Finset (ℤ × ℚ)) (hf : F ⊆ T) :
      ∑ d ∈ D, (((F.filter fun p => p.1 = d).card : ℕ) : ℝ) = F.card := by
    have e := Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=F) (t:=D)
      (fun p hp => Finset.mem_image_of_mem _ (hf hp))
    exact_mod_cast e.symm
  have per (d : ℤ) (hd : d ∈ D) :
      |((T.filter fun p => p.1 = d).card : ℝ) - m| ≤
        (m+1 : ℝ) * (((T ∩ U).filter fun p => p.1 = d).card : ℝ) := by
    by_cases ha : ∃ p ∈ T, p.1 = d ∧ p ∉ U
    · obtain ⟨p,hp,rfl,hu⟩ := ha
      rw [h p hp hu,sub_self,abs_zero]
      positivity
    have he : ((T ∩ U).filter fun p => p.1 = d) = (T.filter fun p => p.1 = d) := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_inter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a =>
        ⟨⟨a.1,Classical.byContradiction fun hn => ha ⟨p,a.1,a.2,hn⟩⟩,a.2⟩⟩
    rw [he]
    obtain ⟨p,hp,he'⟩ := Finset.mem_image.mp hd
    have one : (1:ℝ) ≤ (T.filter fun p => p.1 = d).card := by
      exact_mod_cast (show 1 ≤ (T.filter fun p => p.1 = d).card from
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,he'⟩⟩)
    have hm : (0:ℝ) ≤ m := by positivity
    apply abs_le.mpr
    constructor <;> nlinarith
  have hd : (D.card : ℝ) * m = ∑ _d ∈ D, (m : ℝ) := by simp
  change |(T.card:ℝ) - (D.card:ℝ) * m| ≤ _
  rw [hd,← hs T (by exact Finset.Subset.refl _),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum per).trans ?_)
  rw [← Finset.mul_sum,hs _ Finset.inter_subset_left]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (by positivity)

private theorem control {m c ε u v t Y : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hY : 0 < Y) (ht : 0 ≤ t)
    (hv : |v - c*Y| ≤ ε*m/(4*m+8)*Y)
    (ht' : t ≤ ε*m/(4*m+8)*Y)
    (hu : |v+t-u*m| ≤ (m+1) * (2 * (ε*m/(4*m+8)*Y))) :
    dist (u/Y) (c/m) < ε := by
  rw [Real.dist_eq, div_sub_div _ _ hY.ne' hm.ne', abs_div, abs_of_pos (mul_pos hY hm),
    div_lt_iff₀ (mul_pos hY hm)]
  let w := ε*m/(4*m+8)*Y
  have hw : 0 < w := by unfold w; positivity
  have e : (4*m+8)*w = ε*(Y*m) := by
    unfold w
    field_simp
  change |v-c*Y| ≤ w at hv
  change t ≤ w at ht'
  change |v+t-u*m| ≤ (m+1)*(2*w) at hu
  rw [← e,abs_lt]
  obtain ⟨a,b⟩ := abs_le.mp hu
  obtain ⟨i,j⟩ := abs_le.mp hv
  constructor <;> linarith [mul_pos hm hw]

private theorem short_box {C δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, 0 < Y ∧ 1 ≤ Y ^ ((3:ℝ)/4) ∧ C*Y^((3:ℝ)/4) ≤ δ*Y := by
  have hx : Tendsto (fun Y : ℝ => C * Y ^ (-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul C
  filter_upwards [eventually_ge_atTop (1:ℝ),hx.eventually (gt_mem_nhds hδ)] with Y hY hon
  have hy : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  refine ⟨hy,Real.one_le_rpow hY (by norm_num),?_⟩
  have h : C * Y ^ (-(1/4:ℝ)) < δ := hon
  rw [show (3:ℝ)/4 = -(1/4:ℝ)+1 by norm_num,Real.rpow_add hy, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.le hy.le

private theorem fibre_count {F : Finset (ℤ × ℚ)} {d : ℤ} {P : ℚ → Prop}
    (h : ∀ x, (d,x) ∈ F ↔ P x) :
    (F.filter fun p => p.1 = d).card = {x : ℚ | P x}.ncard := by
  let V := F.filter fun p => p.1 = d
  have he : (↑(V.image Prod.snd) : Set ℚ) = {x | P x} := by
    ext x
    change x ∈ V.image Prod.snd ↔ P x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨e,y⟩,hm,rfl⟩
      obtain ⟨hf,rfl⟩ := Finset.mem_filter.mp hm
      exact (h _).mp hf
    · intro hx
      exact ⟨(d,x),Finset.mem_filter.mpr ⟨(h x).mpr hx,rfl⟩,rfl⟩
  rw [← he,Set.ncard_coe_finset]
  apply (Finset.card_image_iff.mpr ?_).symm
  intro a ha b hb hab
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

/-- Positive main term when counting parameters rather than twists.
The box has height Y^(3/4), where Y is the scale of the answer. -/
def H1 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ f : ℤ[X], (f.natDegree = 2*g+1 ∨ f.natDegree = 2*g+2) →
    (f.map (Int.castRingHom ℂ)).Separable → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop,
      let Y := B ^ (1 / ((g:ℝ)+1) : ℝ)
      ∃ S : Finset (ℤ × ℚ),
        (∀ p, p ∈ S ↔ p.1 ≠ 0 ∧ ((|p.1|:ℤ):ℝ) ≤ B ∧ Squarefree p.1 ∧
          (∃ y : ℚ, y ≠ 0 ∧ (p.1:ℚ)*y^2 = aeval p.2 f) ∧
          (max p.2.num.natAbs p.2.den : ℕ) ≤ Y ^ ((3:ℝ)/4)) ∧
        |(S.card:ℝ) - c*Y| ≤ ε*Y

/-- The complementary incidence count is of lower order, including
all abscissas of height beyond the box. -/
def H2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ f : ℤ[X], (f.natDegree = 2*g+1 ∨ f.natDegree = 2*g+2) →
    (f.map (Int.castRingHom ℂ)).Separable →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop,
      let Y := B ^ (1 / ((g:ℝ)+1) : ℝ)
      ∃ S : Finset (ℤ × ℚ),
        (∀ p, p ∈ S ↔ p.1 ≠ 0 ∧ ((|p.1|:ℤ):ℝ) ≤ B ∧ Squarefree p.1 ∧
          (∃ y : ℚ, y ≠ 0 ∧ (p.1:ℚ)*y^2 = aeval p.2 f) ∧
          Y ^ ((3:ℝ)/4) < (max p.2.num.natAbs p.2.den : ℕ)) ∧
        (S.card:ℝ) ≤ ε*Y

/-- Outside O_f(R) exceptional incidences of height at most R, the
entire fibre of rational abscissas has size m. Here m is predicted by
the rational symmetries preserving the squareclass of the binary form. -/
def H3 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ f : ℤ[X], (f.natDegree = 2*g+1 ∨ f.natDegree = 2*g+2) →
    (f.map (Int.castRingHom ℂ)).Separable →
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ E : Finset (ℤ × ℚ), (E.card:ℝ) ≤ C*R ∧
      ∀ d : ℤ, d ≠ 0 → Squarefree d → ∀ x : ℚ,
        (max x.num.natAbs x.den : ℕ) ≤ R →
        (∃ y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = aeval x f) → (d,x) ∉ E →
        {z : ℚ | ∃ y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = aeval z f}.ncard = m


theorem main : H1 → H2 → H3 → type_of% @OMA.S_granville_hyperelliptic_twist_count.main := by
  intro small large collision g hg f hf hsep
  obtain ⟨c,hc,hbox⟩ := small g hg f hf hsep
  obtain ⟨m,hm,C,_,hbad⟩ := collision g hg f hf hsep
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨c/m,div_pos hc hm',Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let δ := ε*m/(4*m+8:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hY := tendsto_rpow_atTop (show (0:ℝ) < 1 / ((g:ℝ)+1) by positivity)
  filter_upwards [hbox δ hd,large g hg f hf hsep δ hd,
    hY.eventually (short_box (C:=C) hd)] with B hs ht hscale
  let Y := B ^ (1 / ((g:ℝ)+1) : ℝ)
  let R := Y ^ ((3:ℝ)/4)
  have hYR : 0 < Y ∧ 1 ≤ R ∧ C*R ≤ δ*Y := hscale
  obtain ⟨S,hS,bs⟩ := hs
  obtain ⟨T,hT,bt⟩ := ht
  obtain ⟨E,be,ex⟩ := hbad R hYR.2.1
  let F := S ∪ T
  have hF (p : ℤ × ℚ) : p ∈ F ↔ p.1 ≠ 0 ∧ ((|p.1|:ℤ):ℝ) ≤ B ∧ Squarefree p.1 ∧
      (∃ y : ℚ, y ≠ 0 ∧ (p.1:ℚ)*y^2 = aeval p.2 f) := by
    rw [show F = S ∪ T by rfl, Finset.mem_union,hS,hT]
    exact ⟨fun h => h.elim (fun u => ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩)
      (fun u => ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩),fun h =>
      (le_or_gt ((max p.2.num.natAbs p.2.den : ℕ):ℝ) R).imp
        (fun le => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,le⟩)
        (fun gt => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,gt⟩)⟩
  have hcard : F.card = S.card + T.card := by
    apply Finset.card_union_of_disjoint
    refine Finset.disjoint_left.mpr ?_
    intro p a b
    exact (not_lt.mpr ((hS p).mp a).2.2.2.2) ((hT p).mp b).2.2.2.2
  have count : N f B = (F.image Prod.fst).card := by
    unfold N
    rw [← Set.ncard_coe_finset]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hd,hb,hq,x,y,hy,he⟩
      exact ⟨(d,x),(hF _).mpr ⟨hd,hb,hq,y,hy,he⟩,rfl⟩
    · rintro ⟨⟨e,x⟩,hp,rfl⟩
      obtain ⟨he,hb,hq,y,hy,heq⟩ := (hF _).mp hp
      exact ⟨he,hb,hq,x,y,hy,heq⟩
  have bound := count_image F (E ∪ T) m (by
    rintro ⟨d,x⟩ hp hn
    have hlow : (d,x) ∈ S :=
      (Finset.mem_union.mp hp).resolve_right fun ht => hn (Finset.mem_union_right _ ht)
    obtain ⟨hd0,hb,hq,hy,hx⟩ := (hS _).mp hlow
    have hne : (d,x) ∉ E := fun he => hn (Finset.mem_union_left _ he)
    refine (fibre_count (P:=fun z => ∃ y : ℚ, y ≠ 0 ∧ (d:ℚ)*y^2 = aeval z f) ?_).trans
      (ex d hd0 hq x hx hy hne)
    intro z
    rw [hF]
    exact ⟨fun a => a.2.2.2,fun a => ⟨hd0,hb,hq,a⟩⟩)
  have hu : ((E ∪ T).card:ℝ) ≤ 2*(δ*Y) := calc
    _ ≤ (E.card:ℝ) + T.card := by exact_mod_cast Finset.card_union_le E T
    _ ≤ δ*Y + δ*Y := add_le_add (be.trans hYR.2.2) bt
    _ = _ := (two_mul _).symm
  rw [hcard,Nat.cast_add,← count] at bound
  exact control hm' hε hYR.1 (Nat.cast_nonneg T.card) bs bt
    (bound.trans <| mul_le_mul_of_nonneg_left hu (by positivity))

end OMA.R_granville_hyperelliptic_twist_count_R1
