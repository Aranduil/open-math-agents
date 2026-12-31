import OMAReductions.R_granville_hyperelliptic_twist_count_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://arxiv.org/abs/2401.14514, Conjecture 5.1
-- Granville, Rational and integral points on quadratic twists, Conjecture 1(ii).
-- Sections 3-4 of the argument at
-- https://github.com/mjkang-estrella/open-math-agents/blob/28512c9bb8cdf64176fe298fc1b92b4cda577efe/research/gln-applications/Granville.md
-- Use the height range [M,2M) and set Y=B^(1/(g+1)).
-- H1 is the geometric input and H2 clears denominators. Together
-- they give O(Y^(7/8) 2^(-5j/6)) on M=2^j Y^(3/4).
-- Sum the geometric series, including the argument that no points
-- remain on sufficiently distant ranges.

namespace OMA.R_granville_hyperelliptic_twist_count_R1_H2_R1
open Filter Topology Polynomial
open scoped Classical

private theorem shell_exponents {g : ℕ} (hg : 2 ≤ g) {B : ℝ} (hB : 1 ≤ B)
    (j : ℕ) :
    let Y := B ^ (1 / ((g:ℝ)+1) : ℝ)
    let M := Y^((3:ℝ)/4) * (2:ℝ)^j
    Real.sqrt B * M^(g+1) * M^((1:ℝ)/6) ≤
      Y^((7:ℝ)/8) * ((2:ℝ)^(-(5/6):ℝ))^j * M^(2*g) := by
  let Y := B ^ (1 / ((g:ℝ)+1) : ℝ)
  let M := Y^((3:ℝ)/4) * (2:ℝ)^j
  let t := (7/6:ℝ) - g
  have hp : 0 < B := zero_lt_one.trans_le hB
  have hy : 1 ≤ Y := Real.one_le_rpow hB (by positivity)
  have hy' : 0 < Y := zero_lt_one.trans_le hy
  have hm : 0 < M := by unfold M; positivity
  have ha : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hr : Real.sqrt B = Y ^ (((g:ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow]
    unfold Y
    rw [← Real.rpow_mul hp.le]
    congr 1
    field_simp
  have he : M^(g+1) * M^((1:ℝ)/6) = M ^ t * M^(2*g) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hm,← Real.rpow_natCast,← Real.rpow_add hm]
    congr 1
    push_cast
    unfold t
    ring
  have hb : Y^(((g:ℝ)+1)/2) * M ^ t ≤ Y^((7:ℝ)/8) * ((2:ℝ)^(-(5/6):ℝ))^j := by
    unfold M
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hy'.le,
      ← mul_assoc,← Real.rpow_add hy', ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (j : ℝ) t,Real.rpow_mul_natCast (by norm_num)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply Real.rpow_le_rpow_of_exponent_le hy
      unfold t
      linarith
    · apply pow_le_pow_left₀ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold t
      linarith
  change Real.sqrt B * M^(g+1) * M^((1:ℝ)/6) ≤ _
  rw [mul_assoc,he,hr,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- Finite sets with a geometric cardinality bound vanish after a finite index.
This also bounds the union without assuming disjointness. -/
private theorem finite_union {α : Type} (P : α → Prop) (S : ℕ → Finset α)
    {D r : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ r) (hr1 : r < 1)
    (size : ∀ i, ((S i).card : ℝ) ≤ D * r^i)
    (cover : ∀ a, P a → ∃ i, a ∈ S i) :
    ∃ T : Finset α, (∀ p, p ∈ T ↔ P p) ∧ (T.card:ℝ) ≤ D / (1-r) := by
  have hl : Tendsto (fun i : ℕ => D*r^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul D
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds zero_lt_one))
  let A := (Finset.range J).biUnion S
  refine ⟨A.filter P,fun a => ?_,?_⟩
  · rw [Finset.mem_filter]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨j,hj⟩ := cover a h
    have hj' : j < J := by
      by_contra! ge
      have hm : (1:ℝ) ≤ (S j).card :=
        by exact_mod_cast (show 1 ≤ (S j).card from Finset.card_pos.mpr ⟨a,hj⟩)
      exact not_le.mpr (hJ j ge) (hm.trans (size j))
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj',hj⟩
  · calc
      _ ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ ∑ j ∈ Finset.range J, ((S j).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s:=Finset.range J) (t:=S))
      _ ≤ ∑ j ∈ Finset.range J, D * r^j := Finset.sum_le_sum fun j _ => size j
      _ ≤ _ := by
        rw [← Finset.mul_sum,le_div_iff₀ (sub_pos.mpr hr1),mul_assoc,geom_sum_mul_neg]
        nlinarith [mul_nonneg hd (pow_nonneg hr J)]

private theorem eventual_saving {C ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, C*Y^((7:ℝ)/8) ≤ ε*Y := by
  have ht : Tendsto (fun Y : ℝ => C * Y ^ (-(1/8:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).const_mul C
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds he)] with Y hy h
  rw [show (7:ℝ)/8 = -(1/8:ℝ)+1 by norm_num, Real.rpow_add hy, Real.rpow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) hy.le

/-- Distribution of radicals on a dyadic box. This is the rational
case of the small-diagonal estimate with eta = 1/6. -/
def H1 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ f : ℤ[X], (f.natDegree = 2*g+1 ∨ f.natDegree = 2*g+2) →
    (f.map (Int.castRingHom ℂ)).Separable →
    ∃ C : ℝ, 0 < C ∧ ∀ M R : ℝ, 1 ≤ M → 0 < R →
      ∃ S : Finset ℚ, (S.card : ℝ) * M^(2*g) ≤ C * R * M^((1:ℝ)/6) ∧
      ∀ x : ℚ, M ≤ ((max x.num.natAbs x.den : ℕ):ℝ) →
        ((max x.num.natAbs x.den : ℕ):ℝ) < 2*M →
        ∀ z : ℤ, z ≠ 0 →
          (z : ℚ) = (x.den:ℚ)^(2*g+2) * aeval x f →
          ((∏ p ∈ z.natAbs.primeFactors, p : ℕ) : ℝ) ≤ R → x ∈ S

/-- Clearing denominators and extracting the unique signed squarefree part.
An abscissa contributes to at most one squarefree twist. -/
def H2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ f : ℤ[X], (f.natDegree = 2*g+1 ∨ f.natDegree = 2*g+2) →
    ∃ K : ℝ, 0 < K ∧ ∀ B M : ℝ, 1 ≤ B → 1 ≤ M →
      ∃ T : Finset (ℤ × ℚ),
        (∀ p, p ∈ T ↔ p.1 ≠ 0 ∧ ((|p.1| : ℤ):ℝ) ≤ B ∧ Squarefree p.1 ∧
          (∃ y : ℚ, y ≠ 0 ∧ (p.1:ℚ)*y^2 = aeval p.2 f) ∧
          M ≤ ((max p.2.num.natAbs p.2.den : ℕ):ℝ) ∧
          ((max p.2.num.natAbs p.2.den : ℕ):ℝ) < 2*M) ∧
        Set.InjOn Prod.snd (↑T : Set (ℤ × ℚ)) ∧
        ∀ p ∈ T, ∃ z : ℤ, z ≠ 0 ∧
          (z : ℚ) = (p.2.den:ℚ)^(2*g+2) * aeval p.2 f ∧
          ((∏ l ∈ z.natAbs.primeFactors, l : ℕ):ℝ) ≤ K * Real.sqrt B * M^(g+1)

theorem main : H1 → H2 → OMA.R_granville_hyperelliptic_twist_count_R1.H2 := by
  intro hdist hclear g hg f hf hs ε he
  obtain ⟨C,hc,hd⟩ := hdist g hg f hf hs
  obtain ⟨K,hk,hk'⟩ := hclear g hg f hf
  let r := (2:ℝ) ^ (-(5/6):ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hlim : Tendsto (fun B : ℝ => B^(1/((g:ℝ)+1) : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlim.eventually
      (eventual_saving (C := C*K/(1-r)) he)] with B hb hcut
  let Y := B^(1/((g:ℝ)+1) : ℝ)
  have hy : 1 ≤ Y := Real.one_le_rpow hb (by positivity)
  have hy' : 0 < Y := zero_lt_one.trans_le hy
  let L := Y^((3:ℝ)/4)
  have hl : 1 ≤ L := Real.one_le_rpow hy (by norm_num)
  have hl' : 0 < L := zero_lt_one.trans_le hl
  let M := fun j : ℕ => L * (2:ℝ)^j
  have hm (j : ℕ) : 1 ≤ M j :=
    one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  let P := fun p : ℤ × ℚ => p.1 ≠ 0 ∧ ((|p.1|:ℤ):ℝ) ≤ B ∧ Squarefree p.1 ∧
    (∃ y : ℚ, y ≠ 0 ∧ (p.1:ℚ)*y^2 = aeval p.2 f) ∧
    L < (max p.2.num.natAbs p.2.den : ℕ)
  choose T hT hi hz using fun j => hk' B (M j) hb (hm j)
  have hsize (j : ℕ) :
      ((T j).card : ℝ) ≤ C*K*Y^((7:ℝ)/8)*r^j := by
    have hb' : 0 < B := zero_lt_one.trans_le hb
    have hm' : 0 < M j := zero_lt_one.trans_le (hm j)
    obtain ⟨S,hS,hA⟩ := hd (M j) (K * Real.sqrt B * M j^(g+1)) (hm j) (by positivity)
    have hproj : (T j).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ (hi j)
      intro p hp
      obtain ⟨_,_,_,_,hx,hyx⟩ := (hT j p).1 hp
      obtain ⟨z,hz0,hze,hzr⟩ := hz j p hp
      exact hA p.2 hx hyx z hz0 hze hzr
    apply le_of_mul_le_mul_right _ (show 0 < M j^(2*g) by positivity)
    calc
      _ ≤ (S.card:ℝ) * M j^(2*g) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hproj) (by positivity)
      _ ≤ _ := hS
      _ = C*K * (Real.sqrt B * M j^(g+1) * M j^((1:ℝ)/6)) := by ring
      _ ≤ C*K * (Y^((7:ℝ)/8)*r^j * M j^(2*g)) :=
        mul_le_mul_of_nonneg_left (shell_exponents hg hb j) (by positivity)
      _ = _ := by ring
  have hcover (p : ℤ × ℚ) (hp : P p) : ∃ j, p ∈ T j := by
    obtain ⟨hd0,hb0,hsq,hsol,hx⟩ := hp
    let X : ℝ := (max p.2.num.natAbs p.2.den : ℕ)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
      (show 1 ≤ X/L from (one_le_div hl').mpr hx.le) (by norm_num : (1:ℝ) < 2)
    refine ⟨j,(hT j p).2 ⟨hd0,hb0,hsq,hsol,?_,?_⟩⟩
    · change L * 2^j ≤ X
      rw [mul_comm]
      exact (le_div_iff₀ hl').mp hj
    · change X < 2*(L*2^j)
      rw [show 2*(L*2^j) = 2^(j+1)*L by rw [pow_succ]; ring]
      exact (div_lt_iff₀ hl').mp hj'
  obtain ⟨S,hmem,hcard⟩ := finite_union P T (by positivity) hr.le hr1 hsize hcover
  refine ⟨S,hmem,hcard.trans ?_⟩
  rw [mul_div_right_comm]
  exact hcut


end OMA.R_granville_hyperelliptic_twist_count_R1_H2_R1
