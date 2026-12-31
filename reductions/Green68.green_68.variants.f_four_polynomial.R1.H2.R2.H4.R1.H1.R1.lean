import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1

-- Credit: @eetswa7
-- Convex dual reduction of the fractional band selection problem:
-- replace the existential weight selection by a universal scalar threshold
-- inequality for weighted hyperplane deficits. The other two hypotheses
-- are general finite-dimensional optimization statements with no geometry.
/-! Credit @eetswa7; sparse weighted-test estimate for the future H4
convex stop-loss bound. Independent elementary Cauchy-Schwarz estimate. -/
namespace Green68SparseWeightedTest
open Finset
open scoped Classical

theorem support_cube_fourth {α:Type*} (A:Finset α) (g:α→ℝ) :
    (∑ x∈A,g x^3)^4 ≤ ((A.filter fun x=>g x≠0).card:ℝ)*(∑ x∈A,g x^4)^3 := by
  classical
  let S:=A.filter fun x=>g x≠0
  have he3 : (∑ x∈S,g x^3)=∑ x∈A,g x^3 := by
    apply sum_subset (filter_subset _ _)
    intro x hx hxs
    have hz:g x=0 := by by_contra! h; exact hxs (mem_filter.mpr ⟨hx,h⟩)
    simp [hz]
  have he4 : (∑ x∈S,g x^4)=∑ x∈A,g x^4 := by
    apply sum_subset (filter_subset _ _)
    intro x hx hxs
    have hz:g x=0 := by by_contra! h; exact hxs (mem_filter.mpr ⟨hx,h⟩)
    simp [hz]
  change (∑ x∈A,g x^3)^4 ≤ (S.card:ℝ)*(∑ x∈A,g x^4)^3
  rw [←he3,←he4]
  let U:=∑ x∈S,g x^4
  let V:=∑ x∈S,g x^2
  have h1 : (∑ x∈S,g x^3)^2 ≤ U*V := by
    have hh:=sum_mul_sq_le_sq_mul_sq S (fun x=>g x^2) g
    simpa [U,V,←pow_mul,show (2*2:ℕ)=4 by decide,←pow_succ] using hh
  have h2 : V^2 ≤ U*(S.card:ℝ) := by
    have hh:=sum_mul_sq_le_sq_mul_sq S (fun x=>g x^2) (fun _=> (1:ℝ))
    simpa [U,V,←pow_mul,show (2*2:ℕ)=4 by decide] using hh
  have hU : 0≤U := by dsimp [U]; positivity
  calc
    _ = ((∑ x∈S,g x^3)^2)^2 := by ring
    _ ≤ (U*V)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = U^2*V^2 := by ring
    _ ≤ U^2*(U*(S.card:ℝ)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by change U^2*(U*(S.card:ℝ)) = _; ring

/-- For nonnegative test g, sparse support makes the stop-loss inequality
automatic at every threshold ell≤sum g³. -/
theorem sparse_stoploss {α β:Type*} (R:Finset α) (A:Finset β)
    (a:α→ℝ) (g:β→ℝ) (μ q ell:ℝ)
    (hμ:0≤μ) (hq:0≤q) (hell:ell≤∑ x∈A,g x^3)
    (hg:∀ x∈A,0≤g x)
    (hsparse:((A.filter fun x=>g x≠0).card:ℝ)*μ^2≤q) :
    (max 0 (μ*ell-∑ h∈R,max 0 (ell-a h)))^4 ≤
      q*μ^2*(∑ x∈A,g x^4)^3 := by
  classical
  let Q:=∑ x∈A,g x^3
  let F:=∑ x∈A,g x^4
  have hQ : 0≤Q := sum_nonneg (fun x hx=>pow_nonneg (hg x hx) _)
  have hs : max 0 (μ*ell-∑ h∈R,max 0 (ell-a h)) ≤ μ*Q := by
    apply max_le (mul_nonneg hμ hQ)
    have hn : 0≤∑ h∈R,max 0 (ell-a h) := sum_nonneg (fun _ _=>le_max_left _ _)
    have hm:=mul_le_mul_of_nonneg_left hell hμ
    linarith
  have hF : 0≤F := by dsimp [F]; positivity
  have hc : Q^4 ≤ ((A.filter fun x=>g x≠0).card:ℝ)*F^3 := support_cube_fourth A g
  calc
    _ ≤ (μ*Q)^4 := pow_le_pow_left₀ (le_max_left _ _) hs _
    _ = μ^4*Q^4 := by ring
    _ ≤ μ^4*(((A.filter fun x=>g x≠0).card:ℝ)*F^3) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = μ^2*F^3*(((A.filter fun x=>g x≠0).card:ℝ)*μ^2) := by ring
    _ ≤ μ^2*F^3*q := mul_le_mul_of_nonneg_left hsparse (by positivity)
    _ = _ := by ring
end Green68SparseWeightedTest

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1
open Finset
open scoped Classical

/-- Weighted hyperplane-deficit stop-loss estimate. For any nonnegative
test function g (cubed in the deficit), the lower weighted quantile is
tested by every scalar threshold. The fourth-power formulation avoids
fractional exponents and keeps the same mass and asymptotic loss. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      let μ := (P : ℝ)/(96*(t : ℝ)^2)
      ∀ g : (Fin 4 → ZMod p) → ℝ, (∀ x ∈ A, 0 ≤ g x) →
        (p:ℝ)^8 < ((A.filter fun x=>g x≠0).card:ℝ)*μ^2 → ∀ ell : ℝ,
        0 ≤ ell → ell ≤ (∑ x∈A,(g x)^3) →
        (max 0 (μ*ell - ∑ h ∈ R t, max 0 (ell - ∑ x ∈ A, (g x)^3*(I h x : ℝ))))^(4*j) ≤
          ((L : ℝ)*(p : ℝ)^8*μ^2)^j*(p : ℝ)*(∑ x ∈ A, (g x)^4)^(3*j)

/-- Finite threshold attainment. Assign weight one below a threshold,
zero above it, and an appropriate fractional total among ties. -/
def H2 : Prop :=
  ∀ {α : Type} (R : Finset α) (a : α → ℝ) (μ : ℝ),
    0 ≤ μ → μ ≤ (R.card : ℝ) →
    ∃ v : α → ℝ, (∀ h ∈ R, 0 ≤ v h ∧ v h ≤ 1) ∧ (∑ h ∈ R, v h) = μ ∧
      ∃ ell : ℝ, (∑ h ∈ R, v h*a h) = μ*ell - ∑ h ∈ R, max 0 (ell-a h)

/-- Finite box minimization: minimize the sum of fourth powers of
positive scores at fixed mass and take the first-order inequality.
The statement needs neither probability nor finite-field geometry. -/
def H3 : Prop :=
  ∀ {α β : Type} (R : Finset α) (A : Finset β) (c : α → β → ℝ) (μ : ℝ),
    0 ≤ μ → μ ≤ (R.card : ℝ) →
    ∃ w : α → ℝ, (∀ h ∈ R, 0 ≤ w h ∧ w h ≤ 1) ∧ (∑ h ∈ R, w h) = μ ∧
      ∀ v : α → ℝ, (∀ h ∈ R, 0 ≤ v h ∧ v h ≤ 1) → (∑ h ∈ R, v h) = μ →
        (∑ x ∈ A, (max 0 (∑ h ∈ R, w h*c h x))^4) ≤
          ∑ h ∈ R, v h*(∑ x ∈ A, (max 0 (∑ k ∈ R, w k*c k x))^3*c h x)

/-- Only thresholds between zero and the common score upper bound matter. -/
theorem stoploss_clip {α : Type} (R : Finset α) (a : α → ℝ) (μ q ell : ℝ)
    (hμ : 0 ≤ μ) (hm : μ ≤ (R.card:ℝ)) (hq : 0 ≤ q)
    (ha : ∀ h ∈ R, a h ≤ q) :
    max 0 (μ*ell-∑ h∈R,max 0 (ell-a h)) ≤
      max 0 (μ*(min (max 0 ell) q)-∑ h∈R,max 0 (min (max 0 ell) q-a h)) := by
  classical
  by_cases hell : ell<0
  · have hn : μ*ell-∑ h∈R,max 0 (ell-a h) ≤ 0 := by
      have hs : 0 ≤ ∑ h∈R,max 0 (ell-a h) := sum_nonneg (fun _ _=>le_max_left _ _)
      have hl := mul_nonpos_of_nonneg_of_nonpos hμ hell.le
      linarith
    rw [max_eq_left hn]
    exact le_max_left _ _
  · have hl0 : 0 ≤ ell := le_of_not_gt hell
    rw [max_eq_right hl0]
    by_cases hle : ell≤q
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle)]
      have hs (z:ℝ) (hz:q≤z) : ∑ h∈R,max 0 (z-a h) =
          (R.card:ℝ)*z-∑ h∈R,a h := by
        calc
          _ = (∑ h∈R,(z-a h)) := by
            apply sum_congr rfl
            intro h hh
            exact max_eq_right (sub_nonneg.mpr ((ha h hh).trans hz))
          _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      rw [hs ell (le_of_not_ge hle),hs q (le_refl _)]
      apply max_le_max_left
      have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (sub_nonneg.mpr (le_of_not_ge hle))
      nlinarith

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1.H1 := by
  classical
  intro hgeom hquant hmin j hj
  obtain ⟨L,hL,hL'⟩ := hgeom j hj
  refine ⟨L,hL,?_⟩
  intro p hp A hcap hn
  dsimp only
  intro t ht hmax ht1 ht2
  let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
    (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
  let D := fun h => ∑ x ∈ A, I h x
  let P := (p : ℤ)^3 * (A.card : ℤ)^2
  let R := (univ : Finset ((Fin 4 → ZMod p) × ZMod p)).filter fun h => t ≤ D h ∧ D h < 2*t
  let μ := (P : ℝ)/(96*(t : ℝ)^2)
  have ht0 : 0 < (t : ℝ) := by have ht1' : 1≤t := ht.1; exact_mod_cast (show 0<t by omega)
  have hden : 0 < (96:ℝ)*(t:ℝ)^2 := by positivity
  have hP : 0 ≤ (P : ℝ) := by dsimp [P]; push_cast; positivity
  have hμ : 0 ≤ μ := div_nonneg hP hden.le
  have hgood : P ≤ 64*(R.card:ℤ)*t^2 := ht.2.2
  have hgood' : (P:ℝ) ≤ 64*(R.card:ℝ)*(t:ℝ)^2 := by exact_mod_cast hgood
  have hμle : μ ≤ (R.card : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    calc
      (P:ℝ) ≤ 64*(R.card:ℝ)*(t:ℝ)^2 := hgood'
      _ ≤ 96*(R.card:ℝ)*(t:ℝ)^2 := by gcongr <;> norm_num
      _ = (R.card:ℝ)*(96*(t:ℝ)^2) := by ring
  obtain ⟨w,hw,hm,ho⟩ := hmin R A (fun h x => (I h x : ℝ)) μ hμ hμle
  let g := fun x => max 0 (∑ h ∈ R, w h*(I h x:ℝ))
  let a := fun h => ∑ x ∈ A, (g x)^3*(I h x:ℝ)
  let F := ∑ x ∈ A, (g x)^4
  have hg : ∀ x ∈ A, 0 ≤ g x := fun _ _=>le_max_left _ _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨v,hv,hvm,ell,hell⟩ := hquant R a μ hμ hμle
  have ho' : F ≤ ∑ h ∈ R, v h*a h := ho v hv hvm
  let q := ∑ x∈A,(g x)^3
  let l := min (max 0 ell) q
  have hq : 0 ≤ q := by dsimp [q]; exact sum_nonneg (fun x hx=>pow_nonneg (hg x hx) _)
  have hl0 : 0 ≤ l := le_min (le_max_left _ _) hq
  have hlq : l ≤ q := min_le_right _ _
  have hIupper (h) (x) : (I h x:ℝ) ≤ 1 := by
    dsimp [I]
    split <;> push_cast <;> linarith [show (0:ℝ) ≤ p by positivity]
  have ha : ∀ h∈R,a h≤q := by
    intro h hh
    apply sum_le_sum
    intro x hx
    simpa using mul_le_mul_of_nonneg_left (hIupper h x) (pow_nonneg (hg x hx) 3)
  have hgeom' : (max 0 (μ*l-∑ h∈R,max 0 (l-a h)))^(4*j) ≤
      ((L:ℝ)*(p:ℝ)^8*μ^2)^j*(p:ℝ)*F^(3*j) := by
    by_cases hdense : (p:ℝ)^8 < ((A.filter fun x=>g x≠0).card:ℝ)*μ^2
    · exact hL' p A hcap hn t ht hmax ht1 ht2 g hg hdense l hl0 hlq
    · have hs := Green68SparseWeightedTest.sparse_stoploss R A a g μ ((p:ℝ)^8) l
        hμ (by positivity) hlq hg (le_of_not_gt hdense)
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (max 0 (μ*l-∑ h∈R,max 0 (l-a h)))^4) hs j
      have hL1 : 1≤(L:ℝ) := by exact_mod_cast hL
      have hp1 : 1≤(p:ℝ) := by exact_mod_cast hp.out.one_le
      have hbase : (p:ℝ)^8*μ^2 ≤ (L:ℝ)*(p:ℝ)^8*μ^2 := by
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL1 (show 0≤(p:ℝ)^8 by positivity)) (sq_nonneg μ)
      calc
        _ ≤ ((p:ℝ)^8*μ^2*F^3)^j := by simpa only [←pow_mul] using hh
        _ = ((p:ℝ)^8*μ^2)^j*F^(3*j) := by rw [mul_pow,←pow_mul]
        _ ≤ ((L:ℝ)*(p:ℝ)^8*μ^2)^j*F^(3*j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase j) (by positivity)
        _ ≤ ((L:ℝ)*(p:ℝ)^8*μ^2)^j*(p:ℝ)*F^(3*j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa using mul_le_mul_of_nonneg_left hp1 (show 0≤((L:ℝ)*(p:ℝ)^8*μ^2)^j by positivity)
  have hscore : F ≤ max 0 (μ*l-∑ h∈R,max 0 (l-a h)) :=
    ((ho'.trans_eq hell).trans (le_max_right _ _)).trans (stoploss_clip R a μ q ell hμ hμle hq ha)
  have hpow := (pow_le_pow_left₀ hF hscore (4*j)).trans hgeom'
  have hfinal : F^j ≤ ((L:ℝ)*(p:ℝ)^8*μ^2)^j*(p:ℝ) := by
    by_cases hz : F=0
    · simp [hz, Nat.ne_of_gt hj] <;> positivity
    · have hpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hz)
      rw [show 4*j=j+3*j by omega,pow_add] at hpow
      exact (mul_le_mul_iff_left₀ (pow_pos hpos (3*j))).mp hpow
  have hmass : (P:ℝ) = 96*μ*(t:ℝ)^2 := by
    dsimp [μ]
    field_simp [ne_of_gt ht0] <;> ring
  refine ⟨w,hw,?_,?_⟩
  · rw [hm,←hmass]
  · change F^j ≤ ((L:ℝ)*(p:ℝ)^8*(∑ h∈R,w h)^2)^j*(p:ℝ)
    rw [hm]
    exact hfinal
end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1
