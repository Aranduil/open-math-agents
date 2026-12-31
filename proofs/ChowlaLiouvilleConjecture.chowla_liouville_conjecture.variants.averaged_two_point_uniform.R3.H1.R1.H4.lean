import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3_H1_R1
import Mathlib

/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Asymptotics HurwitzZeta
open scoped Real
def DiskBounds : Prop :=
  ∀ B R U:ℝ,1< B→0< U→U< R→R<1→∀ f:ℂ→ℂ,
  (∀ z∈Metric.closedBall (0:ℂ) 1,AnalyticAt ℂ f z)→f 0=1→
  let S:={z|z∈Metric.closedBall (0:ℂ) U ∧ f z=0}
  ∀ h:S.Finite,∀ g:ℂ→ℂ→ℂ,(∀ w∈S,AnalyticAt ℂ (g w) w ∧ g w w≠0 ∧ ∀ᶠ z in 𝓝 w,f z=(z-w)^(analyticOrderAt f w).toNat*g w z)→
  (∀ z:ℂ,‖z‖≤ R→‖f z‖≤ B)→
  (∑ w∈h.toFinset,((analyticOrderAt f w).toNat:ℝ))≤1/Real.log (R/U)*Real.log B ∧
  ∀ a b:ℝ,0< a→a< b→b< U→∀ z∈Metric.closedBall (0:ℂ) a \ S,
  ‖deriv f z/f z-∑ w∈h.toFinset,(analyticOrderAt f w).toNat/(z-w)‖≤
  (16*b^2/(b-a)^3+1/((R^2/U-U)*Real.log (R/U)))*Real.log B
def ZetaOrigin : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  ∃ C:ℝ,1< C ∧ ∀ d:ℝ,0< d→‖-D (1+d)-1/(d:ℂ)‖≤ C
def ZetaDouble : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  ∃ C:ℝ,1< C ∧ ∀ t:ℝ,2< |t|→∀ d:ℝ,0< d ∧ d<1→(-D (1+d+(2*(t:ℝ))*Complex.I)).re≤ C*L (|t|+2)
end
lemma Multiset.esymm_of_card_lt {R : Type*} [CommRing R] {a : Multiset R} {k : ℕ}
    (h : a.card < k) : a.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty k h]
namespace OAI
namespace TwoPointCorrelations
open Finset MvPolynomial
theorem halasz_vinogradov_esymm {s : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ s → ∑ i, x i^j = ∑ i, y i^j) :
    ∀ k : ℕ, k ≤ s →
      eval x (esymm (Fin s) ℚ k) = eval y (esymm (Fin s) ℚ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hks
    by_cases hk : k=0
    · subst k
      simp
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have he (a : ℕ × ℕ) (ha : a ∈ (antidiagonal k).filter (fun a => a.1< k)) :
        eval x ((-1: MvPolynomial (Fin s) ℚ)^a.1 * esymm (Fin s) ℚ a.1 * psum (Fin s) ℚ a.2) =
          eval y ((-1: MvPolynomial (Fin s) ℚ)^a.1 * esymm (Fin s) ℚ a.1 * psum (Fin s) ℚ a.2) := by
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      have hab : a.1+a.2=k := mem_antidiagonal.mp ha
      have hp := hpower a.2 (by omega) (by omega)
      have hi := ih a.1 hak (by omega)
      simp only [map_mul,map_pow,map_neg,map_one]
      rw [hi]
      have heval : eval x (psum (Fin s) ℚ a.2) = eval y (psum (Fin s) ℚ a.2) := by
        simpa [psum] using hp
      rw [heval]
    have hsum := sum_congr rfl he
    have hx := congrArg (eval x) (mul_esymm_eq_sum (Fin s) ℚ k)
    have hy := congrArg (eval y) (mul_esymm_eq_sum (Fin s) ℚ k)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hx hy
    have heq : (k:ℚ)*eval x (esymm (Fin s) ℚ k) =
        (k:ℚ)*eval y (esymm (Fin s) ℚ k) := by
      rw [hx,hy]
      simpa only [map_mul,map_pow,map_neg,map_one] using
        congrArg (fun z : ℚ => (-1:ℚ)^(k+1)*z) hsum
    exact mul_left_cancel₀ (by exact_mod_cast hk : (k:ℚ)≠0) heq
theorem halasz_vinogradov_multiset {s : ℕ} (x y : Fin s → ℚ)
    (hpower : ∀ j : ℕ, 1 ≤ j → j ≤ s → ∑ i, x i^j = ∑ i, y i^j) :
    (univ.val.map x) = (univ.val.map y) := by
  let a : Multiset ℚ := univ.val.map x
  let b : Multiset ℚ := univ.val.map y
  have ha : a.card=s := by simp [a]
  have hb : b.card=s := by simp [b]
  have he : ∀ k : ℕ, a.esymm k=b.esymm k := by
    intro k
    by_cases hk : k ≤ s
    · have hx := aeval_esymm_eq_multiset_esymm (Fin s) ℚ k x
      have hy := aeval_esymm_eq_multiset_esymm (Fin s) ℚ k y
      rw [aeval_eq_eval] at hx hy
      exact hx.symm.trans ((halasz_vinogradov_esymm x y hpower k hk).trans hy)
    · rw [Multiset.esymm_of_card_lt (by omega : a.card< k),
        Multiset.esymm_of_card_lt (by omega : b.card< k)]
  have hprod : (a.map (fun t => Polynomial.X-Polynomial.C t)).prod =
      (b.map (fun t => Polynomial.X-Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,ha,hb]
    apply sum_congr rfl
    intro k _
    rw [he k]
  have hr := congrArg Polynomial.roots hprod
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using hr
noncomputable def halaszVinogradovFiber {s N : ℕ} (x : Fin s → Fin N) (k : ℕ) :
    Finset (Fin s → Fin N) := by
  classical
  exact univ.filter (fun y => ∀ j ∈ Icc 1 k,
    (∑ i, ((x i).val+1)^j) = ∑ i, ((y i).val+1)^j)
@[simp] lemma mem_halaszVinogradovFiber {s N k : ℕ} {x y : Fin s → Fin N} :
    y ∈ halaszVinogradovFiber x k ↔ ∀ j ∈ Icc 1 k,
      (∑ i, ((x i).val+1)^j) = ∑ i, ((y i).val+1)^j := by
  classical
  simp [halaszVinogradovFiber]
lemma halasz_vinogradov_fiber_perm {s N k : ℕ} (hsk : s ≤ k)
    (x y : Fin s → Fin N) (hy : y ∈ halaszVinogradovFiber x k) :
    (List.ofFn y).Perm (List.ofFn x) := by
  classical
  have hp := mem_halaszVinogradovFiber.mp hy
  let v : Fin N → ℚ := fun a => (a.val:ℚ)+1
  have hv : Function.Injective v := by
    intro a b hab
    have he : (a.val:ℚ)=(b.val:ℚ) := add_right_cancel hab
    exact Fin.ext (by exact_mod_cast he)
  have hq : ∀ j : ℕ, 1 ≤ j → j ≤ s →
      (∑ i, v (y i)^j) = ∑ i, v (x i)^j := by
    intro j hj hjs
    have hh := (hp j (mem_Icc.mpr ⟨hj,hjs.trans hsk⟩)).symm
    dsimp only [v]
    exact_mod_cast hh
  have hm := halasz_vinogradov_multiset (fun i => v (y i)) (fun i => v (x i)) hq
  have hu : (univ:Finset (Fin s)).val=(List.finRange s:Multiset (Fin s)) := by
    apply Multiset.ext.mpr
    intro i
    simp
  apply Multiset.coe_eq_coe.mp
  rw [List.ofFn_eq_map,List.ofFn_eq_map,← Multiset.map_coe,← Multiset.map_coe,← hu]
  apply Multiset.map_injective hv
  simpa only [Multiset.map_map,Function.comp_def] using hm
theorem halasz_vinogradov_fiber_card {s N k : ℕ} (hsk : s ≤ k)
    (x : Fin s → Fin N) : (halaszVinogradovFiber x k).card ≤ s.factorial := by
  classical
  let A := halaszVinogradovFiber x k
  have hinj : Function.Injective (List.ofFn : (Fin s → Fin N) → List (Fin N)) :=
    List.ofFn_injective
  have hsub : A.image List.ofFn ⊆ (List.ofFn x).permutations.toFinset := by
    intro l hl
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      (halasz_vinogradov_fiber_perm hsk x y hy))
  calc
    A.card = (A.image List.ofFn).card := (card_image_of_injective A hinj).symm
    _ ≤ ((List.ofFn x).permutations.toFinset).card := card_le_card hsub
    _ ≤ (List.ofFn x).permutations.length := List.toFinset_card_le _
    _ = s.factorial := by rw [List.length_permutations,List.length_ofFn]
noncomputable def halaszVinogradovCount (s k N : ℕ) : ℕ :=
  ∑ x : Fin s → Fin N, (halaszVinogradovFiber x k).card
theorem halasz_vinogradov_diagonal_bound {s k N : ℕ} (hsk : s ≤ k) :
    halaszVinogradovCount s k N ≤ N^s*s.factorial := by
  unfold halaszVinogradovCount
  calc
    _ ≤ ∑ _x : Fin s → Fin N, s.factorial :=
      sum_le_sum (fun x _ => halasz_vinogradov_fiber_card hsk x)
    _ = _ := by simp
lemma halasz_vinogradov_count_lower (s k N : ℕ) : N^s ≤ halaszVinogradovCount s k N := by
  classical
  have hx (x : Fin s → Fin N) : 1 ≤ (halaszVinogradovFiber x k).card := by
    apply card_pos.mpr
    refine ⟨x,?_⟩
    simp [halaszVinogradovFiber]
  unfold halaszVinogradovCount
  calc
    _ = ∑ _x : Fin s → Fin N, 1 := by simp
    _ ≤ _ := sum_le_sum (fun x _ => hx x)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
noncomputable def halaszVinogradovHaar (k : ℕ) : Measure (Fin k → AddCircle (1:ℝ)) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)
instance (k : ℕ) : IsProbabilityMeasure (halaszVinogradovHaar k) := by
  unfold halaszVinogradovHaar
  infer_instance
noncomputable def halaszVinogradovCharacter {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∏ j, fourier (m j) (α j)
lemma halasz_vinogradov_fourier_integral (n : ℤ) :
    (∫ x : AddCircle (1:ℝ), fourier n x ∂AddCircle.haarAddCircle) =
      if n=0 then (1:ℂ) else 0 := by
  by_cases hn : n=0
  · subst n
    simp
  · simp only [hn,ite_false]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hn (by norm_num))
theorem halasz_vinogradov_character_integral {k : ℕ} (m : Fin k → ℤ) :
    (∫ α, halaszVinogradovCharacter m α ∂halaszVinogradovHaar k) =
      if m=0 then (1:ℂ) else 0 := by
  unfold halaszVinogradovCharacter halaszVinogradovHaar
  rw [integral_fintype_prod_eq_prod]
  simp_rw [halasz_vinogradov_fourier_integral]
  by_cases hm : m=0
  · subst m
    simp
  · simp only [hm,ite_false]
    obtain ⟨j,hj⟩ : ∃ j, m j≠0 := by
      by_contra hn
      push Not at hn
      apply hm
      funext j
      exact hn j
    apply prod_eq_zero (mem_univ j)
    simp [hj]
lemma halasz_vinogradov_character_add {k : ℕ} (m n : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter (m+n) α =
      halaszVinogradovCharacter m α*halaszVinogradovCharacter n α := by
  simp only [halaszVinogradovCharacter,Pi.add_apply,fourier_add,prod_mul_distrib]
lemma halasz_vinogradov_character_neg {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter (-m) α = conj (halaszVinogradovCharacter m α) := by
  simp only [halaszVinogradovCharacter,Pi.neg_apply,fourier_neg,map_prod]
lemma halasz_vinogradov_character_continuous {k : ℕ} (m : Fin k → ℤ) :
    Continuous (halaszVinogradovCharacter m) := by
  unfold halaszVinogradovCharacter
  fun_prop
lemma halasz_vinogradov_character_integrable {k : ℕ} (m : Fin k → ℤ) :
    Integrable (halaszVinogradovCharacter m) (halaszVinogradovHaar k) := by
  exact (halasz_vinogradov_character_continuous m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
lemma halasz_vinogradov_character_inner {k : ℕ} (m n : Fin k → ℤ) :
    (∫ α, halaszVinogradovCharacter m α*conj (halaszVinogradovCharacter n α)
      ∂halaszVinogradovHaar k) = if m=n then (1:ℂ) else 0 := by
  simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
  rw [halasz_vinogradov_character_integral]
  simp only [← sub_eq_add_neg,sub_eq_zero]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable def halaszVinogradovPolynomial (k N : ℕ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ n : Fin N, halaszVinogradovCharacter
    (fun j => (((n.val+1)^(j.val+1):ℕ):ℤ)) α
def halaszVinogradovFrequency {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) : Fin k → ℤ :=
  fun j => ∑ i, (((x i).val+1)^(j.val+1):ℕ)
lemma halasz_vinogradov_character_sum {s k : ℕ} (S : Finset (Fin s))
    (m : Fin s → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter (∑ i ∈ S, m i) α =
      ∏ i ∈ S, halaszVinogradovCharacter (m i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [halaszVinogradovCharacter]
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,halasz_vinogradov_character_add,ih]
lemma halasz_vinogradov_power_expand (s k N : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovPolynomial k N α ^ s =
      ∑ x : Fin s → Fin N, halaszVinogradovCharacter (halaszVinogradovFrequency k x) α := by
  classical
  rw [halaszVinogradovPolynomial,Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [← halasz_vinogradov_character_sum]
  congr 1
  ext j
  simp [halaszVinogradovFrequency]
lemma halasz_vinogradov_frequency_eq {s k N : ℕ} (x y : Fin s → Fin N) :
    halaszVinogradovFrequency k x = halaszVinogradovFrequency k y ↔
      y ∈ halaszVinogradovFiber x k := by
  classical
  constructor
  · intro h
    apply mem_halaszVinogradovFiber.mpr
    intro j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjk := (mem_Icc.mp hj).2
    have hq := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simp only [halaszVinogradovFrequency,Nat.sub_add_cancel hj1] at hq
    exact_mod_cast hq
  · intro h
    funext j
    have hj : j.val+1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,by omega⟩
    have hq := (mem_halaszVinogradovFiber.mp h) (j.val+1) hj
    dsimp only [halaszVinogradovFrequency]
    exact_mod_cast hq
theorem halasz_vinogradov_moment (s k N : ℕ) :
    (∫ α, (halaszVinogradovPolynomial k N α)^s *
        conj ((halaszVinogradovPolynomial k N α)^s) ∂halaszVinogradovHaar k) =
      (halaszVinogradovCount s k N:ℂ) := by
  classical
  have hi (x y : Fin s → Fin N) :
      Integrable (fun α => halaszVinogradovCharacter (halaszVinogradovFrequency k x) α *
        conj (halaszVinogradovCharacter (halaszVinogradovFrequency k y) α))
        (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  simp_rw [halasz_vinogradov_power_expand,map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),halasz_vinogradov_character_inner,
    halasz_vinogradov_frequency_eq]
  simp only [sum_boole,filter_mem_eq_inter,univ_inter,halaszVinogradovCount,Nat.cast_sum]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped ComplexConjugate
lemma halasz_vinogradov_character_norm {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ‖halaszVinogradovCharacter m α‖=1 := by
  simp [halaszVinogradovCharacter,norm_prod,fourier_apply,Circle.norm_coe]
theorem halasz_vinogradov_real_moment (s k N : ℕ) :
    (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*s) ∂halaszVinogradovHaar k) =
      (halaszVinogradovCount s k N:ℝ) := by
  have hp (α : Fin k → AddCircle (1:ℝ)) :
      ((‖halaszVinogradovPolynomial k N α‖^(2*s):ℝ):ℂ) =
      (halaszVinogradovPolynomial k N α)^s *
        conj ((halaszVinogradovPolynomial k N α)^s) := by
    simpa only [norm_pow,← Complex.ofReal_pow,← pow_mul,Nat.mul_comm] using
      (Complex.mul_conj' ((halaszVinogradovPolynomial k N α)^s)).symm
  have hc : Complex.ofReal (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*s)
      ∂halaszVinogradovHaar k) = (halaszVinogradovCount s k N:ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hp]
    exact halasz_vinogradov_moment s k N
  exact_mod_cast hc
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped BigOperators
lemma mrt_quadratic_gap_sum {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (∑ k ∈ Ioc 0 N, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ 2 * R + 1 := by
  let K := Nat.ceil R
  let M := max K N
  have hK : 0 < K := Nat.ceil_pos.mpr hR
  have hRK : R ≤ (K : ℝ) := Nat.le_ceil R
  have hKR : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKM : K ≤ M := le_max_left _ _
  have hsplit : Ioc 0 M = Ioc 0 K ∪ Ioc K M := by
    ext k
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 K) (Ioc K M) := by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hnear : (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ (K : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 K, (1 : ℝ) := by
        apply sum_le_sum
        intro k _
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k : ℝ) / R)])
      _ = _ := by simp
  have hfar : (∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹) ≤ R := by
    calc
      _ ≤ ∑ k ∈ Ioc K M, R ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (hK.trans (mem_Ioc.mp hk).1)
        calc
          _ ≤ (((k : ℝ) / R) ^ 2)⁻¹ := by
            apply inv_anti₀ (sq_pos_of_pos (div_pos hk0 hR))
            linarith
          _ = _ := by field_simp
      _ = R ^ 2 * ∑ k ∈ Ioc K M, ((k : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ R ^ 2 * ((K : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α := ℝ) hK.ne' hKM)
          (sq_nonneg R)
      _ ≤ R ^ 2 * (K : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ ≤ R := by
        rw [← div_eq_mul_inv, div_le_iff₀ hK0]
        nlinarith
  calc
    _ ≤ ∑ k ∈ Ioc 0 M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Ioc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (le_max_right _ _)⟩
      · intro k _ _
        positivity
    _ = (∑ k ∈ Ioc 0 K, (1 + ((k : ℝ) / R) ^ 2)⁻¹) +
        ∑ k ∈ Ioc K M, (1 + ((k : ℝ) / R) ^ 2)⁻¹ := by rw [hsplit, sum_union hd]
    _ ≤ (K : ℝ) + R := add_le_add hnear hfar
    _ ≤ 2 * R + 1 := by linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable def mrtExponentialPolynomial {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)
lemma mrt_phase_pair (x y : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) *
        conj (Complex.exp ((y : ℂ) * Complex.I)) =
      Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset
open scoped BigOperators Classical
lemma halasz_weighted_symmetric_row_bound {ι : Type*} (S : Finset ι)
    (K : ι → ι → ℝ) (w v : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, w j * K i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, (v i * w i) * (v j * w j) * K i j) ≤
      C * ∑ i ∈ S, (v i) ^ 2 * w i := by
  have he : (∑ i ∈ S, ∑ j ∈ S,
      ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j)) =
      ∑ i ∈ S, (v i) ^ 2 * w i * ∑ j ∈ S, w j * K i j := by
    simp only [add_div, add_mul, sum_add_distrib]
    rw [sum_comm (s := S) (t := S)
      (f := fun i j => (v j) ^ 2 / 2 * (w i * w j * K i j))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hsymm j hj i hi]
    ring
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((v i) ^ 2 + (v j) ^ 2) / 2 * (w i * w j * K i j) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hv : v i * v j ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        nlinarith [sq_nonneg (v i - v j)]
      convert! mul_le_mul_of_nonneg_right hv
        (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hK i hi j hj)) using 1; ring
    _ = _ := he
    _ ≤ ∑ i ∈ S, (v i) ^ 2 * w i * C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (sq_nonneg _) (hw i hi))
    _ = _ := by rw [← sum_mul, mul_comm]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
open scoped Classical ComplexConjugate
lemma mrt_gram_synthesis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    {B : ℝ} (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    ‖∑ i ∈ S, a i • v i‖^2 ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
  calc
    _ = (inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i ∈ S, a i • v i) (∑ i ∈ S, a i • v i)‖ := re_le_norm _
    _ = ‖∑ i ∈ S, ∑ j ∈ S, conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖conj (a i) * a j * inner ℂ (v i) (v j)‖ := by
      exact (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ = ∑ i ∈ S, ∑ j ∈ S,
        (‖a i‖ * 1) * (‖a j‖ * 1) * ‖inner ℂ (v i) (v j)‖ := by
      simp only [norm_mul, norm_conj, mul_one]
    _ ≤ B * ∑ i ∈ S, ‖a i‖^2 := by
      simpa only [mul_one] using halasz_weighted_symmetric_row_bound S
        (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ => 1) (fun i => ‖a i‖) B
        (fun _ _ => by norm_num) (fun _ _ _ _ => norm_nonneg _)
        (fun i _ j _ => norm_inner_symm _ _) (by simpa only [one_mul] using hrow)
theorem mrt_gram_analysis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (u : E)
    {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B) :
    (∑ i ∈ S, ‖inner ℂ (v i) u‖^2) ≤ B * ‖u‖^2 := by
  let b := fun i => inner ℂ (v i) u
  let z := ∑ i ∈ S, b i • v i
  let A := ∑ i ∈ S, ‖b i‖^2
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : inner ℂ z u = (A : ℂ) := by
    dsimp only [z, A]
    rw [sum_inner]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left]
    exact conj_mul' (b i)
  have hc : A ≤ ‖z‖ * ‖u‖ := by
    calc
      A = ‖inner ℂ z u‖ := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
      _ ≤ _ := norm_inner_le_norm _ _
  have hz2 : ‖z‖^2 ≤ B*A := mrt_gram_synthesis S v b hrow
  have hc2 : A^2 ≤ ‖z‖^2 * ‖u‖^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hA hc 2
  have hprod := mul_le_mul_of_nonneg_right hz2 (sq_nonneg ‖u‖)
  by_cases hAz : A = 0
  · change A ≤ B * ‖u‖^2
    rw [hAz]
    exact mul_nonneg hB (sq_nonneg _)
  · change A ≤ B * ‖u‖^2
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    apply (mul_le_mul_iff_right₀ hApos).mp
    calc
      A * A = A^2 := by ring
      _ ≤ B * A * ‖u‖^2 := hc2.trans hprod
      _ = A * (B * ‖u‖^2) := by ring
theorem mrt_finite_matrix_gram {ι κ : Type*} (S : Finset ι) (K : Finset κ)
    (A : ι → κ → ℂ) (a : κ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖∑ n ∈ K, A i n * conj (A j n)‖ ≤ B) :
    (∑ i ∈ S, ‖∑ n ∈ K, A i n * a n‖^2) ≤ B * ∑ n ∈ K, ‖a n‖^2 := by
  let v : ι → EuclideanSpace ℂ K := fun i => WithLp.toLp 2 (fun n => conj (A i n))
  let u : EuclideanSpace ℂ K := WithLp.toLp 2 (fun n => a n)
  have hinner (i j : ι) : inner ℂ (v i) (v j) = ∑ n ∈ K, A i n * conj (A j n) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change (∑ n : K, conj (conj (A i n)) * conj (A j n)) = _
    simp only [conj_conj]
    exact sum_coe_sort K (fun n => A i n * conj (A j n))
  have heval (i : ι) : inner ℂ (v i) u = ∑ n ∈ K, A i n * a n := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
    change (∑ n : K, conj (conj (A i n)) * a n) = _
    simp only [conj_conj]
    exact sum_coe_sort K (fun n => A i n * a n)
  have hnorm : ‖u‖^2 = ∑ n ∈ K, ‖a n‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ n : K, ‖a n‖^2) = _
    exact sum_coe_sort K (fun n => ‖a n‖^2)
  have hr : ∀ i ∈ S, ∑ j ∈ S, ‖inner ℂ (v i) (v j)‖ ≤ B := by
    simpa only [hinner] using hrow
  simpa only [heval, hnorm] using mrt_gram_analysis S v u hB hr
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped ComplexConjugate Classical
noncomputable def halaszCharacterL2 {k : ℕ} (m : Fin k → ℤ) :
    Lp ℂ 2 (halaszVinogradovHaar k) :=
  ContinuousMap.toLp 2 (halaszVinogradovHaar k) ℂ
    ⟨halaszVinogradovCharacter m,halasz_vinogradov_character_continuous m⟩
lemma halasz_character_l2_coe {k : ℕ} (m : Fin k → ℤ) :
    (halaszCharacterL2 m : (Fin k → AddCircle (1:ℝ)) → ℂ) =ᵐ[halaszVinogradovHaar k]
      halaszVinogradovCharacter m :=
  ContinuousMap.coeFn_toAEEqFun (halaszVinogradovHaar k)
    ⟨halaszVinogradovCharacter m,halasz_vinogradov_character_continuous m⟩
lemma halasz_character_l2_inner {k : ℕ} (m n : Fin k → ℤ) :
    inner ℂ (halaszCharacterL2 m) (halaszCharacterL2 n) = if m=n then 1 else 0 := by
  rw [L2.inner_def]
  have hh : (∫ α, inner ℂ (halaszCharacterL2 m α) (halaszCharacterL2 n α)
      ∂halaszVinogradovHaar k) =
      ∫ α, halaszVinogradovCharacter n α*conj (halaszVinogradovCharacter m α)
        ∂halaszVinogradovHaar k := by
    apply integral_congr_ae
    filter_upwards [halasz_character_l2_coe m,halasz_character_l2_coe n] with α hm hn
    rw [hm,hn]
    simp only [RCLike.inner_apply',mul_comm]
  rw [hh,halasz_vinogradov_character_inner]
  simp only [eq_comm]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Metric Set
open scoped ComplexConjugate
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
noncomputable def halaszCircleWindow (δ : ℝ) (x : AddCircle (1:ℝ)) : ℂ :=
  (closedBall 0 δ).indicator (fun _ => 1) x
lemma halasz_circle_window_volume {δ : ℝ} (hδ : 0≤δ) (hδhalf : δ≤1/2) :
    AddCircle.haarAddCircle.real (closedBall (0:AddCircle (1:ℝ)) δ)=2*δ := by
  have hμ : (volume : Measure (AddCircle (1:ℝ)))=AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
  rw [← hμ,measureReal_def,AddCircle.volume_closedBall,
    min_eq_right (by linarith : 2*δ≤1),ENNReal.toReal_ofReal (by positivity)]
lemma halasz_circle_character_re {δ : ℝ} {n : ℤ}
    (hphase : 2*Real.pi*|(n:ℝ)| * δ≤1) (x : AddCircle (1:ℝ)) (hx : x∈closedBall 0 δ) :
    (1/2:ℝ)≤(fourier n x).re := by
  let y := AddCircle.equivIoc (1:ℝ) (-(1/2:ℝ)) x
  have hy : -(1/2:ℝ)<(y:ℝ) ∧ (y:ℝ)≤1/2 := by
    have hh := y.property
    change -(1/2:ℝ)<(y:ℝ) ∧ (y:ℝ)≤-(1/2:ℝ)+1 at hh
    constructor <;> linarith [hh.1,hh.2]
  have hyx : ((y:ℝ):AddCircle (1:ℝ))=x := AddCircle.coe_equivIoc
  have hn : ‖x‖=|(y:ℝ)| := by
    rw [← hyx]
    exact (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).mpr
      (by simpa using abs_le.mpr ⟨hy.1.le,hy.2⟩)
  have hyδ : |(y:ℝ)|≤δ := by
    simpa only [mem_closedBall,dist_zero_right,hn] using hx
  have ha : |2*Real.pi*(n:ℝ)*(y:ℝ)|≤1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact (mul_le_mul_of_nonneg_left hyδ (by positivity)).trans hphase
  have hs : (2*Real.pi*(n:ℝ)*(y:ℝ))^2≤1 := by
    nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi*(n:ℝ)*(y:ℝ))
  rw [← hyx,fourier_coe_apply]
  have he : (Complex.exp (2*↑Real.pi*Complex.I*(n:ℂ)*(y:ℂ)/(1:ℂ))).re =
      Real.cos (2*Real.pi*(n:ℝ)*(y:ℝ)) := by
    rw [show 2*↑Real.pi*Complex.I*(n:ℂ)*(y:ℂ)/(1:ℂ)=
      ((2*Real.pi*(n:ℝ)*(y:ℝ):ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  norm_num only [Complex.ofReal_one] at *
  rw [he]
  linarith
theorem halasz_circle_window_coefficient {δ : ℝ} {n : ℤ}
    (hδ : 0≤δ) (hδhalf : δ≤1/2) (hphase : 2*Real.pi*|(n:ℝ)| * δ≤1) :
    δ≤‖∫ x : AddCircle (1:ℝ), conj (fourier n x)*halaszCircleWindow δ x
      ∂AddCircle.haarAddCircle‖ := by
  have hi : IntegrableOn (fun x : AddCircle (1:ℝ) => conj (fourier n x))
      (closedBall 0 δ) AddCircle.haarAddCircle := by
    exact ((Complex.continuous_conj.comp (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have heq : (∫ x : AddCircle (1:ℝ), conj (fourier n x)*halaszCircleWindow δ x
      ∂AddCircle.haarAddCircle) =
      ∫ x in closedBall (0:AddCircle (1:ℝ)) δ, conj (fourier n x)
        ∂AddCircle.haarAddCircle := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x∈closedBall (0:AddCircle (1:ℝ)) δ <;>
      simp [halaszCircleWindow,hx]
  rw [heq]
  apply le_trans _ (Complex.re_le_norm _)
  change δ≤ RCLike.re (∫ x in closedBall (0:AddCircle (1:ℝ)) δ,
    conj (fourier n x) ∂AddCircle.haarAddCircle)
  rw [← integral_re hi]
  have hh := setIntegral_mono_on (integrableOn_const (C := (1/2:ℝ))) hi.re
    measurableSet_closedBall (fun x hx => by
      change (1/2:ℝ)≤(conj (fourier n x)).re
      simpa only [Complex.conj_re] using halasz_circle_character_re hphase x hx)
  rw [setIntegral_const,smul_eq_mul,halasz_circle_window_volume hδ hδhalf] at hh
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset
open scoped ComplexConjugate
lemma halasz_character_argument_add {k : ℕ} (m : Fin k → ℤ)
    (α β : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter m (α+β)=
      halaszVinogradovCharacter m α*halaszVinogradovCharacter m β := by
  simp only [halaszVinogradovCharacter,Pi.add_apply,fourier_apply,zsmul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]
lemma halasz_character_argument_neg {k : ℕ} (m : Fin k → ℤ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszVinogradovCharacter m (-α)=conj (halaszVinogradovCharacter m α) := by
  simp only [halaszVinogradovCharacter,Pi.neg_apply,fourier_apply,zsmul_neg,
    AddCircle.toCircle_neg,Circle.coe_inv_eq_conj,map_prod]
lemma halasz_torus_fourier_translation {k : ℕ}
    (g : (Fin k → AddCircle (1:ℝ)) → ℂ) (m : Fin k → ℤ)
    (β : Fin k → AddCircle (1:ℝ)) :
    (∫ α, conj (halaszVinogradovCharacter m α)*g (α+β) ∂halaszVinogradovHaar k) =
      halaszVinogradovCharacter m β*
        ∫ α, conj (halaszVinogradovCharacter m α)*g α ∂halaszVinogradovHaar k := by
  have : (halaszVinogradovHaar k).IsAddRightInvariant := by
    unfold halaszVinogradovHaar
    infer_instance
  rw [← integral_add_right_eq_self
    (fun α => conj (halaszVinogradovCharacter m α)*g (α+β)) (-β)]
  simp only [neg_add_cancel_right,halasz_character_argument_add,
    halasz_character_argument_neg,map_mul,Complex.conj_conj]
  simp_rw [show ∀ α, conj (halaszVinogradovCharacter m α)*
      halaszVinogradovCharacter m β*g α =
      halaszVinogradovCharacter m β*(conj (halaszVinogradovCharacter m α)*g α)
    from fun α => by ring]
  exact integral_const_mul _ _
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset Set Metric
open scoped Classical ComplexConjugate
noncomputable def halaszTorusWindow {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  (Set.univ.pi (fun j => closedBall 0 (δ j))).indicator (fun _ => 1) α
lemma halasz_torus_window_measurable_set {k : ℕ} (δ : Fin k → ℝ) :
    MeasurableSet (Set.univ.pi (fun j => closedBall (0:AddCircle (1:ℝ)) (δ j))) := by
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_closedBall)
lemma halasz_torus_window_product {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) :
    halaszTorusWindow δ α=∏ j,halaszCircleWindow (δ j) (α j) := by
  simp [halaszTorusWindow,halaszCircleWindow,Set.indicator,Finset.prod_boole]
lemma halasz_torus_window_memLp {k : ℕ} (δ : Fin k → ℝ) :
    MemLp (halaszTorusWindow δ) 2 (halaszVinogradovHaar k) :=
  (memLp_const (1:ℂ)).indicator (halasz_torus_window_measurable_set δ)
lemma halasz_torus_window_norm_square {k : ℕ} (δ : Fin k → ℝ)
    (α : Fin k → AddCircle (1:ℝ)) :
    ‖halaszTorusWindow δ α‖^2=
      ∏ j,(closedBall (0:AddCircle (1:ℝ)) (δ j)).indicator (fun _ => (1:ℝ)) (α j) := by
  rw [halasz_torus_window_product,norm_prod,← Finset.prod_pow]
  apply prod_congr rfl
  intro j _
  by_cases h : α j∈closedBall (0:AddCircle (1:ℝ)) (δ j) <;>
    simp [halaszCircleWindow,h]
lemma halasz_torus_window_square_integral {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j, 0≤δ j) (hδhalf : ∀ j,δ j≤1/2) :
    (∫ α, ‖halaszTorusWindow δ α‖^2 ∂halaszVinogradovHaar k)=∏ j,2*δ j := by
  simp_rw [halasz_torus_window_norm_square]
  unfold halaszVinogradovHaar
  rw [integral_fintype_prod_eq_prod]
  apply prod_congr rfl
  intro j _
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
    halasz_circle_window_volume (hδ j) (hδhalf j)]
lemma halasz_torus_window_coefficient {k : ℕ} (δ : Fin k → ℝ) (m : Fin k → ℤ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)≤‖∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ α
      ∂halaszVinogradovHaar k‖ := by
  simp_rw [halasz_torus_window_product,halaszVinogradovCharacter,map_prod,← prod_mul_distrib]
  unfold halaszVinogradovHaar
  change (∏ j,δ j)≤‖∫ α,∏ j,(fun x : AddCircle (1:ℝ) =>
    conj (fourier (m j) x)*halaszCircleWindow (δ j) x) (α j)
      ∂Measure.pi (fun _ : Fin k => AddCircle.haarAddCircle)‖
  have hi := integral_fintype_prod_eq_prod
    (E := fun _ : Fin k => AddCircle (1:ℝ))
    (μ := fun _ : Fin k => AddCircle.haarAddCircle)
    (fun j x => conj (fourier (m j) x)*halaszCircleWindow (δ j) x)
  rw [hi,norm_prod]
  apply prod_le_prod (fun j _ => hδ j)
  intro j _
  exact halasz_circle_window_coefficient (hδ j) (hδhalf j) (hphase j)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
open scoped Classical ComplexConjugate
lemma halasz_synthesis_pair_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    (ha : ∀ i∈S, ‖a i‖≤1) :
    ‖∑ i∈S,a i • v i‖^2≤∑ i∈S,∑ j∈S,‖inner ℂ (v i) (v j)‖ := by
  calc
    _ = (inner ℂ (∑ i∈S,a i • v i) (∑ i∈S,a i • v i)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ ≤ ‖inner ℂ (∑ i∈S,a i • v i) (∑ i∈S,a i • v i)‖ := re_le_norm _
    _ = ‖∑ i∈S,∑ j∈S,conj (a i)*a j*inner ℂ (v i) (v j)‖ := by
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i∈S,∑ j∈S,‖conj (a i)*a j*inner ℂ (v i) (v j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,norm_conj]
      have hmul : ‖a i‖*‖a j‖≤1 := by
        calc
          _ ≤ 1*1 := mul_le_mul (ha i hi) (ha j hj) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
theorem halasz_synthesis_overlap {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (v : ι → E) (a : ι → ℂ)
    (R : ι → ι → Prop) {V : ℝ} (ha : ∀ i∈S,‖a i‖≤1)
    (hR : ∀ i∈S,∀ j∈S,‖inner ℂ (v i) (v j)‖ ≤ (if R i j then V else 0)) :
    ‖∑ i∈S,a i • v i‖^2≤ V*(((S×ˢS).filter (fun p => R p.1 p.2)).card:ℝ) := by
  apply (halasz_synthesis_pair_sum S v a ha).trans
  calc
    _ ≤ ∑ i∈S,∑ j∈S,if R i j then V else 0 :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => hR i hi j hj))
    _ = _ := by
      rw [← sum_product S S (fun p : ι×ι => if R p.1 p.2 then V else 0)]
      simp only [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      by_cases h : R p.1 p.2 <;> simp [h]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset Set Metric
open scoped Classical ComplexConjugate
def HalaszWindowNear {k : ℕ} (δ : Fin k → ℝ)
    (β γ : Fin k → AddCircle (1:ℝ)) : Prop := ∀ j, ‖β j-γ j‖≤2*δ j
lemma halasz_window_common_near {k : ℕ} (δ : Fin k → ℝ)
    (α β γ : Fin k → AddCircle (1:ℝ))
    (hβ : α+β∈Set.univ.pi (fun j => closedBall 0 (δ j)))
    (hγ : α+γ∈Set.univ.pi (fun j => closedBall 0 (δ j))) :
    HalaszWindowNear δ β γ := by
  intro j
  have hb : ‖α j+β j‖≤δ j := by
    simpa only [mem_closedBall,dist_zero_right,Pi.add_apply] using hβ j (mem_univ j)
  have hc : ‖α j+γ j‖≤δ j := by
    simpa only [mem_closedBall,dist_zero_right,Pi.add_apply] using hγ j (mem_univ j)
  calc
    _ = ‖(α j+β j)-(α j+γ j)‖ := by congr 1; abel
    _ ≤ ‖α j+β j‖+‖α j+γ j‖ := norm_sub_le _ _
    _ ≤ _ := by linarith
lemma halasz_window_product_bound {k : ℕ} (δ : Fin k → ℝ)
    (α β γ : Fin k → AddCircle (1:ℝ)) :
    ‖conj (halaszTorusWindow δ (α+β))*halaszTorusWindow δ (α+γ)‖≤
      if HalaszWindowNear δ β γ then ‖halaszTorusWindow δ (α+β)‖^2 else 0 := by
  by_cases hb : α+β∈Set.univ.pi (fun j => closedBall 0 (δ j))
  · by_cases hc : α+γ∈Set.univ.pi (fun j => closedBall 0 (δ j))
    · have hn := halasz_window_common_near δ α β γ hb hc
      simp [halaszTorusWindow,hb,hc,hn]
    · simp only [halaszTorusWindow,indicator_of_mem hb,indicator_of_notMem hc,
        mul_zero,norm_zero,norm_one,one_pow]
      split_ifs <;> norm_num
  · simp [halaszTorusWindow,hb]
lemma halasz_window_translate_memLp {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) :
    MemLp (fun α => halaszTorusWindow δ (α+β)) 2 (halaszVinogradovHaar k) := by
  have : (halaszVinogradovHaar k).IsAddRightInvariant := by
    unfold halaszVinogradovHaar
    infer_instance
  exact (halasz_torus_window_memLp δ).comp_measurePreserving
    (measurePreserving_add_right (halaszVinogradovHaar k) β)
lemma halasz_window_overlap_integral {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (β γ : Fin k → AddCircle (1:ℝ)) :
    ‖∫ α,conj (halaszTorusWindow δ (α+β))*halaszTorusWindow δ (α+γ)
      ∂halaszVinogradovHaar k‖≤
      if HalaszWindowNear δ β γ then ∏ j,2*δ j else 0 := by
  apply (norm_integral_le_integral_norm _).trans
  by_cases hn : HalaszWindowNear δ β γ
  · rw [if_pos hn]
    have hi := (halasz_window_translate_memLp δ β).norm.integrable_sq
    have hh := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      hi (Filter.Eventually.of_forall (fun α => by
        simpa only [if_pos hn] using halasz_window_product_bound δ α β γ))
    apply hh.trans_eq
    have : (halaszVinogradovHaar k).IsAddRightInvariant := by
      unfold halaszVinogradovHaar
      infer_instance
    rw [integral_add_right_eq_self (fun α => ‖halaszTorusWindow δ α‖^2) β,
      halasz_torus_window_square_integral δ hδ hδhalf]
  · rw [if_neg hn]
    have hz : ∀ α, ‖conj (halaszTorusWindow δ (α+β))*
        halaszTorusWindow δ (α+γ)‖=0 := by
      intro α
      have hh := halasz_window_product_bound δ α β γ
      rw [if_neg hn] at hh
      exact le_antisymm hh (norm_nonneg _)
    simp only [hz,integral_zero,le_refl]
noncomputable def halaszWindowL2 {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) : Lp ℂ 2 (halaszVinogradovHaar k) :=
  (halasz_window_translate_memLp δ β).toLp (fun α => halaszTorusWindow δ (α+β))
lemma halasz_window_l2_coe {k : ℕ} (δ : Fin k → ℝ)
    (β : Fin k → AddCircle (1:ℝ)) :
    (halaszWindowL2 δ β : (Fin k → AddCircle (1:ℝ)) → ℂ) =ᵐ[halaszVinogradovHaar k]
      (fun α => halaszTorusWindow δ (α+β)) :=
  (halasz_window_translate_memLp δ β).coeFn_toLp
lemma halasz_window_l2_overlap {k : ℕ} (δ : Fin k → ℝ)
    (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (β γ : Fin k → AddCircle (1:ℝ)) :
    ‖inner ℂ (halaszWindowL2 δ β) (halaszWindowL2 δ γ)‖≤
      if HalaszWindowNear δ β γ then ∏ j,2*δ j else 0 := by
  rw [L2.inner_def]
  have he : (∫ α,inner ℂ (halaszWindowL2 δ β α) (halaszWindowL2 δ γ α)
      ∂halaszVinogradovHaar k)=
      ∫ α,conj (halaszTorusWindow δ (α+β))*halaszTorusWindow δ (α+γ)
        ∂halaszVinogradovHaar k := by
    apply integral_congr_ae
    filter_upwards [halasz_window_l2_coe δ β,halasz_window_l2_coe δ γ] with α hb hc
    rw [hb,hc]
    simp only [RCLike.inner_apply']
  rw [he]
  exact halasz_window_overlap_integral δ hδ hδhalf β γ
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical ComplexConjugate
lemma halasz_character_window_inner {k : ℕ} (δ : Fin k → ℝ)
    (m : Fin k → ℤ) (β : Fin k → AddCircle (1:ℝ)) :
    inner ℂ (halaszCharacterL2 m) (halaszWindowL2 δ β)=
      halaszVinogradovCharacter m β*
        ∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ α
          ∂halaszVinogradovHaar k := by
  rw [L2.inner_def]
  have he : (∫ α,inner ℂ (halaszCharacterL2 m α) (halaszWindowL2 δ β α)
      ∂halaszVinogradovHaar k)=
      ∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ (α+β)
        ∂halaszVinogradovHaar k := by
    apply integral_congr_ae
    filter_upwards [halasz_character_l2_coe m,halasz_window_l2_coe δ β] with α hm hb
    rw [hm,hb]
    simp only [RCLike.inner_apply']
  rw [he,halasz_torus_fourier_translation]
theorem halasz_window_sampling {ι : Type*} {k : ℕ}
    (B : Finset ι) (S : Finset (Fin k → ℤ))
    (β : ι → Fin k → AddCircle (1:ℝ)) (a : ι → ℂ) (δ : Fin k → ℝ)
    (ha : ∀ b∈B,‖a b‖≤1) (hδ : ∀ j,0≤δ j) (hδhalf : ∀ j,δ j≤1/2)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,‖∑ b∈B,a b*halaszVinogradovCharacter m (β b)‖^2)≤
      (∏ j,2*δ j)*
        (((B×ˢB).filter (fun p => HalaszWindowNear δ (β p.1) (β p.2))).card:ℝ) := by
  let u := ∑ b∈B,a b • halaszWindowL2 δ (β b)
  have he (m : Fin k → ℤ) : inner ℂ (halaszCharacterL2 m) u=
      (∫ α,conj (halaszVinogradovCharacter m α)*halaszTorusWindow δ α
        ∂halaszVinogradovHaar k)*
      (∑ b∈B,a b*halaszVinogradovCharacter m (β b)) := by
    simp only [u,inner_sum,inner_smul_right,halasz_character_window_inner,mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have hb := mrt_gram_analysis S halaszCharacterL2 u (B := 1) (by norm_num)
    (fun m hm => by
      simp only [halasz_character_l2_inner,apply_ite norm,norm_one,norm_zero]
      simp [hm])
  have hs := halasz_synthesis_overlap B (fun b => halaszWindowL2 δ (β b)) a
    (fun b c => HalaszWindowNear δ (β b) (β c)) ha
    (fun b _ c _ => halasz_window_l2_overlap δ hδ hδhalf (β b) (β c))
  apply le_trans _ (hb.trans (by simpa only [one_mul] using hs))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [he,norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (prod_nonneg (fun j _ => hδ j))
    (halasz_torus_window_coefficient δ m hδ hδhalf (hphase m hm)) 2
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_integer_interval_card (S : Finset ℤ) {a b : ℝ} (hab : a≤ b)
    (hS : ∀ d∈S,a≤(d:ℝ) ∧ (d:ℝ)≤ b) : (S.card:ℝ)≤ b-a+1 := by
  have hcf : ⌈a⌉≤⌊b⌋+1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hab.trans (Int.lt_floor_add_one b).le
  have hsub : S⊆Icc ⌈a⌉ ⌊b⌋ := by
    intro d hd
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (hS d hd).1,Int.le_floor.mpr (hS d hd).2⟩
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card:ℝ)=(⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ hcf
  have hh : (S.card:ℝ)≤((Icc ⌈a⌉ ⌊b⌋).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [hcard] at hh
  linarith [Int.floor_le b,Int.le_ceil a]
theorem halasz_integer_window_card (S : Finset ℤ) {K γ δ : ℝ}
    (hK : 0≤ K) (hγ : 0<γ) (hδ : 0≤δ) (hδhalf : δ≤1/2)
    (hS : ∀ d∈S, |(d:ℝ)|≤ K ∧ ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ) :
    (S.card:ℝ)≤4*K*δ+2*K*γ+4*δ/γ+2 := by
  let f : ℤ → ℤ := fun d => round (γ*(d:ℝ))
  have hnear (d : ℤ) (hd : d∈S) : |γ*(d:ℝ)-(f d:ℝ)|≤δ := by
    simpa only [AddCircle.norm_eq,inv_one,one_mul,mul_one,f] using (hS d hd).2
  have himage : ∀ j∈S.image f, -K*γ-δ≤(j:ℝ) ∧ (j:ℝ)≤ K*γ+δ := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    have hdK := abs_le.mp (hS d hd).1
    have hnd := abs_le.mp (hnear d hd)
    constructor <;> nlinarith
  have hjcard := halasz_integer_interval_card (S.image f)
    (show -K*γ-δ≤ K*γ+δ by nlinarith [mul_nonneg hK hγ.le]) himage
  have hfcard (j : ℤ) : ((S.filter (fun d => f d=j)).card:ℝ)≤2*δ/γ+1 := by
    have hh := halasz_integer_interval_card (S.filter (fun d => f d=j))
      (show ((j:ℝ)-δ)/γ≤((j:ℝ)+δ)/γ from
        (div_le_div_iff_of_pos_right hγ).mpr (by linarith)) (by
          intro d hd
          obtain ⟨hd,hf⟩ := mem_filter.mp hd
          have hn := abs_le.mp (hnear d hd)
          rw [hf] at hn
          constructor
          · apply (div_le_iff₀ hγ).mpr
            nlinarith [hn.2]
          · apply (le_div_iff₀ hγ).mpr
            nlinarith [hn.1])
    convert! hh using 1; ring
  have hsum : (S.card:ℝ)=∑ j∈S.image f,((S.filter (fun d => f d=j)).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image f S
  calc
    _ = _ := hsum
    _ ≤ ∑ _j∈S.image f,(2*δ/γ+1) := sum_le_sum (fun j _ => hfcard j)
    _ = ((S.image f).card:ℝ)*(2*δ/γ+1) := by simp; ring
    _ ≤ (2*K*γ+2*δ+1)*(2*δ/γ+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ _ := by
      have hδ2 : 4*δ^2≤2*δ := by nlinarith
      have hγ0 : γ≠0 := ne_of_gt hγ
      apply (le_of_sub_nonneg ?_)
      field_simp
      nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable def halaszRepresentationCount {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) : ℕ := by
  classical
  exact (univ.filter (fun xy : ι × ι => f xy.1-f xy.2=w)).card
noncomputable def halaszRepresentationSum {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ x, halaszVinogradovCharacter (f x) α
noncomputable def halaszRepresentationWeight {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  halaszRepresentationSum f α * conj (halaszRepresentationSum f α) *
    halaszVinogradovCharacter (-w) α
theorem halasz_representation_integral {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) :
    (∫ α, halaszRepresentationWeight f w α ∂halaszVinogradovHaar k) =
      (halaszRepresentationCount f w:ℂ) := by
  classical
  have hi (x y : ι) : Integrable (fun α =>
      (halaszVinogradovCharacter (f x) α * conj (halaszVinogradovCharacter (f y) α)) *
        halaszVinogradovCharacter (-w) α) (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  unfold halaszRepresentationWeight halaszRepresentationSum
  simp_rw [map_sum,sum_mul,mul_sum,sum_mul]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),← halasz_vinogradov_character_neg,
    ← halasz_vinogradov_character_add,halasz_vinogradov_character_integral,
    ← sub_eq_add_neg,sub_eq_zero]
  rw [← Fintype.sum_prod_type']
  simp only [sum_boole,halaszRepresentationCount]
lemma halasz_representation_weight_norm {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    ‖halaszRepresentationWeight f w α‖ = ‖halaszRepresentationSum f α‖^2 := by
  simp only [halaszRepresentationWeight,norm_mul,Complex.norm_conj,
    halasz_vinogradov_character_norm,mul_one,pow_two]
lemma halasz_representation_energy {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) :
    (∫ α, ‖halaszRepresentationSum f α‖^2 ∂halaszVinogradovHaar k) =
      (halaszRepresentationCount f 0:ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hc := halasz_representation_integral f 0
  convert! hc using 1
  · apply integral_congr_ae
    filter_upwards [] with α
    simp [halaszRepresentationWeight,halaszVinogradovCharacter,Complex.mul_conj']
theorem halasz_zero_representation_dominates {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (w : Fin k → ℤ) :
    halaszRepresentationCount f w ≤ halaszRepresentationCount f 0 := by
  have h := norm_integral_le_integral_norm (halaszRepresentationWeight f w)
    (μ := halaszVinogradovHaar k)
  rw [halasz_representation_integral] at h
  simp_rw [halasz_representation_weight_norm] at h
  rw [halasz_representation_energy,Complex.norm_natCast] at h
  exact_mod_cast h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszFiberEnergy {α β : Type*} (F : Finset α) (f : α → β) : ℕ := by
  exact ∑ t ∈ F.image f, (F.filter (fun x => f x=t)).card^2
lemma halasz_fiber_energy_rows {α β : Type*} (F : Finset α) (f : α → β) :
    halaszFiberEnergy F f = ∑ x ∈ F, (F.filter (fun y => f y=f x)).card := by
  unfold halaszFiberEnergy
  calc
    _ = ∑ t ∈ F.image f, ∑ x ∈ F.filter (fun x => f x=t),
        (F.filter (fun y => f y=f x)).card := by
      apply sum_congr rfl
      intro t _
      rw [show (∑ x ∈ F.filter (fun x => f x=t),
          (F.filter (fun y => f y=f x)).card) =
          ∑ _x ∈ F.filter (fun x => f x=t), (F.filter (fun y => f y=t)).card from
        sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])]
      simp [pow_two]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) _
lemma halasz_fiber_energy_partition {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ) :
    halaszFiberEnergy F (fun x => (f x,g x)) =
      ∑ t ∈ F.image f, halaszFiberEnergy (F.filter (fun x => f x=t)) g := by
  rw [halasz_fiber_energy_rows]
  calc
    _ = ∑ t ∈ F.image f, ∑ x ∈ F.filter (fun x => f x=t),
        (F.filter (fun y => (f y,g y)=(f x,g x))).card := by
      convert! (sum_fiberwise_of_maps_to (s := F) (t := F.image f) (g := f)
        (fun x hx => mem_image_of_mem f hx)
        (fun x => (F.filter (fun y => (f y,g y)=(f x,g x))).card)).symm using 1
      apply sum_congr rfl
      intro x _
      congr 1
      ext y
      simp only [mem_filter]
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [halasz_fiber_energy_rows]
      apply sum_congr rfl
      intro x hx
      have hxt := (mem_filter.mp hx).2
      congr 1
      ext y
      simp only [mem_filter,Prod.mk.injEq]
      rw [hxt]
      tauto
lemma halasz_card_sq_le_fiber_energy {α β : Type*} (F : Finset α) (f : α → β) :
    F.card^2 ≤ (F.image f).card * halaszFiberEnergy F f := by
  have h := sq_sum_le_card_mul_sum_sq (s := F.image f)
    (f := fun t => (F.filter (fun x => f x=t)).card)
  rw [← card_eq_sum_card_image f F] at h
  exact h
theorem halasz_fiber_energy_refine {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ) (B : ℕ)
    (hB : ∀ t ∈ F.image f, ((F.filter (fun x => f x=t)).image g).card ≤ B) :
    halaszFiberEnergy F f ≤ B * halaszFiberEnergy F (fun x => (f x,g x)) := by
  rw [halasz_fiber_energy_partition,mul_sum]
  change (∑ t ∈ F.image f, (F.filter (fun x => f x=t)).card^2) ≤ _
  apply sum_le_sum
  intro t ht
  exact (halasz_card_sq_le_fiber_energy _ g).trans
    (Nat.mul_le_mul_right _ (hB t ht))
lemma halasz_fiber_energy_congr {α β γ : Type*} (F : Finset α)
    (f : α → β) (g : α → γ)
    (h : ∀ x∈F, ∀ y∈F, f y=f x ↔ g y=g x) :
    halaszFiberEnergy F f = halaszFiberEnergy F g := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows]
  apply sum_congr rfl
  intro x hx
  congr 1
  ext y
  simpa only [mem_filter] using and_congr_right (fun hy => h x hx y hy)
lemma halasz_fiber_energy_mono {α β : Type*} {F G : Finset α} (hFG : F⊆G)
    (f : α → β) : halaszFiberEnergy F f ≤ halaszFiberEnergy G f := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows]
  calc
    _ ≤ ∑ x∈F, (G.filter (fun y => f y=f x)).card := by
      apply sum_le_sum
      intro x _
      exact card_le_card (filter_subset_filter _ hFG)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hFG (fun _ _ _ => Nat.zero_le _)
lemma halasz_fiber_energy_product {α β γ : Type*} (F : Finset α) (G : Finset β)
    (g : β → γ) :
    halaszFiberEnergy (F×ˢG) (fun x => (x.1,g x.2)) = F.card * halaszFiberEnergy G g := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows,sum_product]
  have hf (a : α) (ha : a∈F) (b : β) :
      ((F×ˢG).filter (fun y => (y.1,g y.2)=(a,g b))).card =
        (G.filter (fun y => g y=g b)).card := by
    have he : (F×ˢG).filter (fun y => (y.1,g y.2)=(a,g b)) =
        {a}×ˢ(G.filter (fun y => g y=g b)) := by
      ext y
      simp only [mem_filter,mem_product,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hG⟩,he,hg⟩
        exact ⟨he,hG,hg⟩
      · rintro ⟨he,hG,hg⟩
        exact ⟨⟨he ▸ ha,hG⟩,he,hg⟩
    rw [he,card_product,card_singleton,one_mul]
  calc
    _ = ∑ _a∈F, ∑ b∈G, (G.filter (fun y => g y=g b)).card := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b _
      simpa only [filter_congr_decidable] using hf a ha b
    _ = _ := by simp
lemma halasz_fiber_energy_representation {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) :
    halaszFiberEnergy univ f = halaszRepresentationCount f 0 := by
  rw [halasz_fiber_energy_rows]
  unfold halaszRepresentationCount
  rw [show (univ.filter (fun xy : ι × ι => f xy.1-f xy.2=0)) =
      univ.filter (fun xy : ι × ι => f xy.2=f xy.1) by
    ext xy
    simp only [mem_filter,mem_univ,true_and,sub_eq_zero]
    exact eq_comm]
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [← Fintype.sum_prod_type']
  congr 1
  funext x
  by_cases h : f x.2=f x.1 <;> simp [h]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable def halaszFinitePhase {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  ∑ x∈F, halaszVinogradovCharacter (f x) α
lemma halasz_finite_phase_continuous {ι : Type*} {k : ℕ}
    (F : Finset ι) (f : ι → Fin k → ℤ) : Continuous (halaszFinitePhase F f) := by
  exact continuous_finsetSum F (fun x _ => halasz_vinogradov_character_continuous (f x))
lemma halasz_torus_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (f : (Fin k → AddCircle (1:ℝ)) → E) (hf : Continuous f) :
    Integrable f (halaszVinogradovHaar k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem halasz_finite_phase_energy {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) :
    (∫ α, ‖halaszFinitePhase F f α‖^2 ∂halaszVinogradovHaar k) =
      (halaszFiberEnergy F f : ℝ) := by
  have hi (x y : ι) : Integrable (fun α =>
      halaszVinogradovCharacter (f x) α * conj (halaszVinogradovCharacter (f y) α))
      (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  have hc : (∫ α, halaszFinitePhase F f α * conj (halaszFinitePhase F f α)
      ∂halaszVinogradovHaar k) = (halaszFiberEnergy F f : ℂ) := by
    unfold halaszFinitePhase
    simp_rw [map_sum,sum_mul,mul_sum]
    rw [integral_finsetSum F (fun x _ => integrable_finsetSum F (fun y _ => hi x y))]
    simp_rw [integral_finsetSum F (fun y _ => hi _ y),halasz_vinogradov_character_inner]
    rw [halasz_fiber_energy_rows,Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    simp only [sum_boole]
    congr 2
    ext y
    simp only [mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.mul_conj',Complex.ofReal_pow,Complex.ofReal_natCast] using hc
lemma halasz_finite_phase_product {ι κ : Type*} {k : ℕ} (F : Finset ι) (G : Finset κ)
    (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszFinitePhase (F×ˢG) (fun x => f x.1+g x.2) α =
      halaszFinitePhase F f α * halaszFinitePhase G g α := by
  simp only [halaszFinitePhase,sum_product,halasz_vinogradov_character_add,sum_mul,mul_sum]
  rw [sum_comm]
lemma halasz_finite_phase_power {ι : Type*} {k : ℕ} (F : Finset ι)
    (f : ι → Fin k → ℤ) (s : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszFinitePhase (Fintype.piFinset (fun _ : Fin s => F))
        (fun x => ∑ i, f (x i)) α = (halaszFinitePhase F f α)^s := by
  rw [halaszFinitePhase,halaszFinitePhase,sum_pow']
  apply sum_congr rfl
  intro x _
  exact halasz_vinogradov_character_sum univ (fun i => f (x i)) α
theorem halasz_finite_mixed_moment {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (s : ℕ) :
    (∫ α, ‖halaszFinitePhase F f α‖^2 * ‖halaszFinitePhase G g α‖^(2*s)
      ∂halaszVinogradovHaar k) =
      (halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x => f x.1+∑ i, g (x.2 i)) : ℝ) := by
  rw [← halasz_finite_phase_energy]
  apply integral_congr_ae
  filter_upwards [] with α
  rw [halasz_finite_phase_product F (Fintype.piFinset (fun _ : Fin s => G)) f
    (fun x => ∑ i, g (x i)),halasz_finite_phase_power,norm_mul,mul_pow,norm_pow]
  congr 1
  rw [← pow_mul,Nat.mul_comm s 2]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
lemma halasz_torus_geometric_mean {k : ℕ}
    (F G : (Fin k → AddCircle (1:ℝ)) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, 0≤ F x) (hG0 : ∀ x, 0≤ G x)
    {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ<1) :
    (∫ x, (F x)^θ*(G x)^(1-θ) ∂halaszVinogradovHaar k) ≤
      (∫ x, F x ∂halaszVinogradovHaar k)^θ *
        (∫ x, G x ∂halaszVinogradovHaar k)^(1-θ) := by
  have hq0 : 0<1-θ := by linarith
  have hFc : Continuous (fun x => (F x)^θ) :=
    hF.rpow_const (fun x => Or.inr hθ0.le)
  have hGc : Continuous (fun x => (G x)^(1-θ)) :=
    hG.rpow_const (fun x => Or.inr hq0.le)
  have hpq : (1/θ).HolderConjugate (1/(1-θ)) := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact (one_lt_div hθ0).mpr hθ1
    · simp only [one_div,inv_inv]
      ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := halaszVinogradovHaar k) hpq
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hF0 x) _))
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (hG0 x) _))
    (hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hGc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hp (x : Fin k → AddCircle (1:ℝ)) : ((F x)^θ)^(1/θ)=F x := by
    rw [← Real.rpow_mul (hF0 x),mul_one_div_cancel hθ0.ne',Real.rpow_one]
  have hq (x : Fin k → AddCircle (1:ℝ)) : ((G x)^(1-θ))^(1/(1-θ))=G x := by
    rw [← Real.rpow_mul (hG0 x),mul_one_div_cancel hq0.ne',Real.rpow_one]
  simp_rw [hp,hq] at h
  simpa only [one_div,inv_inv] using h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
theorem halasz_holder_integer_power {d k : ℕ} (hk : 2≤ k)
    (A B : (Fin d → AddCircle (1:ℝ)) → ℝ)
    (hA : Continuous A) (hB : Continuous B)
    (hA0 : ∀ x, 0≤ A x) (hB0 : ∀ x, 0≤ B x) :
    (∫ x, (A x)^(1-1/(k:ℝ))*(B x)^(1/(k:ℝ)) ∂halaszVinogradovHaar d)^k ≤
      (∫ x, A x ∂halaszVinogradovHaar d)^(k-1) *
        (∫ x, B x ∂halaszVinogradovHaar d) := by
  have hk0 : (0:ℝ)< k := by exact_mod_cast (by omega : 0< k)
  have hk1 : (1:ℝ)< k := by exact_mod_cast (by omega : 1< k)
  have hθ0 : 0<1-1/(k:ℝ) := by
    have : 1/(k:ℝ)<1 := (div_lt_one hk0).mpr hk1
    linarith
  have hθ1 : 1-1/(k:ℝ)<1 := by
    have := one_div_pos.mpr hk0
    linarith
  have h := halasz_torus_geometric_mean A B hA hB hA0 hB0 hθ0 hθ1
  simp only [sub_sub_cancel] at h
  have hI : 0≤∫ x, (A x)^(1-1/(k:ℝ))*(B x)^(1/(k:ℝ))
      ∂halaszVinogradovHaar d := integral_nonneg (fun x =>
    mul_nonneg (Real.rpow_nonneg (hA0 x) _) (Real.rpow_nonneg (hB0 x) _))
  have hAI : 0≤∫ x, A x ∂halaszVinogradovHaar d := integral_nonneg hA0
  have hBI : 0≤∫ x, B x ∂halaszVinogradovHaar d := integral_nonneg hB0
  have hexp : (1-1/(k:ℝ))*(k:ℝ)=((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤ k)]
    push_cast
    field_simp
  have hpow := pow_le_pow_left₀ hI h k
  rw [mul_pow,← Real.rpow_mul_natCast hAI,← Real.rpow_mul_natCast hBI,
    hexp,one_div_mul_cancel hk0.ne',Real.rpow_natCast,Real.rpow_one] at hpow
  exact hpow
lemma halasz_collision_power_absorb {k : ℕ} (hk : 1≤ k)
    {A B C : ℝ} (hA : 0< A)
    (h : A^k ≤ C^k*A^(k-1)*B) : A≤ C^k*B := by
  have hp : 0< A^(k-1) := pow_pos hA _
  apply le_of_mul_le_mul_right _ hp
  calc
    A*A^(k-1) = A^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ C^k*A^(k-1)*B := h
    _ = (C^k*B)*A^(k-1) := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
theorem halasz_equal_moment_bound {k a b : ℕ} (ha : 0< a) (hb : 0< b)
    (F G : (Fin k → AddCircle (1:ℝ)) → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (he : (∫ x, ‖F x‖^(a+b) ∂halaszVinogradovHaar k) =
      ∫ x, ‖G x‖^(a+b) ∂halaszVinogradovHaar k) :
    (∫ x, ‖F x‖^a * ‖G x‖^b ∂halaszVinogradovHaar k) ≤
      ∫ x, ‖F x‖^(a+b) ∂halaszVinogradovHaar k := by
  let θ : ℝ := a/(a+b)
  have ha0 : (0:ℝ)< a := by exact_mod_cast ha
  have hb0 : (0:ℝ)< b := by exact_mod_cast hb
  have hab0 : (0:ℝ)< a+b := by positivity
  have hθ0 : 0<θ := div_pos ha0 hab0
  have hθ1 : θ<1 := (div_lt_one hab0).mpr (by linarith)
  have hpowF (x : Fin k → AddCircle (1:ℝ)) : (‖F x‖^(a+b))^θ=‖F x‖^a := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have hbal : ((a+b:ℕ):ℝ)*θ=a := by
      dsimp [θ]
      push_cast
      field_simp
    rw [hbal,Real.rpow_natCast]
  have hpowG (x : Fin k → AddCircle (1:ℝ)) : (‖G x‖^(a+b))^(1-θ)=‖G x‖^b := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have hbal : ((a+b:ℕ):ℝ)*(1-θ)=b := by
      dsimp [θ]
      push_cast
      field_simp
      ring
    rw [hbal,Real.rpow_natCast]
  have h := halasz_torus_geometric_mean (fun x => ‖F x‖^(a+b))
    (fun x => ‖G x‖^(a+b)) (hF.norm.pow _) (hG.norm.pow _)
    (fun _ => by positivity) (fun _ => by positivity) hθ0 hθ1
  simp_rw [hpowF,hpowG] at h
  rw [← he] at h
  have hJ : 0≤∫ x, ‖F x‖^(a+b) ∂halaszVinogradovHaar k :=
    integral_nonneg (fun _ => by positivity)
  exact h.trans (by simpa only [add_sub_cancel,Real.rpow_one] using
    Real.le_rpow_add hJ θ (1-θ))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_fiber_energy_image {α β γ : Type*} (F : Finset α)
    (g : α → β) (hg : Set.InjOn g F) (f : β → γ) :
    halaszFiberEnergy (F.image g) f = halaszFiberEnergy F (fun x => f (g x)) := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows,sum_image hg]
  apply sum_congr rfl
  intro x _
  rw [filter_image]
  exact card_image_of_injOn (hg.mono (filter_subset _ _))
lemma halasz_fiber_energy_natCast {α : Type*} {k : ℕ} (F : Finset α)
    (f : α → Fin k → ℕ) :
    halaszFiberEnergy F (fun x j => (f x j : ℤ)) = halaszFiberEnergy F f := by
  apply halasz_fiber_energy_congr
  intro x _ y _
  constructor
  · intro h
    funext j
    exact_mod_cast congrFun h j
  · intro h
    exact congrArg (fun v j => (v j : ℤ)) h
lemma halasz_fiber_energy_transfer {α β γ : Type*} (F : Finset α)
    (g : α → β) (hg : Set.InjOn g F) (u : α → γ) (v : β → γ)
    (hv : ∀ x∈F, v (g x)=u x) :
    halaszFiberEnergy F u = halaszFiberEnergy (F.image g) v := by
  rw [halasz_fiber_energy_image F g hg v]
  apply halasz_fiber_energy_congr
  intro x hx y hy
  rw [hv x hx,hv y hy]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def halaszPrimePowerReduction (p r : ℕ) :
    ZMod (p^(r+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : r+1≠0)) (ZMod p)
lemma halasz_prime_power_unit_iff {p r : ℕ} [Fact p.Prime] (z : ZMod (p^(r+1))) :
    IsUnit z ↔ halaszPrimePowerReduction p r z≠0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hz : (z.val : ZMod (p^(r+1))) = z := ZMod.natCast_zmod_val z
  calc
    IsUnit z ↔ IsUnit (z.val : ZMod (p^(r+1))) := by rw [hz]
    _ ↔ ¬p∣z.val := ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)
    _ ↔ halaszPrimePowerReduction p r z≠0 := by
      have he : halaszPrimePowerReduction p r z = (z.val:ZMod p) := by
        calc
          _ = halaszPrimePowerReduction p r (z.val:ZMod (p^(r+1))) := congrArg _ hz.symm
          _ = _ := map_natCast _ _
      rw [he]
      exact (ZMod.natCast_eq_zero_iff _ _).not.symm
theorem halasz_prime_power_split_roots {p r k : ℕ} [Fact p.Prime]
    (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (z : ZMod (p^(r+1))) (hz : ∏ i, (z-x i)=0) : ∃ i, z=x i := by
  classical
  let φ := halaszPrimePowerReduction p r
  have hred : ∏ i, (φ z-φ (x i))=0 := by
    simpa only [map_prod,map_sub,map_zero] using congrArg φ hz
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hred
  have hi' : φ z=φ (x i) := sub_eq_zero.mp hi
  have hu : IsUnit (∏ j ∈ (univ:Finset (Fin k)).erase i, (z-x j)) := by
    apply IsUnit.prod_iff.mpr
    intro j hj
    apply (halasz_prime_power_unit_iff _).mpr
    change φ (z-x j)≠0
    rw [map_sub,hi',sub_ne_zero]
    intro he
    exact (mem_erase.mp hj).1 (hx he).symm
  have hfactor : (z-x i)*(∏ j ∈ (univ:Finset (Fin k)).erase i, (z-x j))=0 := by
    rw [mul_prod_erase univ (fun j => z-x j) (mem_univ i)]
    exact hz
  exact ⟨i,sub_eq_zero.mp (hu.mul_left_eq_zero.mp hfactor)⟩
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MvPolynomial
lemma halasz_unit_power_sums_esymm {R : Type*} [CommRing R] {s : ℕ}
    (x y : Fin s → R)
    (hu : ∀ j : ℕ, 1≤ j → j≤ s → IsUnit (j:R))
    (hp : ∀ j : ℕ, 1≤ j → j≤ s → ∑ i, x i^j=∑ i, y i^j) :
    ∀ k : ℕ, k≤ s → eval x (esymm (Fin s) R k)=eval y (esymm (Fin s) R k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hks
    by_cases hk : k=0
    · subst k
      simp
    have he (a : ℕ × ℕ) (ha : a∈(antidiagonal k).filter (fun a => a.1< k)) :
        eval x ((-1: MvPolynomial (Fin s) R)^a.1 * esymm (Fin s) R a.1 * psum (Fin s) R a.2) =
          eval y ((-1: MvPolynomial (Fin s) R)^a.1 * esymm (Fin s) R a.1 * psum (Fin s) R a.2) := by
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      have hab : a.1+a.2=k := mem_antidiagonal.mp ha
      have hj := hp a.2 (by omega) (by omega)
      have hi := ih a.1 hak (by omega)
      simp only [map_mul,map_pow,map_neg,map_one]
      rw [hi]
      have hs : eval x (psum (Fin s) R a.2)=eval y (psum (Fin s) R a.2) := by
        simpa [psum] using hj
      rw [hs]
    have hsum := sum_congr rfl he
    have hx := congrArg (eval x) (mul_esymm_eq_sum (Fin s) R k)
    have hy := congrArg (eval y) (mul_esymm_eq_sum (Fin s) R k)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hx hy
    apply (hu k (by omega) hks).mul_right_inj.mp
    rw [hx,hy]
    simpa only [map_mul,map_pow,map_neg,map_one] using
      congrArg (fun z : R => (-1:R)^(k+1)*z) hsum
theorem halasz_unit_power_sums_product {R : Type*} [CommRing R] {s : ℕ}
    (x y : Fin s → R)
    (hu : ∀ j : ℕ, 1≤ j → j≤ s → IsUnit (j:R))
    (hp : ∀ j : ℕ, 1≤ j → j≤ s → ∑ i, x i^j=∑ i, y i^j) :
    (∏ i, (Polynomial.X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.X-Polynomial.C (y i)) := by
  classical
  let a : Multiset R := univ.val.map x
  let b : Multiset R := univ.val.map y
  have ha : a.card=s := by simp [a]
  have hb : b.card=s := by simp [b]
  have he : ∀ k : ℕ, a.esymm k=b.esymm k := by
    intro k
    by_cases hk : k≤ s
    · have hx := aeval_esymm_eq_multiset_esymm (Fin s) R k x
      have hy := aeval_esymm_eq_multiset_esymm (Fin s) R k y
      rw [aeval_eq_eval] at hx hy
      exact hx.symm.trans ((halasz_unit_power_sums_esymm x y hu hp k hk).trans hy)
    · rw [Multiset.esymm_of_card_lt (by omega : a.card< k),
        Multiset.esymm_of_card_lt (by omega : b.card< k)]
  have hprod : (a.map (fun t => Polynomial.X-Polynomial.C t)).prod =
      (b.map (fun t => Polynomial.X-Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,ha,hb]
    apply sum_congr rfl
    intro k _
    rw [he k]
  simpa only [a,b,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using hprod
theorem halasz_prime_power_power_sums_product {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (x y : Fin k → ZMod (p^(r+1)))
    (hp : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) :
    (∏ i, (Polynomial.X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.X-Polynomial.C (y i)) := by
  apply halasz_unit_power_sums_product x y _ hp
  intro j hj hjk
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega)).mpr
  exact Nat.not_dvd_of_pos_of_lt hj (hjk.trans_lt hkp)
theorem halasz_prime_power_solution_mem {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (x y : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (hp : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) (i : Fin k) :
    ∃ j, y i=x j := by
  have hpoly := halasz_prime_power_power_sums_product hkp x y hp
  have he := congrArg (Polynomial.eval (y i)) hpoly
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at he
  have hy : ∏ j, (y i-y j)=0 := prod_eq_zero (mem_univ i) (sub_self _)
  exact halasz_prime_power_split_roots x hx (y i) (he.trans hy)
theorem halasz_prime_power_solution_count {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (F : Finset (Fin k → ZMod (p^(r+1))))
    (hF : ∀ y∈F, ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) :
    F.card ≤ k^k := by
  classical
  let S : Finset (ZMod (p^(r+1))) := univ.image x
  have hs : S.card≤ k := (card_image_le).trans_eq (card_fin k)
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro y hy
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨j,hj⟩ := halasz_prime_power_solution_mem hkp x y hx (hF y hy) i
    exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  calc
    F.card ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := card_le_card hsub
    _ = S.card^k := by simp
    _ ≤ k^k := Nat.pow_le_pow_left hs k
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Polynomial
theorem halasz_power_sums_of_polynomial_sums {R : Type*} [CommRing R] {k : ℕ}
    (P : Fin k → R[X]) (x y : Fin k → R)
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (hsum : ∀ i, ∑ j, (P i).eval (x j)=∑ j, (P i).eval (y j)) :
    ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjk
    let l : Fin k := ⟨j-1,by omega⟩
    let Q := P l
    have hd : Q.natDegree < j+1 := by
      exact Nat.lt_succ_of_le (by
        simpa only [Q,l,Nat.sub_add_cancel hj] using hdeg l)
    have heval (z : Fin k → R) :
        (∑ i, Q.eval (z i)) = ∑ m ∈ range (j+1), Q.coeff m*(∑ i, z i^m) := by
      simp_rw [Polynomial.eval_eq_sum_range' hd]
      rw [sum_comm]
      simp_rw [← mul_sum]
    have hs := hsum l
    change (∑ i, Q.eval (x i)) = ∑ i, Q.eval (y i) at hs
    rw [heval,heval,sum_range_succ,sum_range_succ] at hs
    have hsmall : (∑ m ∈ range j, Q.coeff m*(∑ i, x i^m)) =
        ∑ m ∈ range j, Q.coeff m*(∑ i, y i^m) := by
      apply sum_congr rfl
      intro m hm
      have hmj := mem_range.mp hm
      by_cases hm0 : m=0
      · simp [hm0]
      · rw [ih m hmj (by omega) (by omega)]
    rw [hsmall] at hs
    have hu : IsUnit (Q.coeff j) := by
      simpa only [Q,l,Nat.sub_add_cancel hj] using hunit l
    exact hu.mul_right_inj.mp (add_left_cancel hs)
theorem halasz_prime_power_polynomial_count {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (x : Fin k → ZMod (p^(r+1)))
    (hx : Function.Injective (fun i => halaszPrimePowerReduction p r (x i)))
    (F : Finset (Fin k → ZMod (p^(r+1))))
    (hF : ∀ y∈F, ∀ i, ∑ j, (P i).eval (x j)=∑ j, (P i).eval (y j)) :
    F.card ≤ k^k := by
  apply halasz_prime_power_solution_count hkp x hx F
  intro y hy
  exact halasz_power_sums_of_polynomial_sums P x y hdeg hunit (hF y hy)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_residue_fiber_card {n m a : ℕ} (hn : 0< n) (F : Finset ℕ)
    (hbound : ∀ x∈F, x< n*m) (hmod : ∀ x∈F, x%n=a) : F.card≤ m := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => x/n) (F:Set ℕ) := by
    intro x hx y hy he
    change x/n=y/n at he
    calc
      x = x%n+n*(x/n) := (Nat.mod_add_div x n).symm
      _ = y%n+n*(y/n) := by rw [hmod x hx,hmod y hy,he]
      _ = y := Nat.mod_add_div y n
  have hsub : F.image (fun x => x/n) ⊆ range m := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
      (by simpa only [Nat.mul_comm] using hbound x hx))
  calc
    F.card = (F.image (fun x => x/n)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range m).card := card_le_card hsub
    _ = m := card_range m
lemma halasz_prime_power_residue_card {p r j a : ℕ} [Fact p.Prime] (hj : j≤ r+1)
    (F : Finset (ZMod (p^(r+1))))
    (hmod : ∀ z∈F, z.val%(p^j)=a) : F.card≤ p^(r+1-j) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsize : p^j*p^(r+1-j)=p^(r+1) := by rw [← pow_add,Nat.add_sub_of_le hj]
  have hb : ∀ z∈F.image ZMod.val, z< p^j*p^(r+1-j) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    rw [hsize]
    exact ZMod.val_lt w
  have hm : ∀ z∈F.image ZMod.val, z%(p^j)=a := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact hmod w hw
  calc
    F.card = (F.image ZMod.val).card :=
      (card_image_of_injective F (ZMod.val_injective (p^(r+1)))).symm
    _ ≤ p^(r+1-j) := halasz_residue_fiber_card (pow_pos hp.pos _) _ hb hm
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Polynomial
theorem halasz_mixed_congruence_count {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ i, (P i).natDegree ≤ i.val+1)
    (hunit : ∀ i, IsUnit ((P i).coeff (i.val+1)))
    (F : Finset (Fin k → ZMod (p^(r+1)))) (b : Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun i => halaszPrimePowerReduction p r (x i)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (x i)).val % (p^(min (j.val+1) (r+1))) = b j) :
    F.card ≤ k^k * ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)) := by
  classical
  let T : (Fin k → ZMod (p^(r+1))) → (Fin k → ZMod (p^(r+1))) :=
    fun x j => ∑ i, (P j).eval (x i)
  let S := F.image T
  let R : Fin k → Finset (ZMod (p^(r+1))) := fun j => F.image (fun x => T x j)
  have hR (j : Fin k) : (R j).card ≤ p^(r+1-min (j.val+1) (r+1)) := by
    apply halasz_prime_power_residue_card (Nat.min_le_right _ _) (R j)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hmod x hx j
  have hS : S ⊆ Fintype.piFinset R := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_image.mpr ⟨x,hx,rfl⟩
  have hcardS : S.card ≤ ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)) := by
    calc
      S.card ≤ (Fintype.piFinset R).card := card_le_card hS
      _ = ∏ j, (R j).card := Fintype.card_piFinset R
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => hR j)
  have hfiber (t : Fin k → ZMod (p^(r+1))) :
      (F.filter (fun y => T y=t)).card ≤ k^k := by
    let B := F.filter (fun y => T y=t)
    change B.card ≤ k^k
    by_cases hB : B.Nonempty
    · obtain ⟨w,hw⟩ := hB
      apply halasz_prime_power_polynomial_count hkp P hdeg hunit w
        (hnonsing w (mem_filter.mp hw).1) B
      intro y hy j
      have he : T w=T y := (mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm
      exact congrFun he j
    · simp only [not_nonempty_iff_eq_empty.mp hB,card_empty]
      exact Nat.zero_le _
  calc
    F.card = ∑ t∈S, (F.filter (fun y => T y=t)).card := card_eq_sum_card_image T F
    _ ≤ ∑ _t∈S, k^k := sum_le_sum (fun t _ => hfiber t)
    _ = S.card*k^k := by simp
    _ ≤ (∏ j : Fin k, p^(r+1-min (j.val+1) (r+1)))*k^k :=
      Nat.mul_le_mul_right _ hcardS
    _ = _ := Nat.mul_comm _ _
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_congruence_exponent_sum {r k : ℕ} (hrk : r≤ k) :
    (∑ j∈range k, (r-min (j+1) r)) = r*(r-1)/2 := by
  have hcut : (∑ j∈range r, (r-min (j+1) r)) =
      ∑ j∈range k, (r-min (j+1) r) := by
    apply sum_subset (range_mono hrk)
    intro j _ hj
    have hh : r≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
    rw [Nat.min_eq_right (by omega),Nat.sub_self]
  rw [← hcut]
  calc
    _ = ∑ j∈range r, (r-1-j) := by
      apply sum_congr rfl
      intro j hj
      have hjr := mem_range.mp hj
      omega
    _ = ∑ j∈range r, j := sum_range_reflect (fun j => j) r
    _ = _ := sum_range_id r
theorem halasz_congruence_digit_product {p r k : ℕ} (hrk : r≤ k) :
    (∏ j : Fin k, p^(r-min (j.val+1) r)) = p^(r*(r-1)/2) := by
  rw [prod_pow_eq_pow_sum]
  congr 1
  simpa only [← Fin.sum_univ_eq_sum_range] using halasz_congruence_exponent_sum hrk
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Polynomial
open scoped Classical
theorem halasz_mixed_congruence_energy {ι : Type*} {p r k : ℕ} [Fact p.Prime]
    (hkp : k< p) (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ j, (P j).natDegree≤ j.val+1)
    (hunit : ∀ j, IsUnit ((P j).coeff (j.val+1)))
    (F : Finset ι) (z : ι → Fin k → ZMod (p^(r+1)))
    (f : ι → Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun j => halaszPrimePowerReduction p r (z x j)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (z x i)).val % p^(min (j.val+1) (r+1)) =
        f x j % p^(min (j.val+1) (r+1))) :
    halaszFiberEnergy F f ≤
      (k^k * ∏ j : Fin k, p^(r+1-min (j.val+1) (r+1))) *
        halaszFiberEnergy F (fun x => (f x,z x)) := by
  apply halasz_fiber_energy_refine
  intro t _
  convert! halasz_mixed_congruence_count hkp P hdeg hunit
    ((F.filter (fun x => f x=t)).image z)
    (fun j => t j % p^(min (j.val+1) (r+1))) ?_ ?_ using 1
  · congr 1
    ext y
    simp
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hnonsing x (mem_filter.mp hx).1
  · intro y hy j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hmod x (mem_filter.mp hx).1 j,(mem_filter.mp hx).2]
theorem halasz_mixed_congruence_energy_triangular {ι : Type*} {p r k : ℕ}
    [Fact p.Prime] (hkp : k< p) (hrk : r+1≤ k)
    (P : Fin k → (ZMod (p^(r+1)))[X])
    (hdeg : ∀ j, (P j).natDegree≤ j.val+1)
    (hunit : ∀ j, IsUnit ((P j).coeff (j.val+1)))
    (F : Finset ι) (z : ι → Fin k → ZMod (p^(r+1)))
    (f : ι → Fin k → ℕ)
    (hnonsing : ∀ x∈F, Function.Injective
      (fun j => halaszPrimePowerReduction p r (z x j)))
    (hmod : ∀ x∈F, ∀ j,
      (∑ i, (P j).eval (z x i)).val % p^(min (j.val+1) (r+1)) =
        f x j % p^(min (j.val+1) (r+1))) :
    halaszFiberEnergy F f ≤
      (k^k * p^((r+1)*r/2)) * halaszFiberEnergy F (fun x => (f x,z x)) := by
  have h := halasz_mixed_congruence_energy hkp P hdeg hunit F z f hnonsing hmod
  rw [halasz_congruence_digit_product hrk] at h
  simpa only [Nat.add_sub_cancel] using h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Polynomial
open scoped Classical
def halaszNatPowerFrequency {s N : ℕ} (k : ℕ) (x : Fin s → Fin N) : Fin k → ℕ :=
  fun j => ∑ i, ((x i).val+1)^(j.val+1)
def halaszLongResidues {s k N Q : ℕ} (p r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ZMod (p^(r+1)) :=
  fun i => ((x.1 i).val+1:ℕ)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_nat_power_frequency_eq {s k N : ℕ} (x y : Fin s → Fin N) :
    halaszNatPowerFrequency k y = halaszNatPowerFrequency k x ↔
      y ∈ halaszVinogradovFiber x k := by
  rw [mem_halaszVinogradovFiber]
  constructor
  · intro h j hj
    have hj1 := (mem_Icc.mp hj).1
    have hjk := (mem_Icc.mp hj).2
    have he := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simpa only [halaszNatPowerFrequency,Nat.sub_add_cancel hj1] using he.symm
  · intro h
    funext j
    exact (h (j.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).symm
lemma halasz_nat_power_energy (s k N : ℕ) :
    halaszFiberEnergy (univ : Finset (Fin s → Fin N)) (halaszNatPowerFrequency k) =
      halaszVinogradovCount s k N := by
  rw [halasz_fiber_energy_rows,halaszVinogradovCount]
  apply sum_congr rfl
  intro x _
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and,halasz_nat_power_frequency_eq]
lemma halasz_long_residues_injective {s k N Q p r : ℕ} (hN : N< p^(r+1))
    (x y : (Fin k → Fin N) × (Fin s → Fin Q))
    (h : halaszLongResidues p r x = halaszLongResidues p r y) : x.1=y.1 := by
  funext i
  apply Fin.ext
  have he := congrArg ZMod.val (congrFun h i)
  have hx : (x.1 i).val+1< p^(r+1) := lt_of_le_of_lt (by omega) hN
  have hy : (y.1 i).val+1< p^(r+1) := lt_of_le_of_lt (by omega) hN
  simp only [halaszLongResidues,ZMod.val_natCast_of_lt hx,
    ZMod.val_natCast_of_lt hy] at he
  omega
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def halaszScaledPolynomial (k N : ℕ) (m : ℤ)
    (α : Fin k → AddCircle (1:ℝ)) : ℂ :=
  halaszFinitePhase (univ : Finset (Fin N))
    (fun x j => m*((x.val+1)^(j.val+1):ℕ)) α
lemma halasz_scaled_polynomial_continuous (k N : ℕ) (m : ℤ) :
    Continuous (halaszScaledPolynomial k N m) := halasz_finite_phase_continuous _ _
theorem halasz_scaled_moment (s k N : ℕ) (m : ℤ) (hm : m≠0) :
    (∫ α, ‖halaszScaledPolynomial k N m α‖^(2*s) ∂halaszVinogradovHaar k) =
      (halaszVinogradovCount s k N:ℝ) := by
  let f (x : Fin N) : Fin k → ℤ := fun j => m*((x.val+1)^(j.val+1):ℕ)
  let A := Fintype.piFinset (fun _ : Fin s => (univ : Finset (Fin N)))
  have h := halasz_finite_phase_energy A (fun x => ∑ i, f (x i))
  have hp (α : Fin k → AddCircle (1:ℝ)) :
      halaszFinitePhase A (fun x => ∑ i, f (x i)) α =
        (halaszScaledPolynomial k N m α)^s :=
    halasz_finite_phase_power univ f s α
  simp_rw [hp,norm_pow,← pow_mul,Nat.mul_comm s 2] at h
  have he : halaszFiberEnergy A (fun x => ∑ i, f (x i)) =
      halaszVinogradovCount s k N := by
    change halaszFiberEnergy (univ : Finset (Fin s → Fin N)) _ = _
    rw [← halasz_nat_power_energy s k N]
    apply halasz_fiber_energy_congr
    intro x _ y _
    constructor
    · intro hxy
      funext j
      have hj := congrFun hxy j
      simp only [Finset.sum_apply,f,← mul_sum,← Nat.cast_sum] at hj
      have hc := mul_left_cancel₀ hm hj
      exact_mod_cast hc
    · intro hxy
      funext j
      simp only [Finset.sum_apply,f,← mul_sum,← Nat.cast_sum]
      exact congrArg (fun t : ℕ => m*(t:ℤ)) (congrFun hxy j)
  rwa [he] at h
theorem halasz_scaled_mixed_moment {a b : ℕ} (ha : 0< a) (hb : 0< b)
    (k N : ℕ) (m : ℤ) (hm : m≠0) :
    (∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*a) *
      ‖halaszScaledPolynomial k N m α‖^(2*b) ∂halaszVinogradovHaar k) ≤
        (halaszVinogradovCount (a+b) k N : ℝ) := by
  have hF : Continuous (halaszVinogradovPolynomial k N) :=
    halasz_finite_phase_continuous _ _
  have h := halasz_equal_moment_bound (a := 2*a) (b := 2*b)
    (Nat.mul_pos (by decide : 0<2) ha) (Nat.mul_pos (by decide : 0<2) hb) (halaszVinogradovPolynomial k N)
    (halaszScaledPolynomial k N m) hF (halasz_scaled_polynomial_continuous k N m)
    (by rw [← Nat.mul_add,halasz_vinogradov_real_moment,halasz_scaled_moment _ _ _ _ hm])
  rwa [← Nat.mul_add,halasz_vinogradov_real_moment] at h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
lemma halasz_torus_cauchy {d : ℕ}
    (F G : (Fin d → AddCircle (1:ℝ)) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ x, 0≤ F x) (hG0 : ∀ x, 0≤ G x) :
    (∫ x, F x*G x ∂halaszVinogradovHaar d)^2 ≤
      (∫ x, (F x)^2 ∂halaszVinogradovHaar d) *
        (∫ x, (G x)^2 ∂halaszVinogradovHaar d) := by
  have h := halasz_holder_integer_power (by omega : 2≤2)
    (fun x => (F x)^2) (fun x => (G x)^2)
    (hF.pow 2) (hG.pow 2) (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  have hs (x : ℝ) (hx : 0≤ x) : (x^2)^(1/(2:ℝ))=x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  norm_num only [Nat.cast_ofNat,show (1:ℝ)-1/2=1/2 by norm_num,
    hs _ (hF0 _),hs _ (hG0 _),Nat.reduceSub,pow_one] at h
  exact h
lemma halasz_collision_interpoland {s k : ℕ} (hk : 2≤ k)
    {f g : ℝ} (hf : 0≤ f) (hg : 0≤ g) :
    (f^(2*(s+k)))^(1-1/(k:ℝ)) *
        (f^(2*s)*g^k)^(1/(k:ℝ)) = f^(2*(s+k)-2)*g := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (by omega : k≠0)
  have he : ((2*(s+k):ℕ):ℝ)*(1-1/(k:ℝ)) + ((2*s:ℕ):ℝ)*(1/(k:ℝ)) =
      ((2*(s+k)-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2≤2*(s+k))]
    push_cast
    field_simp
    ring
  rw [Real.mul_rpow (pow_nonneg hf _) (pow_nonneg hg _)]
  simp only [← Real.rpow_natCast,← Real.rpow_mul hf,← Real.rpow_mul hg]
  rw [← mul_assoc,← Real.rpow_add' hf]
  · rw [he,mul_one_div_cancel hk0,Real.rpow_one,Real.rpow_natCast]
  · rw [he]
    exact_mod_cast (by omega : 2*(s+k)-2≠0)
noncomputable def halaszCollisionMoment (s k N : ℕ) : ℝ :=
  ∫ α, ‖halaszVinogradovPolynomial k N α‖^(2*(s+k)-2) *
    ‖halaszScaledPolynomial k N 2 α‖ ∂halaszVinogradovHaar k
theorem halasz_collision_moment_bound {s k : ℕ} (hs : 0< s) (hk : 2≤ k) (N : ℕ) :
    (halaszCollisionMoment s k N)^(2*k) ≤
      (halaszVinogradovCount (s+k) k N:ℝ)^(2*k-1) *
        (halaszVinogradovCount s k N:ℝ) := by
  let F := fun α => ‖halaszVinogradovPolynomial k N α‖
  let G := fun α => ‖halaszScaledPolynomial k N 2 α‖
  have hF : Continuous F := (halasz_finite_phase_continuous _ _).norm
  have hG : Continuous G := (halasz_scaled_polynomial_continuous k N 2).norm
  have hF0 : ∀ α, 0≤ F α := fun _ => norm_nonneg _
  have hG0 : ∀ α, 0≤ G α := fun _ => norm_nonneg _
  let B := fun α => (F α)^(2*s)*(G α)^k
  have hB : Continuous B := (hF.pow _).mul (hG.pow _)
  have hB0 : ∀ α, 0≤ B α := fun α => mul_nonneg (pow_nonneg (hF0 α) _)
    (pow_nonneg (hG0 α) _)
  have hI := halasz_holder_integer_power hk (fun α => (F α)^(2*(s+k))) B
    (hF.pow _) hB (fun α => pow_nonneg (hF0 α) _) hB0
  have heq (α : Fin k → AddCircle (1:ℝ)) :
      ((F α)^(2*(s+k)))^(1-1/(k:ℝ))*(B α)^(1/(k:ℝ)) =
        (F α)^(2*(s+k)-2)*G α :=
    halasz_collision_interpoland hk (hF0 α) (hG0 α)
  simp_rw [heq] at hI
  change (halaszCollisionMoment s k N)^k ≤ _ at hI
  rw [halasz_vinogradov_real_moment] at hI
  have hC := halasz_torus_cauchy (fun α => (F α)^s*(G α)^k)
    (fun α => (F α)^s) ((hF.pow _).mul (hG.pow _)) (hF.pow _)
    (fun α => mul_nonneg (pow_nonneg (hF0 α) _) (pow_nonneg (hG0 α) _))
    (fun α => pow_nonneg (hF0 α) _)
  have hprod (α : Fin k → AddCircle (1:ℝ)) :
      ((F α)^s*(G α)^k)*(F α)^s=B α := by dsimp [B]; ring
  simp_rw [hprod,mul_pow,← pow_mul,Nat.mul_comm s 2,Nat.mul_comm k 2] at hC
  rw [halasz_vinogradov_real_moment] at hC
  have hM := halasz_scaled_mixed_moment hs (by omega : 0< k) k N 2 (by norm_num)
  have hC' : (∫ α, B α ∂halaszVinogradovHaar k)^2 ≤
      (halaszVinogradovCount (s+k) k N:ℝ)*(halaszVinogradovCount s k N:ℝ) :=
    hC.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))
  have hpow := pow_le_pow_left₀ (pow_nonneg
    (integral_nonneg (fun α => mul_nonneg (pow_nonneg (hF0 α) _) (hG0 α))) _) hI 2
  rw [mul_pow] at hpow
  have h := hpow.trans (mul_le_mul_of_nonneg_left hC'
    (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
  rw [← pow_mul,← pow_mul,← mul_assoc,← pow_succ,
    show k*2=2*k by omega,show (k-1)*2+1=2*k-1 by omega] at h
  exact h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable def halaszCrossCount {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) : ℕ :=
  ((F×ˢG).filter (fun x => f x.1=g x.2)).card
theorem halasz_cross_integral {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) :
    (∫ α, halaszFinitePhase F f α * conj (halaszFinitePhase G g α)
      ∂halaszVinogradovHaar k) = (halaszCrossCount F G f g:ℂ) := by
  have hi (x : ι) (y : κ) : Integrable (fun α =>
      halaszVinogradovCharacter (f x) α * conj (halaszVinogradovCharacter (g y) α))
      (halaszVinogradovHaar k) := by
    simp_rw [← halasz_vinogradov_character_neg,← halasz_vinogradov_character_add]
    exact halasz_vinogradov_character_integrable _
  unfold halaszFinitePhase
  simp_rw [map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum F (fun x _ => integrable_finsetSum G (fun y _ => hi x y))]
  simp_rw [integral_finsetSum G (fun y _ => hi _ y),halasz_vinogradov_character_inner]
  simp only [halaszCrossCount,card_eq_sum_ones,sum_filter,sum_product,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem halasz_cross_count_bound {ι κ : Type*} {k : ℕ}
    (F : Finset ι) (G : Finset κ) (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) :
    (halaszCrossCount F G f g:ℝ) ≤
      ∫ α, ‖halaszFinitePhase F f α‖ * ‖halaszFinitePhase G g α‖
        ∂halaszVinogradovHaar k := by
  have h := norm_integral_le_integral_norm
    (fun α => halaszFinitePhase F f α * conj (halaszFinitePhase G g α))
    (μ := halaszVinogradovHaar k)
  rw [halasz_cross_integral,Complex.norm_natCast] at h
  simpa only [norm_mul,Complex.norm_conj] using h
def halaszRepeatedFrequency (n k N : ℕ) (x : Fin N × (Fin n → Fin N)) : Fin k → ℤ :=
  fun j => 2*((x.1.val+1)^(j.val+1):ℕ)+halaszVinogradovFrequency k x.2 j
noncomputable def halaszRepeatedCount (n k N : ℕ) : ℕ :=
  halaszCrossCount univ univ (halaszRepeatedFrequency n k N)
    (halaszVinogradovFrequency (s := n+2) (N := N) k)
lemma halasz_repeated_phase (n k N : ℕ) (α : Fin k → AddCircle (1:ℝ)) :
    halaszFinitePhase univ (halaszRepeatedFrequency n k N) α =
      halaszScaledPolynomial k N 2 α * (halaszVinogradovPolynomial k N α)^n := by
  let f (x : Fin N) : Fin k → ℤ := fun j => 2*((x.val+1)^(j.val+1):ℕ)
  let g (x : Fin N) : Fin k → ℤ := fun j => ((x.val+1)^(j.val+1):ℕ)
  have h := halasz_finite_phase_product (univ : Finset (Fin N))
    (Fintype.piFinset (fun _ : Fin n => (univ : Finset (Fin N)))) f
    (fun x => ∑ i, g (x i)) α
  rw [halasz_finite_phase_power] at h
  have hf : (fun x : Fin N × (Fin n → Fin N) => f x.1+∑ i, g (x.2 i)) =
      halaszRepeatedFrequency n k N := by
    funext x j
    simp only [Pi.add_apply,Finset.sum_apply,halaszRepeatedFrequency,
      halaszVinogradovFrequency,f,g]
  rw [hf] at h
  simpa only [Fintype.piFinset_univ,univ_product_univ,halaszScaledPolynomial,
    halaszVinogradovPolynomial,halaszFinitePhase,f,g] using h
theorem halasz_repeated_count_bound {s k : ℕ} (hk : 2≤ k) (N : ℕ) :
    (halaszRepeatedCount (s+k-2) k N:ℝ) ≤ halaszCollisionMoment s k N := by
  have hn : s+k-2+2=s+k := by omega
  have h := halasz_cross_count_bound (univ : Finset (Fin N × (Fin (s+k-2) → Fin N)))
    (univ : Finset (Fin (s+k-2+2) → Fin N)) (halaszRepeatedFrequency (s+k-2) k N)
    (halaszVinogradovFrequency k)
  simp_rw [halasz_repeated_phase,show ∀ α, halaszFinitePhase univ
      (halaszVinogradovFrequency (s := s+k-2+2) (N := N) k) α =
        (halaszVinogradovPolynomial k N α)^(s+k-2+2) by
    intro α
    exact (halasz_vinogradov_power_expand _ _ _ α).symm,
    norm_mul,norm_pow] at h
  change (halaszRepeatedCount (s+k-2) k N:ℝ) ≤ _ at h
  convert! h using 1
  unfold halaszCollisionMoment
  apply integral_congr_ae
  filter_upwards [] with α
  rw [mul_comm,mul_assoc,← pow_add]
  congr 2
  omega
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_equiv_two_points {α : Type*} [DecidableEq α]
    {a b i j : α} (hab : a≠b) (hij : i≠j) :
    ∃ e : Equiv.Perm α, e a=i ∧ e b=j := by
  let e := Equiv.swap a i
  have hea : e a=i := Equiv.swap_apply_left _ _
  have hne : a≠e.symm j := by
    intro h
    apply hij
    calc
      i = e a := hea.symm
      _ = e (e.symm j) := congrArg e h
      _ = j := e.apply_symm_apply j
  refine ⟨e.setValue b j,?_,Equiv.setValue_eq _ _ _⟩
  change e (Equiv.swap b (e.symm j) a)=i
  rw [Equiv.swap_apply_of_ne_of_ne hab hne,hea]
lemma halasz_frequency_permute {n k N : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → Fin N) :
    halaszVinogradovFrequency k (x ∘ e)=halaszVinogradovFrequency k x := by
  funext j
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)
def halaszRepeatTuple {n N : ℕ} (a : Fin N) (x : Fin n → Fin N) :
    Fin (n+2) → Fin N := Fin.cons a (Fin.cons a x)
lemma halasz_repeat_tuple_frequency {n k N : ℕ} (a : Fin N) (x : Fin n → Fin N) :
    halaszVinogradovFrequency k (halaszRepeatTuple a x)=
      halaszRepeatedFrequency n k N (a,x) := by
  funext j
  simp only [halaszVinogradovFrequency,halaszRepeatTuple,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,halaszRepeatedFrequency]
  ring
noncomputable def halaszPairCollision (n k N : ℕ) (i j : Fin (n+2)) :
    Finset ((Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) :=
  univ.filter (fun xy => xy.1 i=xy.1 j ∧
    halaszVinogradovFrequency k xy.1=halaszVinogradovFrequency k xy.2)
lemma halasz_repeat_recover {n N : ℕ} (x : Fin (n+2) → Fin N) (hx : x 0=x 1) :
    halaszRepeatTuple (x 0) (fun a : Fin n => x a.succ.succ)=x := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun c => ?_) b
    · exact hx
    · rfl
lemma halasz_canonical_collision_bound (n k N : ℕ) :
    (halaszPairCollision n k N 0 1).card ≤ halaszRepeatedCount n k N := by
  let f (xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) :=
    ((xy.1 0,fun a : Fin n => xy.1 a.succ.succ),xy.2)
  let T : Finset ((Fin N × (Fin n → Fin N)) × (Fin (n+2) → Fin N)) :=
    univ.filter (fun x => halaszRepeatedFrequency n k N x.1=halaszVinogradovFrequency k x.2)
  have hmap : Set.MapsTo f (halaszPairCollision n k N 0 1) T := by
    intro xy hxy
    obtain ⟨hc,hv⟩ := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change halaszRepeatedFrequency n k N (xy.1 0,fun a => xy.1 a.succ.succ) = _
    rw [← halasz_repeat_tuple_frequency,halasz_repeat_recover xy.1 hc]
    exact hv
  have hinj : Set.InjOn f (halaszPairCollision n k N 0 1) := by
    intro xy hxy uv huv heq
    have hc := (mem_filter.mp hxy).2.1
    have hd := (mem_filter.mp huv).2.1
    have ha := congrArg (fun z => z.1.1) heq
    have ht := congrArg (fun z => z.1.2) heq
    have hy := congrArg Prod.snd heq
    change xy.1 0=uv.1 0 at ha
    change (fun a : Fin n => xy.1 a.succ.succ)=
      (fun a : Fin n => uv.1 a.succ.succ) at ht
    change xy.2=uv.2 at hy
    apply Prod.ext _ hy
    rw [← halasz_repeat_recover xy.1 hc,← halasz_repeat_recover uv.1 hd]
    exact congrArg₂ halaszRepeatTuple ha ht
  have h := card_le_card_of_injOn f hmap hinj
  simpa only [T,halaszRepeatedCount,halaszCrossCount,univ_product_univ] using h
theorem halasz_pair_collision_bound {n k N : ℕ} (i j : Fin (n+2)) (hij : i≠j) :
    (halaszPairCollision n k N i j).card ≤ halaszRepeatedCount n k N := by
  obtain ⟨e,he0,he1⟩ := halasz_equiv_two_points
    (show (0 : Fin (n+2))≠1 by
      intro h
      have h' : (0:ℕ)=1 := congrArg Fin.val h
      omega) hij
  let f (xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N)) := (xy.1 ∘ e,xy.2)
  apply le_trans (b := (halaszPairCollision n k N 0 1).card)
  · apply card_le_card_of_injOn f
    · intro xy hxy
      obtain ⟨hc,hv⟩ := (mem_filter.mp hxy).2
      change f xy ∈ halaszPairCollision n k N 0 1
      simp only [halaszPairCollision,mem_filter,mem_univ,true_and,f,
        Function.comp_apply,he0,he1]
      exact ⟨hc,(halasz_frequency_permute e xy.1).trans hv⟩
    · intro xy _ uv _ heq
      have hy := congrArg (fun z : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) => z.2) heq
      change xy.2=uv.2 at hy
      apply Prod.ext _ hy
      funext a
      have ha := congrFun (congrArg Prod.fst heq) (e.symm a)
      simpa only [f,Function.comp_apply,e.apply_symm_apply] using ha
  · exact halasz_canonical_collision_bound n k N
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical ComplexConjugate
lemma halasz_cross_count_self {α : Type*} {k : ℕ}
    (F : Finset α) (f : α → Fin k → ℤ) :
    halaszCrossCount F F f f=halaszFiberEnergy F f := by
  have h := halasz_cross_integral F F f f
  simp_rw [Complex.mul_conj'] at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal,halasz_finite_phase_energy] at h
  exact_mod_cast h.symm
lemma halasz_cross_count_symm {α β : Type*} {k : ℕ}
    (F : Finset α) (G : Finset β) (f : α → Fin k → ℤ) (g : β → Fin k → ℤ) :
    halaszCrossCount F G f g=halaszCrossCount G F g f := by
  unfold halaszCrossCount
  simp only [card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [eq_comm]
theorem halasz_energy_restriction {α : Type*} {k : ℕ}
    (F G : Finset α) (f : α → Fin k → ℤ) :
    halaszFiberEnergy F f ≤ 2*halaszCrossCount (F\G) F f f + halaszFiberEnergy G f := by
  let A := (((F\G)×ˢF).filter (fun x => f x.1=f x.2))
  let B := ((F×ˢ(F\G)).filter (fun x => f x.1=f x.2))
  let C := ((G×ˢG).filter (fun x => f x.1=f x.2))
  have hc : ((F×ˢF).filter (fun x => f x.1=f x.2)) ⊆ A∪B∪C := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hxF := mem_product.mp hx'.1
    by_cases h1 : x.1∈G
    · by_cases h2 : x.2∈G
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hx'.2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨hxF.1,mem_sdiff.mpr ⟨hxF.2,h2⟩⟩,hx'.2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hxF.1,h1⟩,hxF.2⟩,hx'.2⟩))
  have hcard : halaszCrossCount F F f f ≤ A.card+B.card+C.card := by
    exact (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have hb : B.card=A.card := halasz_cross_count_symm F (F\G) f f
  have hC : C.card=halaszFiberEnergy G f := halasz_cross_count_self G f
  rw [halasz_cross_count_self,hb,hC] at hcard
  change _ ≤ 2*A.card+_
  omega
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_energy_diagonal_lower {α β γ : Type*} [Add γ]
    (F : Finset α) (G : Finset β) (f : α → γ) (g : β → γ) :
    F.card * halaszFiberEnergy G g ≤
      halaszFiberEnergy (F×ˢG) (fun x => f x.1+g x.2) := by
  rw [halasz_fiber_energy_rows,halasz_fiber_energy_rows,sum_product,mul_sum]
  have hl (a : α) (ha : a∈F) (b : β) :
      (G.filter (fun y => g y=g b)).card ≤
        ((F×ˢG).filter (fun y => f y.1+g y.2=f a+g b)).card := by
    calc
      _ = ({a}×ˢ(G.filter (fun y => g y=g b))).card := by simp
      _ ≤ _ := by
        apply card_le_card
        intro y hy
        obtain ⟨hy1,hy2⟩ := mem_product.mp hy
        have hy1' : y.1=a := mem_singleton.mp hy1
        obtain ⟨hyG,hyg⟩ := mem_filter.mp hy2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hy1' ▸ ha,hyG⟩,by rw [hy1',hyg]⟩
  calc
    _ = ∑ _a∈F, ∑ b∈G, (G.filter (fun y => g y=g b)).card := by
      rw [← mul_sum]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b _
      exact hl a ha b
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def halaszTupleJoin (a b N : ℕ) :
    ((Fin a → Fin N) × (Fin b → Fin N)) ≃ (Fin (a+b) → Fin N) where
  toFun x := Fin.append x.1 x.2
  invFun y := (fun i => y (i.castAdd b),fun i => y (i.natAdd a))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv y := Fin.append_castAdd_natAdd
lemma halasz_join_frequency {a b k N : ℕ} (x : (Fin a → Fin N) × (Fin b → Fin N)) :
    halaszNatPowerFrequency k (halaszTupleJoin a b N x) =
      halaszNatPowerFrequency k x.1+halaszNatPowerFrequency k x.2 := by
  funext j
  unfold halaszNatPowerFrequency halaszTupleJoin
  rw [Fin.sum_univ_add]
  simp only [Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,Pi.add_apply]
theorem halasz_vinogradov_product_count (a b k N : ℕ) :
    halaszFiberEnergy ((univ : Finset (Fin a → Fin N))×ˢ(univ : Finset (Fin b → Fin N)))
      (fun x => halaszNatPowerFrequency k x.1+halaszNatPowerFrequency k x.2) =
      halaszVinogradovCount (a+b) k N := by
  let e := halaszTupleJoin a b N
  have he := halasz_fiber_energy_image
    (univ : Finset ((Fin a → Fin N) × (Fin b → Fin N))) e e.injective.injOn
    (halaszNatPowerFrequency k)
  have he' : halaszFiberEnergy (univ : Finset (Fin (a+b) → Fin N))
      (halaszNatPowerFrequency k) =
      halaszFiberEnergy (univ : Finset ((Fin a → Fin N) × (Fin b → Fin N)))
        (fun x => halaszNatPowerFrequency k (e x)) := by
    convert! he using 1
    congr 1
    ext y
    simp only [mem_image,mem_univ,true_and,true_iff]
    exact e.surjective y
  rw [halasz_nat_power_energy] at he'
  rw [he']
  simp only [univ_product_univ]
  apply halasz_fiber_energy_congr
  intro x _ y _
  rw [halasz_join_frequency,halasz_join_frequency]
theorem halasz_vinogradov_diagonal_extension (s k N : ℕ) :
    N^k*halaszVinogradovCount s k N ≤ halaszVinogradovCount (k+s) k N := by
  have h := halasz_energy_diagonal_lower
    (univ : Finset (Fin k → Fin N)) (univ : Finset (Fin s → Fin N))
    (halaszNatPowerFrequency k) (halaszNatPowerFrequency k)
  rw [halasz_nat_power_energy,halasz_vinogradov_product_count] at h
  simpa using h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_collision_algebra {k : ℕ} (hk : 0< k) {A B I C R : ℝ}
    (hA : 0< A) (hB : 0< B) (hC : 0≤ C) (hR : C^2< R)
    (hdiag : R^k*B≤ A) (hmoment : I^(2*k)≤ A^(2*k-1)*B) : C*I< A := by
  by_contra hn
  have hAI : A≤ C*I := le_of_not_gt hn
  have hpow := pow_le_pow_left₀ hA.le hAI (2*k)
  rw [mul_pow] at hpow
  have ha : A^(2*k) ≤ C^(2*k)*A^(2*k-1)*B := by
    calc
      A^(2*k) ≤ C^(2*k)*I^(2*k) := hpow
      _ ≤ C^(2*k)*(A^(2*k-1)*B) :=
        mul_le_mul_of_nonneg_left hmoment (pow_nonneg hC _)
      _ = _ := by ring
  have hb := halasz_collision_power_absorb (by omega : 1≤2*k) hA ha
  have hRpow : C^(2*k)< R^k := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ hR (sq_nonneg C) (by omega)
  have hstrict : C^(2*k)*B< R^k*B := mul_lt_mul_of_pos_right hRpow hB
  linarith
theorem halasz_collision_moment_small {s k N : ℕ} (hs : 0< s) (hk : 2≤ k)
    {C : ℝ} (hC : 0≤ C) (hN : C^2< N) :
    C*halaszCollisionMoment s k N < (halaszVinogradovCount (s+k) k N:ℝ) := by
  have hN0 : 0< N := by exact_mod_cast lt_of_le_of_lt (sq_nonneg C) hN
  have hJs : 0<(halaszVinogradovCount s k N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hN0) (halasz_vinogradov_count_lower s k N)
  have hJ : 0<(halaszVinogradovCount (s+k) k N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hN0)
      (halasz_vinogradov_count_lower (s+k) k N)
  have hdiag : (N:ℝ)^k*(halaszVinogradovCount s k N:ℝ) ≤
      (halaszVinogradovCount (s+k) k N:ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_comm k s] using
      halasz_vinogradov_diagonal_extension s k N)
  exact halasz_collision_algebra (by omega : 0< k) hJ hJs hC hN hdiag
    (halasz_collision_moment_bound hs hk N)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszGoodLongTuples {n N ℓ : ℕ} (L : Fin ℓ → Fin n) :
    Finset (Fin n → Fin N) := univ.filter (fun x => Function.Injective (x ∘ L))
noncomputable def halaszBadLongCount {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2)) : ℕ :=
  (univ.filter (fun xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) =>
    ¬Function.Injective (xy.1 ∘ L) ∧
    halaszVinogradovFrequency k xy.1=halaszVinogradovFrequency k xy.2)).card
theorem halasz_bad_long_count_bound {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2))
    (hL : Function.Injective L) :
    halaszBadLongCount (k := k) (N := N) L ≤ ℓ^2*halaszRepeatedCount n k N := by
  let P := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun ij => ij.1≠ij.2)
  let S := fun ij : Fin ℓ × Fin ℓ => halaszPairCollision n k N (L ij.1) (L ij.2)
  have hsub : (univ.filter (fun xy : (Fin (n+2) → Fin N) × (Fin (n+2) → Fin N) =>
      ¬Function.Injective (xy.1 ∘ L) ∧
      halaszVinogradovFrequency k xy.1=halaszVinogradovFrequency k xy.2)) ⊆
      P.biUnion S := by
    intro xy hxy
    obtain ⟨hbad,hfreq⟩ := (mem_filter.mp hxy).2
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hbad
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hne⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hij,hfreq⟩
  have hP : P.card≤ℓ^2 := by
    calc
      P.card ≤ (univ : Finset (Fin ℓ × Fin ℓ)).card := card_filter_le _ _
      _ = ℓ^2 := by simp [pow_two]
  calc
    halaszBadLongCount (k := k) (N := N) L ≤ (P.biUnion S).card := card_le_card hsub
    _ ≤ ∑ ij∈P, (S ij).card := card_biUnion_le
    _ ≤ ∑ _ij∈P, halaszRepeatedCount n k N := by
      apply sum_le_sum
      intro ij hij
      exact halasz_pair_collision_bound _ _ (fun h => (mem_filter.mp hij).2 (hL h))
    _ = P.card*halaszRepeatedCount n k N := by simp
    _ ≤ ℓ^2*halaszRepeatedCount n k N := Nat.mul_le_mul_right _ hP
lemma halasz_frequency_energy (n k N : ℕ) :
    halaszFiberEnergy (univ : Finset (Fin n → Fin N)) (halaszVinogradovFrequency k) =
      halaszVinogradovCount n k N := by
  rw [← halasz_nat_power_energy n k N]
  apply halasz_fiber_energy_congr
  intro x _ y _
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    simp only [halaszVinogradovFrequency,← Nat.cast_sum] at hj
    exact_mod_cast hj
  · intro h
    funext j
    simp only [halaszVinogradovFrequency,← Nat.cast_sum]
    exact_mod_cast congrFun h j
theorem halasz_long_collision_partition {n k N ℓ : ℕ} (L : Fin ℓ → Fin (n+2))
    (hL : Function.Injective L) :
    halaszVinogradovCount (n+2) k N ≤ 2*(ℓ^2*halaszRepeatedCount n k N) +
      halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) := by
  have h := halasz_energy_restriction (univ : Finset (Fin (n+2) → Fin N))
    (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k)
  rw [halasz_frequency_energy] at h
  apply h.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left 2
  convert! halasz_bad_long_count_bound (k := k) (N := N) L hL using 1
  unfold halaszCrossCount halaszBadLongCount
  congr 1
  ext xy
  simp only [mem_filter,mem_product,mem_sdiff,mem_univ,true_and,
    halaszGoodLongTuples,and_true]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_difference_set_count {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (W : Finset (Fin k → ℤ)) :
    (univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W)).card≤
      W.card*halaszRepresentationCount f 0 := by
  have hsub : univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) ⊆
      W.biUnion (fun w => univ.filter (fun xy : ι×ι => f xy.1-f xy.2=w)) := by
    intro xy hxy
    exact mem_biUnion.mpr ⟨f xy.1-f xy.2,(mem_filter.mp hxy).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ w∈W,(univ.filter (fun xy : ι×ι => f xy.1-f xy.2=w)).card := card_biUnion_le
    _ = ∑ w∈W,halaszRepresentationCount f w := rfl
    _ ≤ ∑ _w∈W,halaszRepresentationCount f 0 :=
      sum_le_sum (fun w _ => halasz_zero_representation_dominates f w)
    _ = _ := by simp
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
noncomputable def halaszScaledFrequency {k : ℕ} (γ : Fin k → ℝ)
    (m : Fin k → ℤ) : Fin k → AddCircle (1:ℝ) :=
  fun j => ((γ j*(m j:ℝ):ℝ):AddCircle (1:ℝ))
lemma halasz_scaled_character_symm {k : ℕ} (γ : Fin k → ℝ) (m n : Fin k → ℤ) :
    halaszVinogradovCharacter m (halaszScaledFrequency γ n)=
      halaszVinogradovCharacter n (halaszScaledFrequency γ m) := by
  unfold halaszVinogradovCharacter halaszScaledFrequency
  apply prod_congr rfl
  intro j _
  rw [fourier_coe_apply,fourier_coe_apply]
  congr 1
  push_cast
  ring
lemma halasz_scaled_norm_abs (γ d : ℝ) :
    ‖((|γ| * d:ℝ):AddCircle (1:ℝ))‖=‖((γ*d:ℝ):AddCircle (1:ℝ))‖ := by
  rcases le_total 0 γ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,AddCircle.coe_neg,norm_neg]
lemma halasz_scaled_near_abs {k : ℕ} (γ δ : Fin k → ℝ) (m n : Fin k → ℤ) :
    HalaszWindowNear δ (halaszScaledFrequency γ m) (halaszScaledFrequency γ n) ↔
      HalaszWindowNear δ (halaszScaledFrequency (fun j => |γ j|) m)
        (halaszScaledFrequency (fun j => |γ j|) n) := by
  unfold HalaszWindowNear halaszScaledFrequency
  simp only [← AddCircle.coe_sub,← mul_sub,halasz_scaled_norm_abs]
lemma halasz_weighted_character_power {k M : ℕ} (s : ℕ) (a : Fin M → ℂ)
    (α : Fin k → AddCircle (1:ℝ)) :
    (∑ b : Fin M,a b*halaszVinogradovCharacter
      (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)) α)^s=
      ∑ x : Fin s → Fin M,(∏ i,a (x i))*
        halaszVinogradovCharacter (halaszVinogradovFrequency k x) α := by
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← halasz_vinogradov_character_sum]
  congr 2
  ext j
  simp [halaszVinogradovFrequency]
lemma halasz_scaled_power {k M : ℕ} (s : ℕ) (γ : Fin k → ℝ)
    (a : Fin M → ℂ) (m : Fin k → ℤ) :
    (∑ b : Fin M,a b*halaszVinogradovCharacter m
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s=
      ∑ x : Fin s → Fin M,(∏ i,a (x i))*
        halaszVinogradovCharacter m
          (halaszScaledFrequency γ (halaszVinogradovFrequency k x)) := by
  simp_rw [halasz_scaled_character_symm γ m]
  rw [halasz_weighted_character_power]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszIntegerWindow (L : ℕ) (γ δ : ℝ) : Finset ℤ :=
  (Icc (-(L:ℤ)) L).filter (fun d => ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ)
lemma halasz_integer_window_size (L : ℕ) {γ δ : ℝ}
    (hγ : 0<γ) (hδ : 0≤δ) (hδhalf : δ≤1/2) :
    ((halaszIntegerWindow L γ δ).card:ℝ)≤4*(L:ℝ)*δ+2*L*γ+4*δ/γ+2 := by
  apply halasz_integer_window_card _ (Nat.cast_nonneg _) hγ hδ hδhalf
  intro d hd
  obtain ⟨hd,hn⟩ := mem_filter.mp hd
  refine ⟨?_,hn⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact_mod_cast abs_le.mpr ⟨hl,hu⟩
lemma halasz_integer_window_trivial (L : ℕ) (γ δ : ℝ) :
    ((halaszIntegerWindow L γ δ).card:ℝ)≤2*(L:ℝ)+1 := by
  have h := card_filter_le (Icc (-(L:ℤ)) L)
    (fun d => ‖((γ*(d:ℝ):ℝ):AddCircle (1:ℝ))‖≤δ)
  have he : ((Icc (-(L:ℤ)) (L:ℤ)).card:ℤ)=2*(L:ℤ)+1 := by
    rw [Int.card_Icc_of_le]
    · ring
    · omega
  have heR : ((Icc (-(L:ℤ)) (L:ℤ)).card:ℝ)=2*(L:ℝ)+1 := by exact_mod_cast he
  change ((halaszIntegerWindow L γ δ).card:ℝ)≤_
  rw [← heR]
  exact_mod_cast h
theorem halasz_near_pair_count {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hγ : ∀ j,0<γ j) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2)))).card:ℝ)≤
      (halaszRepresentationCount f 0:ℝ)*
        ∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2) := by
  let W := Fintype.piFinset (fun j => halaszIntegerWindow (L j) (γ j) (2*δ j))
  have hsub : univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2))) ⊆
      univ.filter (fun xy : ι×ι => f xy.1-f xy.2∈W) := by
    intro xy hxy
    have hn := (mem_filter.mp hxy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (abs_le.mp (hdiff xy.1 xy.2 j)),?_⟩
    have hh := hn j
    simpa only [halaszScaledFrequency,Pi.sub_apply,← AddCircle.coe_sub,
      ← mul_sub,← Int.cast_sub] using hh
  have hcount := (card_le_card hsub).trans (halasz_difference_set_count f W)
  have hW : (W.card:ℝ)≤∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2) := by
    simp only [W,Fintype.card_piFinset,Nat.cast_prod]
    apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro j _
    have hh := halasz_integer_window_size (L j) (hγ j)
      (show 0≤2*δ j from mul_nonneg (by norm_num) (hδ j)) (show 2*δ j≤1/2 by linarith [hδquarter j])
    apply le_min (halasz_integer_window_trivial (L j) (γ j) (2*δ j))
    convert! hh using 1; ring
  calc
    _ ≤ (W.card:ℝ)*(halaszRepresentationCount f 0:ℝ) := by exact_mod_cast hcount
    _ ≤ (∏ j,min (2*(L j:ℝ)+1) (8*(L j:ℝ)*δ j+2*L j*γ j+8*δ j/γ j+2))*
        (halaszRepresentationCount f 0:ℝ) :=
      mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _
theorem halasz_near_pair_count_abs {ι : Type*} [Fintype ι] {k : ℕ}
    (f : ι → Fin k → ℤ) (L : Fin k → ℕ) (γ δ : Fin k → ℝ)
    (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hdiff : ∀ x y j, |f x j-f y j|≤(L j:ℤ)) :
    ((univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2)))).card:ℝ)≤
      (halaszRepresentationCount f 0:ℝ)*
        ∏ j,min (2*(L j:ℝ)+1)
          (8*(L j:ℝ)*δ j+2*L j* |γ j| +8*δ j/ |γ j| +2) := by
  have he : (univ.filter (fun xy : ι×ι => HalaszWindowNear δ
      (halaszScaledFrequency γ (f xy.1)) (halaszScaledFrequency γ (f xy.2)))) =
      univ.filter (fun xy : ι×ι => HalaszWindowNear δ
        (halaszScaledFrequency (fun j => |γ j|) (f xy.1))
        (halaszScaledFrequency (fun j => |γ j|) (f xy.2))) := by
    ext xy
    simp only [mem_filter,halasz_scaled_near_abs γ δ]
  rw [he]
  exact halasz_near_pair_count f L (fun j => |γ j|) δ
    (fun j => abs_pos.mpr (hγ j)) hδ hδquarter hdiff
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_vinogradov_frequency_nonneg {s k M : ℕ} (x : Fin s → Fin M) (j : Fin k) :
    0≤ halaszVinogradovFrequency k x j := by
  unfold halaszVinogradovFrequency
  exact sum_nonneg (fun _ _ => Int.natCast_nonneg _)
lemma halasz_vinogradov_frequency_le {s k M : ℕ} (x : Fin s → Fin M) (j : Fin k) :
    halaszVinogradovFrequency k x j≤(s*M^(j.val+1):ℕ) := by
  unfold halaszVinogradovFrequency
  have hh : (∑ i, ((x i).val+1)^(j.val+1))≤ s*M^(j.val+1) := by
    calc
      _ ≤ ∑ _i : Fin s,M^(j.val+1) := sum_le_sum (fun i _ =>
        Nat.pow_le_pow_left (by omega : (x i).val+1≤ M) _)
      _ = _ := by simp
  exact_mod_cast hh
lemma halasz_vinogradov_difference_abs {s k M : ℕ}
    (x y : Fin s → Fin M) (j : Fin k) :
    |halaszVinogradovFrequency k x j-halaszVinogradovFrequency k y j|≤
      (s*M^(j.val+1):ℕ) := by
  apply abs_le.mpr
  constructor <;> linarith [halasz_vinogradov_frequency_nonneg x j,
    halasz_vinogradov_frequency_nonneg y j,halasz_vinogradov_frequency_le x j,
    halasz_vinogradov_frequency_le y j]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_moment_sampling {k M : ℕ} (s : ℕ) (S : Finset (Fin k → ℤ))
    (a : Fin M → ℂ) (γ δ : Fin k → ℝ) (ha : ∀ b,‖a b‖≤1)
    (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j) (hδquarter : ∀ j,δ j≤1/4)
    (hphase : ∀ m∈S,∀ j,2*Real.pi*|(m j:ℝ)| * δ j≤1) :
    (∏ j,δ j)^2*(∑ m∈S,
      ‖∑ b : Fin M,a b*halaszVinogradovCharacter m
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s))≤
      (∏ j,2*δ j)*(halaszVinogradovCount s k M:ℝ)*
        ∏ j,min (2*((s*M^(j.val+1):ℕ):ℝ)+1)
          (8*((s*M^(j.val+1):ℕ):ℝ)*δ j+2*((s*M^(j.val+1):ℕ):ℝ)* |γ j| +
            8*δ j/ |γ j| +2) := by
  let F : (Fin s → Fin M) → Fin k → ℤ := halaszVinogradovFrequency k
  let A : (Fin s → Fin M) → ℂ := fun x => ∏ i,a (x i)
  let β : (Fin s → Fin M) → Fin k → AddCircle (1:ℝ) :=
    fun x => halaszScaledFrequency γ (F x)
  have hA (x : Fin s → Fin M) : ‖A x‖≤1 := by
    change ‖∏ i,a (x i)‖≤1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin s,(1:ℝ) := prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => ha _)
      _ = 1 := by simp
  have hh := halasz_window_sampling (univ : Finset (Fin s → Fin M)) S β A δ
    (fun x _ => hA x) hδ (fun j => (hδquarter j).trans (by norm_num)) hphase
  have hc := halasz_near_pair_count_abs F (fun j => s*M^(j.val+1)) γ δ hγ hδ hδquarter
    (fun x y j => halasz_vinogradov_difference_abs x y j)
  rw [← halasz_fiber_energy_representation,halasz_frequency_energy] at hc
  have hV : 0≤∏ j,2*δ j := prod_nonneg (fun j _ =>
    mul_nonneg (by norm_num) (hδ j))
  have hp := mul_le_mul_of_nonneg_left hc hV
  simp only [univ_product_univ] at hh
  have hs := hh.trans hp
  have he (m : Fin k → ℤ) :
      ‖∑ x : Fin s → Fin M,A x*halaszVinogradovCharacter m (β x)‖^2=
      ‖∑ b : Fin M,a b*halaszVinogradovCharacter m
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*s) := by
    rw [show (∑ x : Fin s → Fin M,A x*halaszVinogradovCharacter m (β x))=
      (∑ b : Fin M,a b*halaszVinogradovCharacter m
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))))^s from
      (halasz_scaled_power s γ a m).symm]
    rw [norm_pow,← pow_mul,Nat.mul_comm s 2]
  simpa only [he,mul_assoc] using hs
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_finite_weighted_power {ι : Type*} (S : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i, 0≤ w i) (hf : ∀ i, 0≤ f i)
    {s : ℕ} (hs : 1≤ s) :
    (∑ i∈S, w i*f i)^s ≤ (∑ i∈S,w i)^(s-1)*(∑ i∈S,w i*(f i)^s) := by
  have hsR : (1:ℝ)≤ s := by exact_mod_cast hs
  have hs0 : (s:ℝ)≠0 := by exact_mod_cast (by omega : s≠0)
  have h := Real.inner_le_weight_mul_Lp_of_nonneg S hsR w f hw hf
  have hp := pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) h s
  have hW : 0≤∑ i∈S,w i := sum_nonneg (fun i _ => hw i)
  have hF : 0≤∑ i∈S,w i*(f i)^(s:ℝ) := sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _))
  have he : (1-(s:ℝ)⁻¹)*(s:ℝ)=((s-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hs,Nat.cast_one]
    field_simp
  rw [mul_pow,← Real.rpow_mul_natCast hW,← Real.rpow_mul_natCast hF,
    he,inv_mul_cancel₀ hs0,Real.rpow_one,Real.rpow_natCast] at hp
  simpa only [Real.rpow_natCast] using hp
theorem halasz_finite_weighted_holder {ι : Type*} (S : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i, 0≤ w i) (hf : ∀ i, 0≤ f i)
    {s : ℕ} (hs : 1≤ s) :
    (∑ i∈S,w i*f i)^(2*s) ≤
      (∑ i∈S,w i)^(2*s-2)*(∑ i∈S,(w i)^2)*(∑ i∈S,(f i)^(2*s)) := by
  have h := halasz_finite_weighted_power S w f hw hf hs
  have hp := pow_le_pow_left₀ (pow_nonneg
    (sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))) s) h 2
  have hc := sum_mul_sq_le_sq_mul_sq S w (fun i => (f i)^s)
  rw [mul_pow,← pow_mul,← pow_mul] at hp
  rw [show s*2=2*s by omega,show (s-1)*2=2*s-2 by omega] at hp
  simp only [← pow_mul,show s*2=2*s by omega] at hc
  exact hp.trans (by
    have hh := mul_le_mul_of_nonneg_left hc (pow_nonneg
      (sum_nonneg (s := S) (fun i _ => hw i)) (2*s-2))
    simpa only [mul_assoc] using hh)
lemma halasz_complex_sum_power {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    {r : ℕ} (hr : 1≤ r) :
    ‖∑ i∈S,z i‖^r≤(S.card:ℝ)^(r-1)*(∑ i∈S,‖z i‖^r) := by
  have hh := halasz_finite_weighted_power S (fun _ => (1:ℝ)) (fun i => ‖z i‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _) hr
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) r
  exact hn.trans (by simpa using hh)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_fiber_norm_sum {α β : Type*} (F : Finset α) (f : α → β) (z : β → ℂ) :
    ‖∑ a∈F,z (f a)‖≤∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ)*‖z c‖ := by
  apply (norm_sum_le _ _).trans_eq
  rw [← sum_fiberwise_of_maps_to (s := F) (t := F.image f) (g := f)
    (fun a ha => mem_image_of_mem f ha)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _a∈F.filter (fun a => f a=c), ‖z c‖ := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by simp
theorem halasz_fiber_holder {α β : Type*} (F : Finset α) (f : α → β)
    (z : β → ℂ) {s : ℕ} (hs : 1≤ s) :
    ‖∑ a∈F,z (f a)‖^(2*s) ≤ (F.card:ℝ)^(2*s-2)*
      (halaszFiberEnergy F f:ℝ)*(∑ c∈F.image f,‖z c‖^(2*s)) := by
  have h := halasz_finite_weighted_holder (F.image f)
    (fun c => ((F.filter (fun a => f a=c)).card:ℝ)) (fun c => ‖z c‖)
    (fun _ => Nat.cast_nonneg _) (fun _ => norm_nonneg _) hs
  have hcard : (∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ))=(F.card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_image f F).symm
  have henergy : (∑ c∈F.image f,((F.filter (fun a => f a=c)).card:ℝ)^2)=
      (halaszFiberEnergy F f:ℝ) := by
    simp only [halaszFiberEnergy,Nat.cast_sum,Nat.cast_pow]
  rw [hcard,henergy] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (halasz_fiber_norm_sum F f z) _).trans h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_double_holder {ι : Type*} (B : Finset ι) (k M r s : ℕ)
    (hr : 1≤ r) (hs : 1≤ s) (α : ι → Fin k → AddCircle (1:ℝ)) :
    ∃ ε : ι → ℂ, (∀ b, ‖ε b‖=1) ∧
    ‖∑ b∈B,halaszVinogradovPolynomial k M (α b)‖^(2*r*s) ≤
      (B.card:ℝ)^((r-1)*(2*s))*(M:ℝ)^(r*(2*s-2))*
        (halaszVinogradovCount r k M:ℝ)*
          ∑ c∈(univ : Finset (Fin r → Fin M)).image (halaszVinogradovFrequency k),
            ‖∑ b∈B,ε b*halaszVinogradovCharacter c (α b)‖^(2*s) := by
  let P := fun b => halaszVinogradovPolynomial k M (α b)
  choose ε hεnorm hεeq using (fun b : ι => Complex.exists_norm_eq_mul_self ((P b)^r))
  refine ⟨ε,hεnorm,?_⟩
  let V := fun c : Fin k → ℤ => ∑ b∈B,ε b*halaszVinogradovCharacter c (α b)
  have hnonneg : 0≤∑ b∈B,‖P b‖^r := sum_nonneg (fun _ _ => by positivity)
  have hexpand : ((∑ b∈B,‖P b‖^r:ℝ):ℂ)=∑ x : Fin r → Fin M,
      V (halaszVinogradovFrequency k x) := by
    push_cast
    simp_rw [show ∀ b, ((‖P b‖:ℝ):ℂ)^r=ε b*(P b)^r from fun b => by
      simpa only [norm_pow,Complex.ofReal_pow] using hεeq b]
    dsimp only [P]
    simp_rw [halasz_vinogradov_power_expand,mul_sum]
    exact sum_comm
  have hnorm : (∑ b∈B,‖P b‖^r:ℝ)=
      ‖∑ x : Fin r → Fin M,V (halaszVinogradovFrequency k x)‖ := by
    have hh := congrArg norm hexpand
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnonneg] using hh
  have h1 := halasz_complex_sum_power B P hr
  have hp := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) r) h1 (2*s)
  rw [mul_pow,← pow_mul,← pow_mul,hnorm] at hp
  have h2 := halasz_fiber_holder (univ : Finset (Fin r → Fin M))
    (halaszVinogradovFrequency k) V hs
  rw [halasz_frequency_energy] at h2
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← pow_mul] at h2
  have hh := mul_le_mul_of_nonneg_left h2
    (pow_nonneg (Nat.cast_nonneg B.card) ((r-1)*(2*s)))
  have he : r*(2*s)=2*r*s := by ring
  rw [he] at hp
  have himage (d : DecidableEq (Fin k → ℤ)) :
      @Finset.image (Fin r → Fin M) (Fin k → ℤ) d (halaszVinogradovFrequency k) univ =
      @Finset.image (Fin r → Fin M) (Fin k → ℤ)
        (fun a b => Fintype.decidablePiFintype a b) (halaszVinogradovFrequency k) univ := by
    ext c
    simp only [mem_image]
  rw [himage] at hh
  exact hp.trans (by simpa only [V,mul_assoc] using hh)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_double_mean_value (k M₁ M₂ r s : ℕ) (hr : 1≤ r) (hs : 1≤ s)
    (γ δ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) (hδ : ∀ j,0≤δ j)
    (hδquarter : ∀ j,δ j≤1/4)
    (hphase : ∀ j,2*Real.pi*((r*M₁^(j.val+1):ℕ):ℝ)*δ j≤1) :
    (∏ j,δ j)^2*
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
        (halaszVinogradovCount r k M₁:ℝ)*(∏ j,2*δ j)*
          (halaszVinogradovCount s k M₂:ℝ)*
            ∏ j,min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
              (8*((s*M₂^(j.val+1):ℕ):ℝ)*δ j+
                2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*δ j/ |γ j| +2) := by
  let α : Fin M₂ → Fin k → AddCircle (1:ℝ) := fun b =>
    halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ))
  let S := (univ : Finset (Fin r → Fin M₁)).image (halaszVinogradovFrequency k)
  obtain ⟨ε,hε,hd⟩ := halasz_double_holder (univ : Finset (Fin M₂)) k M₁ r s hr hs α
  have hm := halasz_moment_sampling s S ε γ δ (fun b => (hε b).le) hγ hδ hδquarter (by
    intro m hm j
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    have hx : |(halaszVinogradovFrequency k x j:ℝ)|≤((r*M₁^(j.val+1):ℕ):ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast halasz_vinogradov_frequency_nonneg x j)]
      exact_mod_cast halasz_vinogradov_frequency_le x j
    have hpi : 0≤2*Real.pi*δ j := mul_nonneg (by positivity) (hδ j)
    nlinarith [mul_le_mul_of_nonneg_left hx hpi,hphase j])
  let C := (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
    (halaszVinogradovCount r k M₁:ℝ)
  have hC : 0≤ C := by dsimp only [C]; positivity
  have hd' :
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁ (α b)‖^(2*r*s)≤
        C*∑ m∈S,‖∑ b : Fin M₂,ε b*halaszVinogradovCharacter m (α b)‖^(2*s) := by
    simpa only [card_univ,Fintype.card_fin,C,S] using hd
  calc
    _ ≤ (∏ j,δ j)^2*(C*∑ m∈S,
          ‖∑ b : Fin M₂,ε b*halaszVinogradovCharacter m (α b)‖^(2*s)) :=
      mul_le_mul_of_nonneg_left hd' (sq_nonneg _)
    _ = C*((∏ j,δ j)^2*∑ m∈S,
          ‖∑ b : Fin M₂,ε b*halaszVinogradovCharacter m (α b)‖^(2*s)) := by ring
    _ ≤ C*((∏ j,2*δ j)*(halaszVinogradovCount s k M₂:ℝ)*
          ∏ j,min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
            (8*((s*M₂^(j.val+1):ℕ):ℝ)*δ j+
              2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*δ j/ |γ j| +2)) :=
      mul_le_mul_of_nonneg_left hm hC
    _ = _ := by dsimp only [C]; ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def halaszDoubleWindow {k : ℕ} (r M : ℕ) (j : Fin k) : ℝ :=
  1/(16*(r:ℝ)*(M:ℝ)^(j.val+1))
lemma halasz_double_window_pos {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) (j : Fin k) :
    0< halaszDoubleWindow r M j := by
  have hrR : 0<(r:ℝ) := by exact_mod_cast (show 0< r by omega)
  have hMR : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  unfold halaszDoubleWindow
  positivity
lemma halasz_double_window_small {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) (j : Fin k) :
    halaszDoubleWindow r M j≤1/4 := by
  have hrR : 1≤(r:ℝ) := by exact_mod_cast hr
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hp : 1≤(M:ℝ)^(j.val+1) := one_le_pow₀ hMR
  have hd : 16≤16*(r:ℝ)*(M:ℝ)^(j.val+1) := by nlinarith
  unfold halaszDoubleWindow
  apply (div_le_iff₀ (by linarith : 0<16*(r:ℝ)*(M:ℝ)^(j.val+1))).mpr
  linarith
lemma halasz_double_window_phase {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) (j : Fin k) :
    2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*halaszDoubleWindow r M j≤1 := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have he : 2*Real.pi*((r*M^(j.val+1):ℕ):ℝ)*halaszDoubleWindow r M j=Real.pi/8 := by
    unfold halaszDoubleWindow
    push_cast
    field_simp [hr0,hM0]
    ring
  rw [he]
  linarith [Real.pi_lt_four]
lemma halasz_double_window_product {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M) :
    (∏ j : Fin k,halaszDoubleWindow r M j)*
      ((16*(r:ℝ))^k*(M:ℝ)^(∑ j : Fin k, (j.val+1)))=1 := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have he (j : Fin k) : halaszDoubleWindow r M j*(16*(r:ℝ)*(M:ℝ)^(j.val+1))=1 := by
    unfold halaszDoubleWindow
    exact one_div_mul_cancel (mul_ne_zero (mul_ne_zero (by norm_num) hr0) (pow_ne_zero _ hM0))
  calc
    _ = (∏ j : Fin k,halaszDoubleWindow r M j)*
        (∏ j : Fin k,16*(r:ℝ)*(M:ℝ)^(j.val+1)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
    _ = ∏ j : Fin k,halaszDoubleWindow r M j*(16*(r:ℝ)*(M:ℝ)^(j.val+1)) :=
      (prod_mul_distrib).symm
    _ = 1 := by simp only [he,prod_const_one]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def halaszDoubleWeight {k : ℕ} (r s M₁ M₂ : ℕ)
    (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  min (2*((s*M₂^(j.val+1):ℕ):ℝ)+1)
    (8*((s*M₂^(j.val+1):ℕ):ℝ)*halaszDoubleWindow r M₁ j+
      2*((s*M₂^(j.val+1):ℕ):ℝ)* |γ j| +8*halaszDoubleWindow r M₁ j/ |γ j| +2)
theorem halasz_double_specialized (k M₁ M₂ r s : ℕ) (hr : 1≤ r) (hs : 1≤ s)
    (hM₁ : 1≤ M₁) (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) :
    ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      (32*(r:ℝ))^k*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))*
        (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
          (halaszVinogradovCount r k M₁:ℝ)*(halaszVinogradovCount s k M₂:ℝ)*
            ∏ j,halaszDoubleWeight r s M₁ M₂ γ j := by
  let δ : Fin k → ℝ := halaszDoubleWindow r M₁
  let P := ∏ j,δ j
  let Q := (16*(r:ℝ))^k*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))
  let C := (M₂:ℝ)^((r-1)*(2*s))*(M₁:ℝ)^(r*(2*s-2))*
    (halaszVinogradovCount r k M₁:ℝ)
  let U := (halaszVinogradovCount s k M₂:ℝ)*∏ j,halaszDoubleWeight r s M₁ M₂ γ j
  have hP : 0< P := prod_pos (fun j _ => halasz_double_window_pos hr hM₁ j)
  have hPQ : P*Q=1 := halasz_double_window_product hr hM₁
  have hQ : 0≤ Q := by
    dsimp only [Q]
    positivity
  have htwo : (∏ j : Fin k,2*δ j)=(2:ℝ)^k*P := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hd := halasz_double_mean_value k M₁ M₂ r s hr hs γ δ hγ
    (fun j => (halasz_double_window_pos hr hM₁ j).le)
    (fun j => halasz_double_window_small hr hM₁ j)
    (fun j => halasz_double_window_phase hr hM₁ j)
  have hscaled : P^2*
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      C*((2:ℝ)^k*P)*U := by
    convert! hd using 1
    dsimp only [C,U,halaszDoubleWeight]
    rw [htwo]
    ring
  have hcancel : P*
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s) ≤
      C*(2:ℝ)^k*U := by
    apply (mul_le_mul_iff_right₀ hP).mp
    convert! hscaled using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hcancel hQ
  have hpw : (16*(r:ℝ))^k*(2:ℝ)^k=(32*(r:ℝ))^k := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    _ = Q*(P*‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*s)) := by
      rw [← mul_assoc,mul_comm Q P,hPQ,one_mul]
    _ ≤ Q*(C*(2:ℝ)^k*U) := hmul
    _ = ((16*(r:ℝ))^k*(2:ℝ)^k)*(M₁:ℝ)^(∑ j : Fin k, (j.val+1))*C*U := by
      dsimp only [Q]
      ring
    _ = _ := by rw [hpw]; dsimp only [C,U]; ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
noncomputable def halaszNormalizedWeight {k : ℕ} (r M : ℕ)
    (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  min (2*(r:ℝ)+1) ((5/2:ℝ)/(M:ℝ)^(j.val+1)+2*r*|γ j|+
    1/(2*r*((M:ℝ)^(j.val+1))^2*|γ j|))
lemma halasz_weight_normalized {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) (j : Fin k) :
    halaszDoubleWeight r r M M γ j≤
      (M:ℝ)^(j.val+1)*halaszNormalizedWeight r M γ j := by
  let m : ℝ := (M:ℝ)^(j.val+1)
  let g := |γ j|
  have hrR : 0<(r:ℝ) := by exact_mod_cast (show 0< r by omega)
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hm : 1≤ m := one_le_pow₀ hMR
  have hm0 : 0< m := by linarith
  have hg : 0< g := abs_pos.mpr (hγ j)
  have htriv : 2*(r:ℝ)*m+1≤ m*(2*r+1) := by nlinarith
  have he : 8*(r:ℝ)*m*(1/(16*r*m))+2*r*m*g+8*(1/(16*r*m))/g+2=
      m*((5/2:ℝ)/m+2*r*g+1/(2*r*m^2*g)) := by
    field_simp
    ring
  unfold halaszDoubleWeight halaszDoubleWindow halaszNormalizedWeight
  push_cast
  change min (2*((r:ℝ)*m)+1)
      (8*((r:ℝ)*m)*(1/(16*r*m))+2*((r:ℝ)*m)*g+8*(1/(16*r*m))/g+2)≤
    m*min (2*(r:ℝ)+1) ((5/2:ℝ)/m+2*r*g+1/(2*r*m^2*g))
  rw [show 8*((r:ℝ)*m)*(1/(16*r*m))+2*((r:ℝ)*m)*g+8*(1/(16*r*m))/g+2=
      8*(r:ℝ)*m*(1/(16*r*m))+2*r*m*g+8*(1/(16*r*m))/g+2 by ring,he,
    mul_min_of_nonneg _ _ hm0.le]
  apply min_le_min _ le_rfl
  simpa only [mul_assoc] using htriv
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
theorem halasz_distinct_moment {s k n N ℓ : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hn : n+2=s+k) (L : Fin ℓ → Fin (n+2)) (hL : Function.Injective L)
    (hN : (4*(ℓ:ℝ)^2)^2<(N:ℝ)) :
    halaszVinogradovCount (n+2) k N ≤
      2*halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) := by
  have hp := halasz_long_collision_partition (k := k) (N := N) L hL
  have hpR : (halaszVinogradovCount (n+2) k N:ℝ) ≤
      2*((ℓ:ℝ)^2*(halaszRepeatedCount n k N:ℝ)) +
        (halaszFiberEnergy (halaszGoodLongTuples (N := N) L)
          (halaszVinogradovFrequency k):ℝ) := by exact_mod_cast hp
  have hn' : n=s+k-2 := by omega
  have hr : (halaszRepeatedCount n k N:ℝ) ≤ halaszCollisionMoment s k N := by
    rw [hn']
    exact halasz_repeated_count_bound hk N
  have hc : 0≤4*(ℓ:ℝ)^2 := by positivity
  have hsmall := halasz_collision_moment_small hs hk hc hN
  rw [← hn] at hsmall
  have hbad := mul_le_mul_of_nonneg_left hr hc
  have he : (halaszVinogradovCount (n+2) k N:ℝ) <
      2*(halaszFiberEnergy (halaszGoodLongTuples (N := N) L)
        (halaszVinogradovFrequency k):ℝ) := by
    nlinarith only [hpR,hsmall,hbad]
  exact_mod_cast he.le
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_large_prime_divisors {L r m : ℕ} (hL : 0< L) (hm : 0< m)
    (hbound : m< L^r) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ L≤ p) :
    (P.filter (fun p => p∣m)).card< r := by
  let D := P.filter (fun p => p∣m)
  have hsub : D⊆m.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1,hpm,hm.ne'⟩
  have hdvd : (∏ p∈D, p)∣m :=
    (prod_dvd_prod_of_subset D m.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd m)
  have hprod : L^D.card≤∏ p∈D, p := by
    calc
      L^D.card = ∏ _p∈D, L := by simp
      _ ≤ ∏ p∈D, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hP p (mem_filter.mp hp).1).2)
  by_contra! hn
  change r≤ D.card at hn
  have hpow : L^r≤ L^D.card := Nat.pow_le_pow_right hL hn
  have hle := Nat.le_of_dvd hm hdvd
  exact (not_lt_of_ge (hpow.trans (hprod.trans hle))) hbound
lemma halasz_congruent_prime_count {L r N : ℕ} (hL : 0< L) (hN : N≤ L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤ p)
    (a b : Fin N) (hab : a≠b) :
    (P.filter (fun p => (((a.val+1:ℕ):ZMod p)=((b.val+1:ℕ):ZMod p)))).card≤ r := by
  let m := Nat.dist (a.val+1) (b.val+1)
  have hm : 0< m := Nat.dist_pos_of_ne (fun h => hab (Fin.ext (by omega)))
  have hmN : m< N := by dsimp [m,Nat.dist]; have := a.isLt; have := b.isLt; omega
  have hd := halasz_large_prime_divisors hL hm (hmN.trans_le hN) P hP
  apply le_trans _ hd.le
  apply card_le_card
  intro p hp
  obtain ⟨hp,hcong⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,?_⟩
  have hmod := (ZMod.natCast_eq_natCast_iff (a.val+1) (b.val+1) p).mp hcong
  change p∣Nat.dist (a.val+1) (b.val+1)
  rcases le_total (a.val+1) (b.val+1) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact (Nat.modEq_iff_dvd' h).mp hmod
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.modEq_iff_dvd' h).mp hmod.symm
theorem halasz_bad_residue_prime_count {L r N ℓ : ℕ} (hL : 0< L) (hN : N≤ L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤ p)
    (x : Fin ℓ → Fin N) (hx : Function.Injective x) :
    (P.filter (fun p => ¬Function.Injective
      (fun i => (((x i).val+1:ℕ):ZMod p)))).card≤ℓ^2*r := by
  let I := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun ij => ij.1≠ij.2)
  let B := fun ij : Fin ℓ × Fin ℓ => P.filter (fun p =>
    ((((x ij.1).val+1:ℕ):ZMod p)=(((x ij.2).val+1:ℕ):ZMod p)))
  have hsub : (P.filter (fun p => ¬Function.Injective
      (fun i => (((x i).val+1:ℕ):ZMod p))))⊆I.biUnion B := by
    intro p hp
    obtain ⟨hpP,hbad⟩ := mem_filter.mp hp
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hbad
    exact mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hne⟩,
      mem_filter.mpr ⟨hpP,hij⟩⟩
  have hI : I.card≤ℓ^2 := by
    calc
      I.card ≤ (univ : Finset (Fin ℓ × Fin ℓ)).card := card_filter_le _ _
      _ = ℓ^2 := by simp [pow_two]
  calc
    _ ≤ (I.biUnion B).card := card_le_card hsub
    _ ≤ I.card*r := card_biUnion_le_card_mul I B r (fun ij hij =>
      halasz_congruent_prime_count hL hN P hP _ _ (fun h => (mem_filter.mp hij).2 (hx h)))
    _ ≤ ℓ^2*r := Nat.mul_le_mul_right _ hI
theorem halasz_exists_good_prime {L r N ℓ : ℕ} (hL : 0< L) (hN : N≤ L^r)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ L≤ p) (hcard : 2*(ℓ^2*r)< P.card)
    (x y : Fin ℓ → Fin N) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ p∈P, Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p)) ∧
      Function.Injective (fun i => (((y i).val+1:ℕ):ZMod p)) := by
  let Bx := P.filter (fun p => ¬Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p)))
  let By := P.filter (fun p => ¬Function.Injective (fun i => (((y i).val+1:ℕ):ZMod p)))
  by_contra! hn
  have hsub : P⊆Bx∪By := by
    intro p hp
    by_cases hxp : Function.Injective (fun i => (((x i).val+1:ℕ):ZMod p))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hn p hp hxp⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hxp⟩)
  have hbX := halasz_bad_residue_prime_count hL hN P hP x hx
  have hbY := halasz_bad_residue_prime_count hL hN P hP y hy
  have hbad := (card_le_card hsub).trans (card_union_le Bx By)
  change P.card≤ Bx.card+By.card at hbad
  change Bx.card≤ℓ^2*r at hbX
  change By.card≤ℓ^2*r at hbY
  omega
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_fiber_energy_cover {α ι : Type*} {k : ℕ}
    (F : Finset α) (S : Finset ι) (G : ι → Finset α) (f : α → Fin k → ℤ)
    (hcover : ∀ x∈F, ∀ y∈F, f x=f y → ∃ i∈S, x∈G i ∧ y∈G i) :
    halaszFiberEnergy F f≤∑ i∈S, halaszFiberEnergy (G i) f := by
  let T := fun i => ((G i×ˢG i).filter (fun xy => f xy.1=f xy.2))
  have hsub : ((F×ˢF).filter (fun xy => f xy.1=f xy.2))⊆S.biUnion T := by
    intro xy hxy
    obtain ⟨hxy,hf⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨i,hi,hxi,hyi⟩ := hcover xy.1 hx xy.2 hy hf
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨hxi,hyi⟩,hf⟩⟩
  calc
    halaszFiberEnergy F f = ((F×ˢF).filter (fun xy => f xy.1=f xy.2)).card :=
      (halasz_cross_count_self F f).symm
    _ ≤ (S.biUnion T).card := card_le_card hsub
    _ ≤ ∑ i∈S, (T i).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun i _ => halasz_cross_count_self (G i) f)
noncomputable def halaszResidueGoodTuples {n N ℓ : ℕ}
    (L : Fin ℓ → Fin n) (p : ℕ) : Finset (Fin n → Fin N) :=
  univ.filter (fun x => Function.Injective (fun i => (((x (L i)).val+1:ℕ):ZMod p)))
theorem halasz_distinct_energy_prime_cover {n k N ℓ R r : ℕ} (hR : 0< R)
    (hN : N≤ R^r) (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤ p)
    (hcard : 2*(ℓ^2*r)< P.card) (L : Fin ℓ → Fin n) :
    halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) ≤
      ∑ p∈P, halaszFiberEnergy (halaszResidueGoodTuples (N := N) L p)
        (halaszVinogradovFrequency k) := by
  apply halasz_fiber_energy_cover
  intro x hx y hy _
  have hxI := (mem_filter.mp hx).2
  have hyI := (mem_filter.mp hy).2
  obtain ⟨p,hp,hxp,hyp⟩ := halasz_exists_good_prime hR hN P hP hcard
    (x ∘ L) (y ∘ L) hxI hyI
  exact ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hxp⟩,mem_filter.mpr ⟨mem_univ _,hyp⟩⟩
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_finite_power_translate {ι R : Type*} [Fintype ι] [CommSemiring R]
    {k : ℕ} (x y : ι → R)
    (hpower : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j)
    (c : R) : ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, (x i+c)^j=∑ i, (y i+c)^j := by
  intro j _ hjk
  have he (z : ι → R) : (∑ i, (z i+c)^j) =
      ∑ m∈range (j+1), (∑ i, z i^m)*c^(j-m)*(Nat.choose j m:R) := by
    simp only [add_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul,← sum_mul]
  rw [he,he]
  apply sum_congr rfl
  intro m hm
  have hmj : m≤ j := by have := mem_range.mp hm; omega
  have hp : (∑ i, x i^m)=∑ i, y i^m := by
    by_cases hz : m=0
    · simp [hz]
    · exact hpower m (by omega) (hmj.trans hjk)
  rw [hp]
lemma halasz_nat_power_translate_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) (a : ℕ) :
    (∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j) ↔
      (∀ j : ℕ, 1≤ j → j≤ k → ∑ i, (x i+a)^j=∑ i, (y i+a)^j) := by
  constructor
  · exact fun h => halasz_finite_power_translate x y h a
  · intro h j hj hjk
    have hz : ∀ j : ℕ, 1≤ j → j≤ k →
        (∑ i, ((x i:ℤ)+a)^j)=∑ i, ((y i:ℤ)+a)^j := by
      intro j hj hjk
      exact_mod_cast h j hj hjk
    have ht := halasz_finite_power_translate _ _ hz (-(a:ℤ)) j hj hjk
    simp only [add_neg_cancel_right] at ht
    exact_mod_cast ht
lemma halasz_power_vector_eq_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) :
    (fun j : Fin k => ∑ i, x i^(j.val+1)) = (fun j : Fin k => ∑ i, y i^(j.val+1)) ↔
      ∀ j : ℕ, 1≤ j → j≤ k → ∑ i, x i^j=∑ i, y i^j := by
  constructor
  · intro h j hj hjk
    have he := congrFun h (⟨j-1,by omega⟩ : Fin k)
    simpa only [Nat.sub_add_cancel hj] using he
  · intro h
    funext j
    exact h (j.val+1) (by omega) (by omega)
lemma halasz_power_vector_translate_iff {ι : Type*} [Fintype ι] {k : ℕ}
    (x y : ι → ℕ) (a : ℕ) :
    (fun j : Fin k => ∑ i, x i^(j.val+1)) = (fun j : Fin k => ∑ i, y i^(j.val+1)) ↔
      (fun j : Fin k => ∑ i, (x i+a)^(j.val+1)) =
        (fun j : Fin k => ∑ i, (y i+a)^(j.val+1)) := by
  rw [halasz_power_vector_eq_iff,halasz_power_vector_eq_iff]
  exact halasz_nat_power_translate_iff x y a
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Polynomial
open scoped Classical
def halaszShiftedLongShortFrequency {s k N Q : ℕ} (p a : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => (∑ i, ((x.1 i).val+1+a)^(j.val+1)) +
    p^(j.val+1)*halaszNatPowerFrequency k x.2 j
def halaszCommonResidueFrequency {s k N Q : ℕ} (p a : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) : Fin k → ℕ :=
  fun j => halaszNatPowerFrequency k x.1 j +
    ∑ i, (p*((x.2 i).val+1)-a)^(j.val+1)
lemma halasz_common_residue_translate {s k N Q p a : ℕ} (ha : a< p)
    (x y : (Fin k → Fin N) × (Fin s → Fin Q)) :
    halaszCommonResidueFrequency p a x = halaszCommonResidueFrequency p a y ↔
      halaszShiftedLongShortFrequency p a x = halaszShiftedLongShortFrequency p a y := by
  let v (z : (Fin k → Fin N) × (Fin s → Fin Q)) : (Fin k ⊕ Fin s) → ℕ :=
    Sum.elim (fun i => (z.1 i).val+1) (fun i => p*((z.2 i).val+1)-a)
  have hadd (z : (Fin k → Fin N) × (Fin s → Fin Q)) (i : Fin s) :
      p*((z.2 i).val+1)-a+a=p*((z.2 i).val+1) := by
    apply Nat.sub_add_cancel
    exact ha.le.trans (Nat.le_mul_of_pos_right p (by omega))
  have h := halasz_power_vector_translate_iff (k := k) (v x) (v y) a
  have hraw (z : (Fin k → Fin N) × (Fin s → Fin Q)) :
      (fun j : Fin k => ∑ i, v z i^(j.val+1)) = halaszCommonResidueFrequency p a z := by
    funext j
    simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      halaszCommonResidueFrequency,halaszNatPowerFrequency]
  have hshift (z : (Fin k → Fin N) × (Fin s → Fin Q)) :
      (fun j : Fin k => ∑ i, (v z i+a)^(j.val+1)) =
        halaszShiftedLongShortFrequency p a z := by
    funext j
    simp only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hadd,mul_pow,
      ← mul_sum,halaszShiftedLongShortFrequency,halaszNatPowerFrequency]
  rw [hraw,hraw,hshift,hshift] at h
  exact h
lemma halasz_shifted_long_short_congruence {s k N Q : ℕ} (p a r : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin Q)) (j : Fin k) :
    (∑ i, (((X+C (a : ZMod (p^(r+1))))^(j.val+1)).eval
      (halaszLongResidues p r x i))).val % p^(min (j.val+1) (r+1)) =
        halaszShiftedLongShortFrequency p a x j % p^(min (j.val+1) (r+1)) := by
  have hcast : (∑ i, (((X+C (a : ZMod (p^(r+1))))^(j.val+1)).eval
      (halaszLongResidues p r x i))) =
      ((∑ i, ((x.1 i).val+1+a)^(j.val+1) : ℕ) : ZMod (p^(r+1))) := by
    simp only [eval_pow,eval_add,eval_X,eval_C,halaszLongResidues,Nat.cast_sum,
      Nat.cast_pow,Nat.cast_add]
  rw [hcast,ZMod.val_natCast,Nat.mod_mod_of_dvd _
    (pow_dvd_pow p (Nat.min_le_right _ _))]
  have hd : p^(min (j.val+1) (r+1)) ∣
      p^(j.val+1)*halaszNatPowerFrequency k x.2 j :=
    dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.min_le_left _ _)) _
  simp only [halaszShiftedLongShortFrequency,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
    add_zero,Nat.mod_mod]
theorem halasz_shifted_long_short_congruence_energy {s k N Q p r : ℕ} [Fact p.Prime]
    (hkp : k< p) (hrk : r+1≤ k) (a : ℕ)
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    halaszFiberEnergy F (halaszShiftedLongShortFrequency p a) ≤
      (k^k*p^((r+1)*r/2)) * halaszFiberEnergy F
        (fun x => (halaszShiftedLongShortFrequency p a x,halaszLongResidues p r x)) := by
  apply halasz_mixed_congruence_energy_triangular hkp hrk
    (fun j => (X+C (a : ZMod (p^(r+1))))^(j.val+1))
  · intro j
    have hb : (X+C (a : ZMod (p^(r+1)))).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    simpa only [Nat.mul_one] using natDegree_pow_le_of_le (j.val+1) hb
  · intro j
    simp only [coeff_X_add_C_pow,Nat.choose_self,Nat.sub_self,pow_zero,
      Nat.cast_one,mul_one,isUnit_one]
  · intro x hx
    simpa only [halaszLongResidues,map_natCast] using hF x hx
  · exact fun x _ j => halasz_shifted_long_short_congruence p a r x j
lemma halasz_shifted_long_short_refined_energy {s k N Q p r : ℕ}
    (hp : 0< p) (a : ℕ) (hN : N< p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q))) :
    halaszFiberEnergy F
      (fun x => (halaszShiftedLongShortFrequency p a x,halaszLongResidues p r x)) ≤
        N^k * halaszVinogradovCount s k Q := by
  have he : halaszFiberEnergy F
      (fun x => (halaszShiftedLongShortFrequency p a x,halaszLongResidues p r x)) =
      halaszFiberEnergy F (fun x => (x.1,halaszNatPowerFrequency k x.2)) := by
    apply halasz_fiber_energy_congr
    intro x _ y _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hf,hz⟩
      have hxy := halasz_long_residues_injective hN y x hz
      refine ⟨hxy,?_⟩
      funext j
      have hj := congrFun hf j
      simp only [halaszShiftedLongShortFrequency,hxy] at hj
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) (Nat.add_left_cancel hj)
    · rintro ⟨hz,hf⟩
      constructor
      · funext j
        simp only [halaszShiftedLongShortFrequency,hz,hf]
      · funext i
        simp only [halaszLongResidues,hz]
  rw [he]
  calc
    _ ≤ halaszFiberEnergy
        ((univ : Finset (Fin k → Fin N)) ×ˢ (univ : Finset (Fin s → Fin Q)))
        (fun x => (x.1,halaszNatPowerFrequency k x.2)) :=
      halasz_fiber_energy_mono (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) _
    _ = _ := by
      rw [halasz_fiber_energy_product,halasz_nat_power_energy]
      simp
theorem halasz_common_residue_energy {s k N Q p r a : ℕ} [Fact p.Prime]
    (hkp : k< p) (hrk : r+1≤ k) (ha : a< p) (hN : N< p^(r+1))
    (F : Finset ((Fin k → Fin N) × (Fin s → Fin Q)))
    (hF : ∀ x∈F, Function.Injective
      (fun i => (((x.1 i).val+1:ℕ) : ZMod p))) :
    halaszFiberEnergy F (halaszCommonResidueFrequency p a) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k Q) := by
  have he : halaszFiberEnergy F (halaszCommonResidueFrequency p a) =
      halaszFiberEnergy F (halaszShiftedLongShortFrequency p a) := by
    exact halasz_fiber_energy_congr F _ _ (fun x _ y _ =>
      halasz_common_residue_translate ha y x)
  rw [he]
  exact (halasz_shifted_long_short_congruence_energy hkp hrk a F hF).trans
    (Nat.mul_le_mul_left _ (halasz_shifted_long_short_refined_energy
      (Fact.out : p.Prime).pos a hN F))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def halaszResidueQuotient {M : ℕ} (p : ℕ) (x : Fin M) : Fin (M/p+1) :=
  ⟨x.val/p,lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt x.isLt)) (Nat.lt_succ_self _)⟩
def halaszResidueIndex {M p : ℕ} (hp : 0< p) (x : Fin M) : Fin p :=
  ⟨x.val%p,Nat.mod_lt _ hp⟩
lemma halasz_residue_quotient_recover {M p : ℕ} (hp : 0< p) (b : Fin p)
    (x : Fin M) (hx : halaszResidueIndex hp x=b) :
    p*((halaszResidueQuotient p x).val+1)-(p-1-b.val)=x.val+1 := by
  have hm : x.val%p=b.val := congrArg Fin.val hx
  have hd := Nat.mod_add_div x.val p
  dsimp [halaszResidueQuotient]
  rw [Nat.mul_add,Nat.mul_one]
  omega
lemma halasz_residue_quotient_injOn {M p : ℕ} (hp : 0< p) (b : Fin p) :
    Set.InjOn (halaszResidueQuotient (M := M) p)
      ((univ.filter (fun x : Fin M => halaszResidueIndex hp x=b)) : Set (Fin M)) := by
  intro x hx y hy hxy
  apply Fin.ext
  have hx' : x.val%p=b.val := congrArg Fin.val (mem_filter.mp hx).2
  have hy' : y.val%p=b.val := congrArg Fin.val (mem_filter.mp hy).2
  have hd : x.val/p=y.val/p := congrArg Fin.val hxy
  change x.val/p=y.val/p at hd
  have hdx := Nat.mod_add_div x.val p
  have hdy := Nat.mod_add_div y.val p
  rw [hd] at hdx
  omega
def halaszResidueTupleQuotient {s k N M : ℕ} (p : ℕ)
    (x : (Fin k → Fin N) × (Fin s → Fin M)) :
    (Fin k → Fin N) × (Fin s → Fin (M/p+1)) :=
  (x.1,fun i => halaszResidueQuotient p (x.2 i))
lemma halasz_residue_tuple_quotient_injOn {s k N M p : ℕ} (hp : 0< p)
    (Z : Finset (Fin k → Fin N)) (b : Fin p) :
    Set.InjOn (halaszResidueTupleQuotient (s := s) (k := k) (N := N) (M := M) p)
      ((Z×ˢFintype.piFinset (fun _ : Fin s =>
        univ.filter (fun x => halaszResidueIndex hp x=b))) :
          Finset ((Fin k → Fin N) × (Fin s → Fin M))) := by
  intro x hx y hy hxy
  apply Prod.ext
  · exact congrArg (fun z : (Fin k → Fin N) × (Fin s → Fin (M/p+1)) => z.1) hxy
  · funext i
    apply halasz_residue_quotient_injOn hp b
    · exact Fintype.mem_piFinset.mp (mem_product.mp hx).2 i
    · exact Fintype.mem_piFinset.mp (mem_product.mp hy).2 i
    · exact congrFun (congrArg
        (fun z : (Fin k → Fin N) × (Fin s → Fin (M/p+1)) => z.2) hxy) i
lemma halasz_residue_tuple_trace {s k N M p : ℕ} (hp : 0< p)
    (Z : Finset (Fin k → Fin N)) (b : Fin p)
    (x : (Fin k → Fin N) × (Fin s → Fin M))
    (hx : x∈Z×ˢFintype.piFinset (fun _ : Fin s =>
      univ.filter (fun x => halaszResidueIndex hp x=b))) :
    halaszCommonResidueFrequency p (p-1-b.val) (halaszResidueTupleQuotient p x) =
      fun j => halaszNatPowerFrequency k x.1 j + halaszNatPowerFrequency k x.2 j := by
  funext j
  dsimp [halaszCommonResidueFrequency,halaszResidueTupleQuotient,halaszNatPowerFrequency]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [halasz_residue_quotient_recover hp b (x.2 i)
    (mem_filter.mp (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i)).2]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma halasz_torus_power_sum_bound {ι : Type*} {k : ℕ} (S : Finset ι)
    (F : (Fin k → AddCircle (1:ℝ)) → ℂ)
    (G : ι → (Fin k → AddCircle (1:ℝ)) → ℂ)
    (hF : Continuous F) (hG : ∀ b∈S, Continuous (G b)) (n : ℕ) :
    (∫ α, ‖F α‖^2 * ‖∑ b∈S, G b α‖^(n+1) ∂halaszVinogradovHaar k) ≤
      (S.card:ℝ)^n * ∑ b∈S,
        ∫ α, ‖F α‖^2 * ‖G b α‖^(n+1) ∂halaszVinogradovHaar k := by
  have hi (b : ι) (hb : b∈S) : Integrable
      (fun α => ‖F α‖^2 * ‖G b α‖^(n+1)) (halaszVinogradovHaar k) :=
    halasz_torus_integrable _ ((hF.norm.pow 2).mul ((hG b hb).norm.pow _))
  have hpoint (α : Fin k → AddCircle (1:ℝ)) :
      ‖F α‖^2 * ‖∑ b∈S, G b α‖^(n+1) ≤
        (S.card:ℝ)^n * ∑ b∈S, ‖F α‖^2 * ‖G b α‖^(n+1) := by
    have hs := pow_sum_le_card_mul_sum_pow
      (s := S) (f := fun b => ‖G b α‖) (fun b _ => norm_nonneg (G b α)) n
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun b => G b α)) (n+1)
    calc
      _ ≤ ‖F α‖^2 * ((S.card:ℝ)^n * ∑ b∈S, ‖G b α‖^(n+1)) :=
        mul_le_mul_of_nonneg_left (hn.trans hs) (sq_nonneg _)
      _ = _ := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro b _
        ring
  calc
    _ ≤ ∫ α, (S.card:ℝ)^n * ∑ b∈S, ‖F α‖^2 * ‖G b α‖^(n+1)
        ∂halaszVinogradovHaar k := by
      apply integral_mono
      · exact halasz_torus_integrable _ ((hF.norm.pow 2).mul
          ((continuous_finsetSum S hG).norm.pow _))
      · exact (integrable_finsetSum S hi).const_mul _
      · exact hpoint
    _ = _ := by rw [integral_const_mul,integral_finsetSum S hi]
theorem halasz_residue_average_energy {ι κ : Type*} {k p s : ℕ}
    (hs : 0< s) (F : Finset ι) (G : Finset κ) (c : κ → Fin p)
    (f : ι → Fin k → ℤ) (g : κ → Fin k → ℤ) (B : ℕ)
    (hB : ∀ b : Fin p,
      halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G.filter (fun x => c x=b)))
        (fun x => f x.1+∑ i, g (x.2 i)) ≤ B) :
    halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G))
      (fun x => f x.1+∑ i, g (x.2 i)) ≤ p^(2*s)*B := by
  have hsplit (α : Fin k → AddCircle (1:ℝ)) :
      halaszFinitePhase G g α =
        ∑ b : Fin p, halaszFinitePhase (G.filter (fun x => c x=b)) g α := by
    exact (sum_fiberwise_of_maps_to (s := G) (t := univ) (g := c)
      (fun _ _ => mem_univ _) (fun x => halaszVinogradovCharacter (g x) α)).symm
  have h := halasz_torus_power_sum_bound (univ : Finset (Fin p))
    (halaszFinitePhase F f)
    (fun b => halaszFinitePhase (G.filter (fun x => c x=b)) g)
    (halasz_finite_phase_continuous F f)
    (fun b _ => halasz_finite_phase_continuous _ g) (2*s-1)
  have hexp : 2*s-1+1=2*s := by omega
  simp_rw [hexp,← hsplit,halasz_finite_mixed_moment] at h
  have hb (b : Fin p) :
      (halaszFiberEnergy (F×ˢFintype.piFinset (fun _ : Fin s => G.filter (fun x => c x=b)))
        (fun x => f x.1+∑ i, g (x.2 i)) : ℝ) ≤ B := by
    exact_mod_cast hB b
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun b _ => hb b)) (by positivity))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hp : (p:ℝ)^(2*s-1)*((p:ℝ)*B)=(p:ℝ)^(2*s)*B := by
    rw [← mul_assoc,← pow_succ,hexp]
  rw [hp] at hh
  exact_mod_cast hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_fixed_residue_moment {s k N M p r : ℕ} [Fact p.Prime]
    (hkp : k< p) (hrk : r+1≤ k) (hN : N< p^(r+1))
    (Z : Finset (Fin k → Fin N))
    (hZ : ∀ z∈Z, Function.Injective (fun i => (((z i).val+1:ℕ):ZMod p))) (b : Fin p) :
    halaszFiberEnergy
      (Z×ˢFintype.piFinset (fun _ : Fin s =>
        univ.filter (fun x : Fin M => halaszResidueIndex (Fact.out : p.Prime).pos x=b)))
      (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) ≤
      (k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k (M/p+1)) := by
  let F := Z×ˢFintype.piFinset (fun _ : Fin s =>
    univ.filter (fun x : Fin M => halaszResidueIndex (Fact.out : p.Prime).pos x=b))
  let q := halaszResidueTupleQuotient (s := s) (k := k) (N := N) (M := M) p
  let I := F.image q
  have hq : Set.InjOn q F := halasz_residue_tuple_quotient_injOn (Fact.out : p.Prime).pos Z b
  have hI : ∀ x∈I, Function.Injective (fun i => (((x.1 i).val+1:ℕ):ZMod p)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hZ y.1 (mem_product.mp hy).1
  have ha : p-1-b.val< p := by have := b.isLt; omega
  have he := halasz_fiber_energy_transfer F q hq
    (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j)
    (halaszCommonResidueFrequency p (p-1-b.val))
    (fun x hx => halasz_residue_tuple_trace (Fact.out : p.Prime).pos Z b x hx)
  have hb := halasz_common_residue_energy (a := p-1-b.val) (r := r)
    (s := s) (N := N) (Q := M/p+1) hkp hrk ha hN I hI
  apply he.trans_le
  convert! hb using 1
  congr 1
  ext z
  simp only [I,mem_image]
theorem halasz_nonsingular_moment {s k N M p r : ℕ} [Fact p.Prime]
    (hs : 0< s) (hkp : k< p) (hrk : r+1≤ k) (hN : N< p^(r+1))
    (Z : Finset (Fin k → Fin N))
    (hZ : ∀ z∈Z, Function.Injective (fun i => (((z i).val+1:ℕ):ZMod p))) :
    halaszFiberEnergy (Z×ˢ(univ : Finset (Fin s → Fin M)))
      (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) ≤
      p^(2*s) * ((k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k (M/p+1))) := by
  let f (z : Fin k → Fin N) : Fin k → ℤ := fun j => halaszNatPowerFrequency k z j
  let g (x : Fin M) : Fin k → ℤ := fun j => ((x.val+1)^(j.val+1):ℕ)
  have he (G : Finset (Fin M)) :
      halaszFiberEnergy (Z×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x => f x.1+∑ i, g (x.2 i)) =
      halaszFiberEnergy (Z×ˢFintype.piFinset (fun _ : Fin s => G))
        (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) := by
    rw [← halasz_fiber_energy_natCast]
    congr 1
    funext x j
    simp only [f,g,Pi.add_apply,Finset.sum_apply,halaszNatPowerFrequency,Nat.cast_add,Nat.cast_sum]
  have hh := halasz_residue_average_energy hs Z (univ : Finset (Fin M))
    (halaszResidueIndex (Fact.out : p.Prime).pos) f g
    ((k^k*p^((r+1)*r/2)) * (N^k*halaszVinogradovCount s k (M/p+1)))
    (by
      intro b
      rw [he]
      exact halasz_fixed_residue_moment hkp hrk hN Z hZ b)
  rw [he] at hh
  simpa only [Fintype.piFinset_univ] using hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_residue_good_product (s k N p : ℕ) :
    halaszFiberEnergy
      (halaszResidueGoodTuples (N := N) (fun i : Fin k => i.castAdd s) p)
      (halaszVinogradovFrequency k) =
    halaszFiberEnergy
      ((univ.filter (fun z : Fin k → Fin N => Function.Injective
        (fun i => (((z i).val+1:ℕ):ZMod p))))×ˢ(univ : Finset (Fin s → Fin N)))
      (fun x j => halaszNatPowerFrequency k x.1 j+halaszNatPowerFrequency k x.2 j) := by
  let Z := (univ : Finset (Fin k → Fin N)).filter (fun z => Function.Injective
    (fun i => (((z i).val+1:ℕ):ZMod p)))
  let F := Z×ˢ(univ : Finset (Fin s → Fin N))
  let e := halaszTupleJoin k s N
  have himage : F.image e =
      halaszResidueGoodTuples (N := N) (fun i : Fin k => i.castAdd s) p := by
    ext x
    constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      have hzI := (mem_filter.mp (mem_product.mp hz).1).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [e,halaszTupleJoin,Equiv.coe_fn_mk,Fin.append_left] using hzI
    · intro hx
      refine mem_image.mpr ⟨e.symm x,?_,e.apply_symm_apply x⟩
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      exact (mem_filter.mp hx).2
  have hf (z : (Fin k → Fin N) × (Fin s → Fin N)) :
      halaszVinogradovFrequency k (e z) =
        (fun j => ((halaszNatPowerFrequency k z.1 j+
          halaszNatPowerFrequency k z.2 j:ℕ):ℤ)) := by
    funext j
    simp only [halaszVinogradovFrequency,e,halaszTupleJoin,Equiv.coe_fn_mk,
      Fin.sum_univ_add,Fin.append_left,Fin.append_right,halaszNatPowerFrequency,
      Nat.cast_add,Nat.cast_sum]
  have he := halasz_fiber_energy_transfer F e e.injective.injOn
    (fun z j => ((halaszNatPowerFrequency k z.1 j+
      halaszNatPowerFrequency k z.2 j:ℕ):ℤ)) (halaszVinogradovFrequency k)
    (fun z _ => hf z)
  rw [halasz_fiber_energy_natCast] at he
  convert! he.symm using 1
  congr 1
  convert! himage.symm using 1
  ext x
  simp only [mem_image]
theorem halasz_residue_good_moment {s k N p : ℕ} [Fact p.Prime]
    (hs : 0< s) (hk : 0< k) (hkp : k< p) (hNp : N< p^k) :
    halaszFiberEnergy
      (halaszResidueGoodTuples (N := N) (fun i : Fin k => i.castAdd s) p)
      (halaszVinogradovFrequency k) ≤
      p^(2*s)*((k^k*p^(k*(k-1)/2))*(N^k*halaszVinogradovCount s k (N/p+1))) := by
  rw [halasz_residue_good_product]
  have hk1 : k-1+1=k := Nat.sub_add_cancel hk
  have h := halasz_nonsingular_moment (s := s) (M := N) (r := k-1) hs hkp (by omega)
    (by simpa only [hk1] using hNp)
    ((univ : Finset (Fin k → Fin N)).filter (fun z => Function.Injective
      (fun i => (((z i).val+1:ℕ):ZMod p))))
    (fun z hz => (mem_filter.mp hz).2)
  simpa only [hk1] using h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_distinct_moment_total {s k m N ℓ : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hm : m=s+k) (L : Fin ℓ → Fin m) (hL : Function.Injective L)
    (hN : (4*(ℓ:ℝ)^2)^2<(N:ℝ)) :
    halaszVinogradovCount m k N ≤
      2*halaszFiberEnergy (halaszGoodLongTuples (N := N) L) (halaszVinogradovFrequency k) := by
  obtain ⟨n,hn⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
  have hnk : n+2=s+k := hn.symm.trans hm
  clear hm
  subst m
  exact halasz_distinct_moment hs hk hnk L hL hN
theorem halasz_vinogradov_prime_sum {s k N R : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hsize : (4*(k:ℝ)^2)^2<(N:ℝ)) (hkR : k< R) (hNR : N< R^k)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤ p)
    (hcard : 2*(k^2*k)< P.card) :
    halaszVinogradovCount (k+s) k N ≤
      2*∑ p∈P, p^(2*s)*((k^k*p^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/p+1))) := by
  let L : Fin k → Fin (k+s) := fun i => i.castAdd s
  have hL : Function.Injective L := Fin.castAdd_injective k s
  have hD := halasz_distinct_moment_total hs hk (Nat.add_comm k s) L hL hsize
  have hC := halasz_distinct_energy_prime_cover (k := k) (N := N)
    (by omega : 0< R) hNR.le P hP hcard L
  apply hD.trans
  apply Nat.mul_le_mul_left 2
  apply hC.trans
  apply sum_le_sum
  intro p hp
  have : Fact p.Prime := ⟨(hP p hp).1⟩
  have hNp : N< p^k := hNR.trans_le (Nat.pow_le_pow_left (hP p hp).2 k)
  exact halasz_residue_good_moment hs (by omega) (lt_of_lt_of_le hkR (hP p hp).2) hNp
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem halasz_vinogradov_count_mono (s k : ℕ) {N M : ℕ} (hNM : N≤ M) :
    halaszVinogradovCount s k N≤ halaszVinogradovCount s k M := by
  let e : (Fin s → Fin N) → (Fin s → Fin M) := fun x i => (x i).castLE hNM
  have he : Function.Injective e := by
    intro x y h
    funext i
    exact Fin.castLE_injective hNM (congrFun h i)
  have hf (x : Fin s → Fin N) :
      halaszNatPowerFrequency k (e x)=halaszNatPowerFrequency k x := rfl
  have hm := halasz_fiber_energy_mono
    (subset_univ ((univ : Finset (Fin s → Fin N)).image e)) (halaszNatPowerFrequency k)
  rw [halasz_nat_power_energy] at hm
  have ht := halasz_fiber_energy_transfer (univ : Finset (Fin s → Fin N)) e he.injOn
    (halaszNatPowerFrequency k) (halaszNatPowerFrequency k) (fun x _ => hf x)
  rw [halasz_nat_power_energy] at ht
  apply ht.trans_le
  convert! hm using 1
  congr 1
  ext x
  simp only [mem_image]
theorem halasz_vinogradov_prime_recurrence {s k N R B : ℕ} (hs : 0< s) (hk : 2≤ k)
    (hsize : (4*(k:ℝ)^2)^2<(N:ℝ)) (hkR : k< R) (hNR : N< R^k)
    (P : Finset ℕ) (hP : ∀ p∈P, p.Prime ∧ R≤ p ∧ p≤ B)
    (hcard : 2*(k^2*k)< P.card) :
    halaszVinogradovCount (k+s) k N ≤
      2*P.card*(B^(2*s)*((k^k*B^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/R+1)))) := by
  have h := halasz_vinogradov_prime_sum hs hk hsize hkR hNR P
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hcard
  have hb : ∀ p∈P, p^(2*s)*((k^k*p^(k*(k-1)/2))*
      (N^k*halaszVinogradovCount s k (N/p+1))) ≤
      B^(2*s)*((k^k*B^(k*(k-1)/2))*(N^k*halaszVinogradovCount s k (N/R+1))) := by
    intro p hp
    have hpB := (hP p hp).2.2
    have hdiv : N/p+1≤ N/R+1 := Nat.add_le_add_right
      (Nat.div_le_div_left (hP p hp).2.1 (by omega : 0< R)) 1
    have hcount := halasz_vinogradov_count_mono s k hdiv
    gcongr
  apply h.trans
  have hsum := sum_le_sum hb
  simp only [sum_const,nsmul_eq_mul] at hsum
  calc
    _ ≤ 2*(P.card*(B^(2*s)*((k^k*B^(k*(k-1)/2))*
      (N^k*halaszVinogradovCount s k (N/R+1))))) := Nat.mul_le_mul_left 2 hsum
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical Topology
lemma halasz_theta_eventually_lower :
    ∀ᶠ x : ℝ in atTop, x/4≤ Chebyshev.theta x := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlog := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/32)
  have hshift : Tendsto (fun x : ℝ => x+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_id
  have hroot : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hlog2 : (1:ℝ)/2≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  filter_upwards [hshift.eventually hlog,hroot.eventually (eventually_ge_atTop (16*|C|)),
    eventually_ge_atTop (4:ℝ)] with x hl hs hx
  have hx0 : 0≤ x := by linarith
  have hxs := Real.sq_sqrt hx0
  have hlogx : Real.log (x+2)≤ x/16 := by
    change ‖Real.log (x+2)‖≤(1/32:ℝ)*‖x+2‖ at hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (by linarith : 0≤ x+2)] at hl
    have ha := le_abs_self (Real.log (x+2))
    linarith
  have hsC : C*Real.sqrt x≤ x/16 := by
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
    have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x)
    nlinarith only [hm,hc,hxs]
  have hpsi := Chebyshev.psi_ge' hx0
  have htheta := hC x
  have hhalf := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0≤ x-1)
  linarith
lemma halasz_theta_upper {x : ℝ} (hx : 0≤ x) : Chebyshev.theta x≤2*x := by
  have hl : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have h4 : Real.log 4≤2 := by
    have he : Real.log 4=2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
    linarith
  exact (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right h4 hx)
def halaszPrimeSupply (R : ℕ) : Finset ℕ := Nat.primesLE (16*R)\Nat.primesLE R
lemma halasz_prime_supply_mem {R p : ℕ} (hp : p∈halaszPrimeSupply R) :
    p.Prime ∧ R< p ∧ p≤16*R := by
  have h := mem_sdiff.mp hp
  have ha := Nat.mem_primesLE.mp h.1
  have hb : ¬p≤ R := by intro he; exact h.2 (Nat.mem_primesLE.mpr ⟨he,ha.2⟩)
  exact ⟨ha.2,by omega,ha.1⟩
lemma halasz_prime_supply_mass (R : ℕ) :
    (∑ p∈halaszPrimeSupply R, Real.log (p:ℝ)) =
      Chebyshev.theta (16*(R:ℝ))-Chebyshev.theta (R:ℝ) := by
  rw [show 16*(R:ℝ)=((16*R:ℕ):ℝ) by push_cast; rfl,
    Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
  apply (eq_sub_iff_add_eq).mpr
  exact sum_sdiff (f := fun p : ℕ => Real.log (p:ℝ))
    (Nat.primesLE_mono (by omega : R≤16*R))
theorem halasz_prime_supply_card :
    ∀ᶠ R : ℕ in atTop, Real.sqrt (R:ℝ)≤(halaszPrimeSupply R).card := by
  have ht : Tendsto (fun R : ℕ => 16*(R:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<16)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [ht.eventually halasz_theta_eventually_lower,ht.eventually hlog,
    eventually_ge_atTop (1:ℕ)] with R htheta hl hR
  have hR0 : (0:ℝ)< R := by exact_mod_cast (by omega : 0< R)
  have hs0 : 0< Real.sqrt (R:ℝ) := Real.sqrt_pos.mpr hR0
  have hlogBound : Real.log (16*(R:ℝ))≤ Real.sqrt (R:ℝ) := by
    change ‖Real.log (16*(R:ℝ))‖≤(1/4:ℝ)*‖(16*(R:ℝ))^(1/2:ℝ)‖ at hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (Real.rpow_nonneg (by positivity) _),← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0:ℝ)≤16)] at hl
    norm_num at hl
    linarith [le_abs_self (Real.log (16*(R:ℝ)))]
  have hmass : 2*(R:ℝ)≤∑ p∈halaszPrimeSupply R, Real.log (p:ℝ) := by
    rw [halasz_prime_supply_mass]
    have hu := halasz_theta_upper hR0.le
    linarith
  have hsum : (∑ p∈halaszPrimeSupply R, Real.log (p:ℝ)) ≤
      ((halaszPrimeSupply R).card:ℝ)*Real.sqrt (R:ℝ) := by
    calc
      _ ≤ ∑ _p∈halaszPrimeSupply R, Real.sqrt (R:ℝ) := by
        apply sum_le_sum
        intro p hp
        have h := halasz_prime_supply_mem hp
        exact (Real.log_le_log (by exact_mod_cast h.1.pos)
          (by exact_mod_cast h.2.2)).trans hlogBound
      _ = _ := by simp
  have hs := Real.sq_sqrt hR0.le
  nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
theorem halasz_classical_step : ∃ R₀ : ℕ, ∀ s k N R : ℕ,
    0< s → 2≤ k → (4*(k:ℝ)^2)^2<(N:ℝ) → k< R → N< R^k →
    R₀≤ R → (2*(k^2*k)+1)^2≤ R →
    halaszVinogradovCount (k+s) k N ≤
      2*(2*(k^2*k)+1)*((16*R)^(2*s)*((k^k*(16*R)^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/R+1)))) := by
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp halasz_prime_supply_card
  refine ⟨R₀,?_⟩
  intro s k N R hs hk hsize hkR hNR hR0 hmany
  have hroot : ((2*(k^2*k)+1:ℕ):ℝ)≤ Real.sqrt (R:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hmany
  have hcard : 2*(k^2*k)+1≤(halaszPrimeSupply R).card := by
    exact_mod_cast hroot.trans (hR₀ R hR0)
  obtain ⟨P,hP,hPcard⟩ := exists_subset_card_eq hcard
  have hb : ∀ p∈P, p.Prime ∧ R≤ p ∧ p≤16*R := by
    intro p hp
    have hh := halasz_prime_supply_mem (hP hp)
    exact ⟨hh.1,hh.2.1.le,hh.2.2⟩
  have h := halasz_vinogradov_prime_recurrence hs hk hsize hkR hNR P hb
    (by rw [hPcard]; omega)
  simpa only [hPcard] using h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_scale_factor {k : ℕ} {x R Q a e : ℝ}
    (hx : 0< x) (hR : 0< R) (hQ : 0≤ Q) (he : 0≤ e) (hae : e≤ a)
    (hRQ : Q≤2*x/R) (hRx : R≤2*x^(1/(k:ℝ))) :
    R^a*x^k*Q^e ≤ 2^a*x^((k:ℝ)+e+(a-e)/(k:ℝ)) := by
  have hbase : 0≤ R^a*x^k := mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hx.le _)
  have hfirst : R^a*x^k*(2*x/R)^e =
      2^e*x^((k:ℝ)+e)*R^(a-e) := by
    rw [Real.div_rpow (by positivity : 0≤2*x) hR.le,
      Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.le,
      Real.rpow_add hx,Real.rpow_natCast,Real.rpow_sub hR]
    field_simp
  have hlast : 2^e*x^((k:ℝ)+e)*(2*x^(1/(k:ℝ)))^(a-e) =
      2^a*x^((k:ℝ)+e+(a-e)/(k:ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le]
    have htwo : (2:ℝ)^e*2^(a-e)=2^a := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring
    have hxexp : (1/(k:ℝ))*(a-e)=(a-e)/(k:ℝ) := by ring
    rw [hxexp]
    calc
      _ = (2^e*2^(a-e))*(x^((k:ℝ)+e)*x^((a-e)/(k:ℝ))) := by ring
      _ = _ := by rw [htwo,← Real.rpow_add hx]
  calc
    _ ≤ R^a*x^k*(2*x/R)^e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hQ hRQ he) hbase
    _ = 2^e*x^((k:ℝ)+e)*R^(a-e) := hfirst
    _ ≤ 2^e*x^((k:ℝ)+e)*(2*x^(1/(k:ℝ)))^(a-e) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRx (sub_nonneg.mpr hae))
      positivity
    _ = _ := hlast
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
noncomputable def halaszRootScale (N k : ℕ) : ℕ := ⌊(N:ℝ)^(1/(k:ℝ))⌋₊+1
lemma halasz_root_scale_pos (N k : ℕ) : 0< halaszRootScale N k := by
  unfold halaszRootScale
  omega
lemma halasz_root_scale_lt {N k : ℕ} (hk : 0< k) : N<(halaszRootScale N k)^k := by
  have hroot : 0≤(N:ℝ)^(1/(k:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlt : (N:ℝ)^(1/(k:ℝ))<(halaszRootScale N k:ℝ) := by
    simpa only [halaszRootScale,Nat.cast_add,Nat.cast_one] using
      Nat.lt_floor_add_one ((N:ℝ)^(1/(k:ℝ)))
  have hp := pow_lt_pow_left₀ hlt hroot hk.ne'
  have he : ((N:ℝ)^(1/(k:ℝ)))^k=(N:ℝ) := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hk.ne'
  rw [he] at hp
  exact_mod_cast hp
lemma halasz_root_scale_upper {N k : ℕ} (hN : 1≤ N) :
    (halaszRootScale N k:ℝ)≤2*(N:ℝ)^(1/(k:ℝ)) := by
  have hroot : 1≤(N:ℝ)^(1/(k:ℝ)) := Real.one_le_rpow
    (by exact_mod_cast hN) (by positivity)
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/(k:ℝ)))
  simp only [halaszRootScale,Nat.cast_add,Nat.cast_one]
  linarith
lemma halasz_root_scale_large {N k T : ℕ} (hk : 0< k) (hT : T^k≤ N) :
    T< halaszRootScale N k := by
  by_contra! h
  have hpow := Nat.pow_le_pow_left h k
  have hstrict := halasz_root_scale_lt (N := N) hk
  omega
lemma halasz_root_scale_le_endpoint {N k : ℕ} (hk : 2≤ k) (hN : 2^k≤ N) :
    halaszRootScale N k≤ N := by
  let x := (N:ℝ)^(1/(k:ℝ))
  have hk0 : k≠0 := by omega
  have hx0 : 0≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hxk : x^k=(N:ℝ) := by
    simpa only [x,one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hk0
  have hx2 : (2:ℝ)≤ x := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hx0 hk0
    have hN' : (2:ℝ)^k≤(N:ℝ) := by exact_mod_cast hN
    rw [hxk] at hh
    linarith
  have hsquare : x^2≤ x^k := pow_le_pow_right₀ (by linarith : 1≤ x) hk
  have hfloor := Nat.floor_le hx0
  have hreal : (halaszRootScale N k:ℝ)≤(N:ℝ) := by
    simp only [halaszRootScale,Nat.cast_add,Nat.cast_one]
    change (⌊x⌋₊:ℝ)+1≤(N:ℝ)
    rw [hxk] at hsquare
    nlinarith
  exact_mod_cast hreal
lemma halasz_division_endpoint {N R : ℕ} (hR : 0< R) (hRN : R≤ N) :
    ((N/R+1:ℕ):ℝ)≤2*(N:ℝ)/(R:ℝ) := by
  have hr : (0:ℝ)< R := by exact_mod_cast hR
  have hone : (1:ℝ)≤(N:ℝ)/(R:ℝ) :=
    (le_div_iff₀ hr).mpr (by simpa only [one_mul] using
      (show (R:ℝ)≤ N by exact_mod_cast hRN))
  have hd : ((N/R:ℕ):ℝ)≤(N:ℝ)/(R:ℝ) := Nat.cast_div_le
  push_cast
  rw [show 2*(N:ℝ)/(R:ℝ)=2*((N:ℝ)/(R:ℝ)) by ring]
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
def halaszStepExponent (s k : ℕ) : ℕ := 2*s+k*(k-1)/2
theorem halasz_normalize_classical_bound {s k N R : ℕ} {A e : ℝ}
    (hN : 0< N) (hR : 0< R) (hRN : R≤ N)
    (hroot : (R:ℝ)≤2*(N:ℝ)^(1/(k:ℝ))) (hA : 0≤ A)
    (he : 0≤ e) (hea : e≤(halaszStepExponent s k:ℝ))
    (hshort : (halaszVinogradovCount s k (N/R+1):ℝ)≤ A*((N/R+1:ℕ):ℝ)^e)
    (hstep : halaszVinogradovCount (k+s) k N ≤
      2*(2*(k^2*k)+1)*((16*R)^(2*s)*((k^k*(16*R)^(k*(k-1)/2))*
        (N^k*halaszVinogradovCount s k (N/R+1))))) :
    (halaszVinogradovCount (k+s) k N:ℝ) ≤
      (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(halaszStepExponent s k)))*
        (N:ℝ)^((k:ℝ)+e+((halaszStepExponent s k:ℝ)-e)/(k:ℝ)) := by
  let a := halaszStepExponent s k
  let C : ℝ := 2*(2*(k^2*k)+1)*(k:ℝ)^k*16^a
  have hC : 0≤ C := by dsimp [C]; positivity
  have hN0 : (0:ℝ)< N := by exact_mod_cast hN
  have hR0 : (0:ℝ)< R := by exact_mod_cast hR
  have hnat : halaszVinogradovCount (k+s) k N ≤
      (2*(2*(k^2*k)+1)*k^k*16^a)*R^a*N^k*halaszVinogradovCount s k (N/R+1) := by
    convert! hstep using 1
    simp only [a,halaszStepExponent,pow_add,mul_pow]
    ring
  have hreal : (halaszVinogradovCount (k+s) k N:ℝ) ≤
      C*(R:ℝ)^a*(N:ℝ)^k*(halaszVinogradovCount s k (N/R+1):ℝ) := by
    dsimp only [C]
    exact_mod_cast hnat
  have hscale := halasz_scale_factor hN0 hR0 (by positivity : (0:ℝ)≤(N/R+1:ℕ))
    he hea (halasz_division_endpoint hR hRN) hroot
  rw [Real.rpow_natCast] at hscale
  have hmul := mul_le_mul_of_nonneg_left hscale (mul_nonneg hA hC)
  have h32 : (16:ℝ)^a*2^a=(32:ℝ)^a := by rw [← mul_pow]; norm_num
  calc
    (halaszVinogradovCount (k+s) k N:ℝ)
        ≤ C*(R:ℝ)^a*(N:ℝ)^k*(A*((N/R+1:ℕ):ℝ)^e) :=
      hreal.trans (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = (A*C)*((R:ℝ)^a*(N:ℝ)^k*((N/R+1:ℕ):ℝ)^e) := by ring
    _ ≤ (A*C)*(2^a*(N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ))) := by
      simpa only [Real.rpow_natCast] using hmul
    _ = _ := by
      dsimp only [C]
      rw [show A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*16^a)*
          (2^a*(N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ))) =
          (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k)*(16^a*2^a))*
            (N:ℝ)^((k:ℝ)+e+((a:ℝ)-e)/(k:ℝ)) by ring,h32]
      dsimp only [a]
      ring
theorem halasz_normalized_classical_step : ∃ R₀ : ℕ, ∀ s k N : ℕ, ∀ A e : ℝ,
    0< s → 2≤ k → 2^k≤ N → (4*(k:ℝ)^2)^2<(N:ℝ) →
    R₀≤ halaszRootScale N k → (2*(k^2*k)+1)^2≤ halaszRootScale N k →
    k< halaszRootScale N k → 0≤ A → 0≤ e → e≤(halaszStepExponent s k:ℝ) →
    ((halaszVinogradovCount s k (N/halaszRootScale N k+1):ℝ)≤
      A*((N/halaszRootScale N k+1:ℕ):ℝ)^e) →
    (halaszVinogradovCount (k+s) k N:ℝ) ≤
      (A*(2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(halaszStepExponent s k)))*
        (N:ℝ)^((k:ℝ)+e+((halaszStepExponent s k:ℝ)-e)/(k:ℝ)) := by
  obtain ⟨R₀,hstep⟩ := halasz_classical_step
  refine ⟨R₀,?_⟩
  intro s k N A e hs hk hN hsize hR0 hmany hkR hA he hea hshort
  have hN0 : 0< N := (pow_pos (by omega : 0<(2:ℕ)) k).trans_le hN
  have h := hstep s k N (halaszRootScale N k) hs hk hsize hkR
    (halasz_root_scale_lt (by omega)) hR0 hmany
  exact halasz_normalize_classical_bound hN0 (halasz_root_scale_pos N k)
    (halasz_root_scale_le_endpoint hk hN) (halasz_root_scale_upper (by omega)) hA he hea hshort h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
def halaszTriangularDegree (k : ℕ) : ℕ := k*(k-1)/2
def halaszTotalDegree (k : ℕ) : ℕ := k+halaszTriangularDegree k
noncomputable def halaszClassicalDefect (k n : ℕ) : ℝ :=
  (halaszTriangularDegree k:ℝ)*(1-1/(k:ℝ))^n
noncomputable def halaszClassicalExponent (k n : ℕ) : ℝ :=
  2*(((n+1)*k:ℕ):ℝ)-(halaszTotalDegree k:ℝ)+halaszClassicalDefect k n
lemma halasz_triangular_degree_cast {k : ℕ} (hk : 0< k) :
    (halaszTriangularDegree k:ℝ)=(k:ℝ)*(k-1)/2 := by
  have h := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
  have hR : (2:ℝ)*(halaszTriangularDegree k:ℝ)=(k:ℝ)*((k-1:ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hk,Nat.cast_one] at hR
  linarith
lemma halasz_total_degree_cast {k : ℕ} (hk : 0< k) :
    (halaszTotalDegree k:ℝ)=(k:ℝ)*(k+1)/2 := by
  simp only [halaszTotalDegree,Nat.cast_add,halasz_triangular_degree_cast hk]
  ring
lemma halasz_classical_ratio_bounds {k : ℕ} (hk : 0< k) :
    0≤1-1/(k:ℝ) ∧ 1-1/(k:ℝ)≤1 := by
  have hk1 : (1:ℝ)≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ)< k := by exact_mod_cast hk
  have hi : 1/(k:ℝ)≤1 := (div_le_one hk0).mpr hk1
  constructor <;> linarith [one_div_pos.mpr hk0]
lemma halasz_classical_defect_bounds {k : ℕ} (hk : 0< k) (n : ℕ) :
    0≤ halaszClassicalDefect k n ∧
      halaszClassicalDefect k n≤(halaszTriangularDegree k:ℝ) := by
  have hr := halasz_classical_ratio_bounds hk
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.1 _)
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ hr.1 hr.2)
lemma halasz_classical_defect_successor (k n : ℕ) :
    halaszClassicalDefect k (n+1)=(1-1/(k:ℝ))*halaszClassicalDefect k n := by
  simp only [halaszClassicalDefect,pow_succ]
  ring
lemma halasz_classical_exponent_zero (k : ℕ) : halaszClassicalExponent k 0=k := by
  simp only [halaszClassicalExponent,halaszClassicalDefect,pow_zero,mul_one,
    zero_add,one_mul,halaszTotalDegree,Nat.cast_add]
  ring
lemma halasz_classical_exponent_successor (k n : ℕ) :
    halaszClassicalExponent k (n+1)=halaszClassicalExponent k n+2*k-
      halaszClassicalDefect k n/(k:ℝ) := by
  simp only [halaszClassicalExponent,halasz_classical_defect_successor,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring
lemma halasz_classical_exponent_bounds {k : ℕ} (hk : 0< k) (n : ℕ) :
    (k:ℝ)≤ halaszClassicalExponent k n ∧
      halaszClassicalExponent k n≤(halaszStepExponent ((n+1)*k) k:ℝ) := by
  have hk0 : (0:ℝ)< k := by exact_mod_cast hk
  have hd (n : ℕ) : halaszClassicalDefect k n/(k:ℝ)≤ k := by
    apply (div_le_iff₀ hk0).mpr
    have hh := (halasz_classical_defect_bounds hk n).2
    rw [halasz_triangular_degree_cast hk] at hh
    nlinarith
  constructor
  · induction n with
    | zero => exact (halasz_classical_exponent_zero k).ge
    | succ n ih =>
      rw [halasz_classical_exponent_successor]
      linarith [hd n]
  · have hh := (halasz_classical_defect_bounds hk n).2
    simp only [halaszClassicalExponent,halaszTotalDegree,Nat.cast_add,
      halaszStepExponent,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    change 2*(((n:ℝ)+1)*k)-((k:ℝ)+(halaszTriangularDegree k:ℝ))+
      halaszClassicalDefect k n ≤ 2*(((n:ℝ)+1)*k)+(halaszTriangularDegree k:ℝ)
    linarith [show (0:ℝ)≤(halaszTriangularDegree k:ℝ) from Nat.cast_nonneg _]
lemma halasz_classical_exponent_normalization {k : ℕ} (hk : 0< k) (n : ℕ) :
    (k:ℝ)+halaszClassicalExponent k n +
      ((halaszStepExponent ((n+1)*k) k:ℝ)-halaszClassicalExponent k n)/(k:ℝ) =
      halaszClassicalExponent k (n+1) := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have ha : (halaszStepExponent ((n+1)*k) k:ℝ) =
      2*(((n+1)*k:ℕ):ℝ)+(halaszTriangularDegree k:ℝ) := by
    simp only [halaszStepExponent,halaszTriangularDegree,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
  rw [ha]
  simp only [halaszClassicalExponent,halasz_classical_defect_successor,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [halasz_total_degree_cast hk,halasz_triangular_degree_cast hk]
  field_simp
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
def halaszIterationRootThreshold (R₀ k : ℕ) : ℕ := R₀+(2*(k^2*k)+1)^2+k+2
def halaszIterationThreshold (R₀ k : ℕ) : ℕ :=
  (halaszIterationRootThreshold R₀ k)^k+(4*k^2)^2+2^k+1
lemma halasz_iteration_scale {R₀ k N : ℕ} (hk : 2≤ k)
    (hN : halaszIterationThreshold R₀ k< N) :
    2^k≤ N ∧ (4*(k:ℝ)^2)^2<(N:ℝ) ∧ R₀≤ halaszRootScale N k ∧
      (2*(k^2*k)+1)^2≤ halaszRootScale N k ∧ k< halaszRootScale N k := by
  have hparts : (halaszIterationRootThreshold R₀ k)^k< N ∧
      (4*k^2)^2< N ∧ 2^k< N := by
    unfold halaszIterationThreshold at hN
    generalize (halaszIterationRootThreshold R₀ k)^k=a at *
    generalize (4*k^2)^2=b at *
    generalize 2^k=c at *
    omega
  have hsmall := hparts.2.1
  have htwo := hparts.2.2.le
  have hT := hparts.1.le
  have hroot := halasz_root_scale_large (by omega : 0< k) hT
  have hR0 : R₀≤ halaszIterationRootThreshold R₀ k := by
    unfold halaszIterationRootThreshold
    omega
  have hm : (2*(k^2*k)+1)^2≤ halaszIterationRootThreshold R₀ k := by
    unfold halaszIterationRootThreshold
    omega
  have hkt : k< halaszIterationRootThreshold R₀ k := by
    unfold halaszIterationRootThreshold
    omega
  exact ⟨htwo,by exact_mod_cast hsmall,hR0.trans hroot.le,hm.trans hroot.le,hkt.trans hroot⟩
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
def halaszIterationBase (R₀ k : ℕ) : ℕ :=
  k.factorial+(halaszIterationThreshold R₀ k)^(k+k*(k-1)/2)+
    2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)+1
def halaszIterationConstant (R₀ k n : ℕ) : ℕ :=
  (halaszIterationBase R₀ k)^(n+1)*32^(k*n*(n+1))
lemma halasz_iteration_base_bounds (R₀ k : ℕ) :
    1≤ halaszIterationBase R₀ k ∧ k.factorial≤ halaszIterationBase R₀ k ∧
    (halaszIterationThreshold R₀ k)^(k+k*(k-1)/2)≤ halaszIterationBase R₀ k ∧
    2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤ halaszIterationBase R₀ k := by
  unfold halaszIterationBase
  omega
lemma halasz_iteration_constant_ge_base (R₀ k n : ℕ) :
    halaszIterationBase R₀ k≤ halaszIterationConstant R₀ k n := by
  have hb := (halasz_iteration_base_bounds R₀ k).1
  have hp : halaszIterationBase R₀ k≤(halaszIterationBase R₀ k)^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (by omega : 1≤ n+1)
  have h32 : 1≤(32:ℕ)^(k*n*(n+1)) := Nat.one_le_pow _ _ (by decide)
  exact hp.trans (Nat.le_mul_of_pos_right _ (by omega))
lemma halasz_iteration_constant_zero (R₀ k : ℕ) :
    halaszIterationConstant R₀ k 0=halaszIterationBase R₀ k := by
  simp [halaszIterationConstant]
theorem halasz_iteration_constant_step (R₀ k n : ℕ) :
    halaszIterationConstant R₀ k n *
      (2*(2*(k^2*k)+1)*k^k*32^(2*((n+1)*k)+k*(k-1)/2)) ≤
        halaszIterationConstant R₀ k (n+1) := by
  have hc := (halasz_iteration_base_bounds R₀ k).2.2.2
  have hfactor : 2*(2*(k^2*k)+1)*k^k*32^(2*((n+1)*k)+k*(k-1)/2) =
      (2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2))*32^(2*((n+1)*k)) := by
    rw [pow_add]
    ring
  rw [hfactor]
  calc
    _ ≤ halaszIterationConstant R₀ k n *
        (halaszIterationBase R₀ k*32^(2*((n+1)*k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = halaszIterationConstant R₀ k (n+1) := by
      unfold halaszIterationConstant
      rw [pow_succ]
      have he : k*n*(n+1)+2*((n+1)*k)=k*(n+1)*(n+1+1) := by ring
      rw [← he,pow_add]
      ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_vinogradov_trivial (s k N : ℕ) : halaszVinogradovCount s k N≤ N^(2*s) := by
  have hf (x : Fin s → Fin N) : (halaszVinogradovFiber x k).card≤ N^s := by
    calc
      _ ≤ (univ : Finset (Fin s → Fin N)).card := card_le_card (subset_univ _)
      _ = _ := by simp
  unfold halaszVinogradovCount
  calc
    _ ≤ ∑ _x : Fin s → Fin N, N^s := sum_le_sum (fun x _ => hf x)
    _ = _ := by simp [← pow_add,two_mul]
theorem halasz_small_moment {s k N H K : ℕ} {e : ℝ}
    (hN : 1≤ N) (hNH : N≤ H) (he : (2*s:ℕ)≤ e+(K:ℝ)) :
    (halaszVinogradovCount s k N:ℝ)≤(H:ℝ)^K*(N:ℝ)^e := by
  have hN1 : (1:ℝ)≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ)< N := lt_of_lt_of_le zero_lt_one hN1
  have hcount : (halaszVinogradovCount s k N:ℝ)≤(N:ℝ)^(2*s) := by
    exact_mod_cast halasz_vinogradov_trivial s k N
  calc
    _ ≤ (N:ℝ)^(2*s) := hcount
    _ = (N:ℝ)^((2*s:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (N:ℝ)^(e+(K:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 he
    _ = (N:ℝ)^e*(N:ℝ)^K := by rw [Real.rpow_add hN0,Real.rpow_natCast]
    _ ≤ (N:ℝ)^e*(H:ℝ)^K := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNH) K)
      (Real.rpow_nonneg hN0.le _)
    _ = _ := mul_comm _ _
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
theorem halasz_classical_mean_value : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k → ∀ n N : ℕ, 1≤ N →
    (halaszVinogradovCount ((n+1)*k) k N:ℝ) ≤
      (halaszIterationConstant R₀ k n:ℝ)*(N:ℝ)^(halaszClassicalExponent k n) := by
  obtain ⟨R₀,hstep⟩ := halasz_normalized_classical_step
  refine ⟨R₀,?_⟩
  intro k hk n
  have hk0 : 0< k := by omega
  induction n with
  | zero =>
    intro N hN
    simp only [Nat.zero_add,one_mul,halasz_classical_exponent_zero,
      Real.rpow_natCast,halasz_iteration_constant_zero]
    have hf := (halasz_iteration_base_bounds R₀ k).2.1
    have hnat : halaszVinogradovCount k k N≤ halaszIterationBase R₀ k*N^k := by
      calc
        _ ≤ N^k*k.factorial := halasz_vinogradov_diagonal_bound (N := N) (le_refl k)
        _ ≤ N^k*halaszIterationBase R₀ k := Nat.mul_le_mul_left _ hf
        _ = _ := Nat.mul_comm _ _
    exact_mod_cast hnat
  | succ n ih =>
    intro N hN
    by_cases hsmall : N≤ halaszIterationThreshold R₀ k
    · have hd := (halasz_classical_defect_bounds hk0 (n+1)).1
      have he : ((2*((n+1+1)*k):ℕ):ℝ)≤
          halaszClassicalExponent k (n+1)+(halaszTotalDegree k:ℝ) := by
        unfold halaszClassicalExponent
        push_cast
        linarith
      have hh := halasz_small_moment (s := (n+1+1)*k) (k := k)
        (K := halaszTotalDegree k) hN hsmall he
      have hB : (halaszIterationThreshold R₀ k)^(halaszTotalDegree k)≤
          halaszIterationConstant R₀ k (n+1) :=
        (halasz_iteration_base_bounds R₀ k).2.2.1.trans
          (halasz_iteration_constant_ge_base R₀ k (n+1))
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hlarge : halaszIterationThreshold R₀ k< N := by omega
      obtain ⟨hpow,hsize,hR0,hmany,hkR⟩ := halasz_iteration_scale hk hlarge
      have hs : 0<(n+1)*k := Nat.mul_pos (by omega) hk0
      have he0 : 0≤ halaszClassicalExponent k n :=
        (show (0:ℝ)≤ k from Nat.cast_nonneg _).trans
          (halasz_classical_exponent_bounds hk0 n).1
      have hh := hstep ((n+1)*k) k N (halaszIterationConstant R₀ k n:ℝ)
        (halaszClassicalExponent k n) hs hk hpow hsize hR0 hmany hkR
        (Nat.cast_nonneg _) he0 (halasz_classical_exponent_bounds hk0 n).2
        (ih (N/halaszRootScale N k+1) (Nat.le_add_left 1 _))
      rw [halasz_classical_exponent_normalization hk0 n] at hh
      rw [show k+(n+1)*k=(n+1+1)*k by ring] at hh
      have hcoef : (halaszIterationConstant R₀ k n:ℝ)*
          (2*(2*(k^2*k)+1)*(k:ℝ)^k*32^(halaszStepExponent ((n+1)*k) k)) ≤
          (halaszIterationConstant R₀ k (n+1):ℝ) := by
        exact_mod_cast halasz_iteration_constant_step R₀ k n
      exact hh.trans (mul_le_mul_of_nonneg_right hcoef
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_classical_ratio_block {k : ℕ} (hk : 2≤ k) :
    (1-1/(k:ℝ))^k≤(1/2:ℝ) := by
  have hk0 : (0:ℝ)< k := by exact_mod_cast (show 0< k by omega)
  have hq := (halasz_classical_ratio_bounds (by omega : 0< k)).1
  have hki : 0≤1/(k:ℝ) := by positivity
  have hb := one_add_mul_le_pow (show (-2:ℝ)≤1/(k:ℝ) by linarith) k
  have hb2 : (2:ℝ)≤(1+1/(k:ℝ))^k := by
    simpa only [mul_one_div_cancel hk0.ne',one_add_one_eq_two] using hb
  have hprod : (1-1/(k:ℝ))^k*(1+1/(k:ℝ))^k≤1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg hq (by positivity))
    nlinarith [sq_nonneg (1/(k:ℝ))]
  have hp := pow_nonneg hq k
  nlinarith
lemma halasz_classical_defect_ten_blocks {k : ℕ} (hk : 2≤ k) :
    halaszClassicalDefect k (10*k)≤(k:ℝ)^2/2048 := by
  have hkpos : 0< k := by omega
  have hq := (halasz_classical_ratio_bounds hkpos).1
  have hp := pow_le_pow_left₀ (pow_nonneg hq k) (halasz_classical_ratio_block hk) 10
  norm_num at hp
  have he : (1-1/(k:ℝ))^(10*k)=((1-1/(k:ℝ))^k)^10 := by
    rw [← pow_mul]
    congr 1
    omega
  unfold halaszClassicalDefect
  rw [he]
  have htri0 : (0:ℝ)≤(halaszTriangularDegree k:ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hp htri0
  rw [halasz_triangular_degree_cast hkpos] at hm
  rw [halasz_triangular_degree_cast hkpos]
  have hk0 : (0:ℝ)≤ k := Nat.cast_nonneg _
  simp only [one_div] at *
  nlinarith
theorem halasz_classical_selected_moment : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ N : ℕ, 1≤ N →
    (halaszVinogradovCount ((10*k+1)*k) k N:ℝ) ≤
      (halaszIterationConstant R₀ k (10*k):ℝ)*
        (N:ℝ)^(2*(((10*k+1)*k:ℕ):ℝ)-(halaszTotalDegree k:ℝ)+(k:ℝ)^2/2048) := by
  obtain ⟨R₀,hmean⟩ := halasz_classical_mean_value
  refine ⟨R₀,?_⟩
  intro k hk N hN
  apply (hmean k hk (10*k) N hN).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  unfold halaszClassicalExponent
  linarith [halasz_classical_defect_ten_blocks hk]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
private lemma four_terms {b e a c d f : ℕ} (hb : 4≤ b)
    (ha : a≤ b^e) (hc : c≤ b^e) (hd : d≤ b^e) (hf : f≤ b^e) :
    a+c+d+f≤ b^(e+1) := by
  rw [pow_succ]
  have hh := Nat.mul_le_mul_left (b^e) hb
  omega
lemma halasz_iteration_threshold_growth {R₀ k : ℕ} (hk : 2≤ k) :
    halaszIterationThreshold R₀ k≤(R₀+k+32)^(10*k) := by
  let b := R₀+k+32
  have hb : 32≤ b := by omega
  have hb1 : 1≤ b := by omega
  have hkb : k≤ b := by omega
  have hRb : R₀≤ b := by omega
  have h3 : 1≤ b^3 := Nat.one_le_pow _ _ hb1
  have hm : 2*(k^2*k)+1≤ b^4 := by
    have hk3 : k^2*k≤ b^3 := by simpa [pow_succ] using Nat.pow_le_pow_left hkb 3
    have hfour : b^3*3≤ b^3*b := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_succ] at hfour
    change b^3*3≤ b^4 at hfour
    omega
  have hm2 : (2*(k^2*k)+1)^2≤ b^8 := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hm 2
  have hbe : b≤ b^8 := by simpa using pow_le_pow_right₀ hb1 (by decide : 1≤8)
  have hT : halaszIterationRootThreshold R₀ k≤ b^9 := by
    exact four_terms (by omega) (hRb.trans hbe) hm2 (hkb.trans hbe)
      ((show 2≤ b by omega).trans hbe)
  have hp : (halaszIterationRootThreshold R₀ k)^k≤ b^(9*k) := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hT k
  have hs : (4*k^2)^2≤ b^8 := by
    have hkk := Nat.pow_le_pow_left hkb 2
    have hb2 : 4≤ b^2 := by nlinarith
    have hmul := Nat.mul_le_mul hb2 hkk
    have ht : 4*k^2≤ b^4 := by simpa [← pow_add] using hmul
    simpa [← pow_mul] using Nat.pow_le_pow_left ht 2
  have hs' : (4*k^2)^2≤ b^(9*k) := hs.trans (pow_le_pow_right₀ hb1 (by omega))
  have htwo : 2^k≤ b^(9*k) := (Nat.pow_le_pow_left (by omega : 2≤ b) k).trans
    (pow_le_pow_right₀ hb1 (by omega))
  have hone : 1≤ b^(9*k) := Nat.one_le_pow _ _ hb1
  exact (four_terms (by omega) hp hs' htwo hone).trans
    (pow_le_pow_right₀ hb1 (by omega))
lemma halasz_iteration_base_growth {R₀ k : ℕ} (hk : 2≤ k) :
    halaszIterationBase R₀ k≤(R₀+k+32)^(11*k^3) := by
  let b := R₀+k+32
  have hb : 32≤ b := by omega
  have hb1 : 1≤ b := by omega
  have hkb : k≤ b := by omega
  have hk1 : 1≤ k := by omega
  have hk3 : k≤ k^3 := by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤3)
  have htri : k*(k-1)/2≤ k^2 := (Nat.div_le_self _ _).trans (by
    simpa [pow_two] using Nat.mul_le_mul_left k (Nat.sub_le k 1))
  have hK : k+k*(k-1)/2≤ k^2 := by
    have he := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one k)
    have hsub : k*(k-1)=k^2-k := by
      rw [Nat.mul_sub_left_distrib,pow_two,mul_one]
    rw [hsub] at he ⊢
    have hkk : k≤ k^2 := by simpa using pow_le_pow_right₀ hk1 (by decide : 1≤2)
    omega
  have hH : (halaszIterationThreshold R₀ k)^(k+k*(k-1)/2)≤ b^(10*k^3) := by
    have hh := Nat.pow_le_pow_left (halasz_iteration_threshold_growth (R₀ := R₀) hk) (k+k*(k-1)/2)
    rw [← pow_mul] at hh
    apply hh.trans (pow_le_pow_right₀ hb1 _)
    nlinarith
  have hfact : k.factorial≤ b^(10*k^3) := (Nat.factorial_le_pow k).trans
    ((Nat.pow_le_pow_left hkb k).trans (pow_le_pow_right₀ hb1 (by omega)))
  have h3 : 1≤ b^3 := Nat.one_le_pow _ _ hb1
  have hm : 2*(k^2*k)+1≤ b^4 := by
    have hk3b : k^2*k≤ b^3 := by simpa [pow_succ] using Nat.pow_le_pow_left hkb 3
    have hfour : b^3*3≤ b^3*b := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_succ] at hfour
    change b^3*3≤ b^4 at hfour
    omega
  have hstep : 2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤ b^(10*k^3) := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (show 2≤ b by omega) hm) (Nat.pow_le_pow_left hkb k))
      (Nat.pow_le_pow_left hb (k*(k-1)/2))
    have hh' : 2*(2*(k^2*k)+1)*k^k*32^(k*(k-1)/2)≤ b^(5+k+k*(k-1)/2) := by
      convert! hh using 1
      simp only [pow_add,pow_succ]
      ring
    apply hh'.trans (pow_le_pow_right₀ hb1 _)
    have hk2 : k^2≤ k^3 := pow_le_pow_right₀ hk1 (by decide : 2≤3)
    have hk32 : 2≤ k^3 := (show 2≤ k from hk).trans hk3
    omega
  have hone : 1≤ b^(10*k^3) := Nat.one_le_pow _ _ hb1
  exact (four_terms (by omega) hfact hH hstep hone).trans
    (pow_le_pow_right₀ hb1 (by nlinarith))
theorem halasz_selected_constant_growth {R₀ k : ℕ} (hk : 2≤ k) :
    halaszIterationConstant R₀ k (10*k)≤(R₀+k+32)^(256*k^4) := by
  let b := R₀+k+32
  have hb : 32≤ b := by omega
  have hb1 : 1≤ b := by omega
  have hk1 : 1≤ k := by omega
  have h1 := Nat.pow_le_pow_left (halasz_iteration_base_growth (R₀ := R₀) hk) (10*k+1)
  have h2 := Nat.pow_le_pow_left hb (k*(10*k)*(10*k+1))
  have hmul := Nat.mul_le_mul h1 h2
  unfold halaszIterationConstant
  apply hmul.trans
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ hb1
  have h34 : k^3≤ k^4 := pow_le_pow_right₀ hk1 (by decide : 3≤4)
  have h24 : k^2≤ k^4 := pow_le_pow_right₀ hk1 (by decide : 2≤4)
  have he : 11*k^3*(10*k+1)+k*(10*k)*(10*k+1)=110*k^4+111*k^3+10*k^2 := by ring
  rw [he]
  omega
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
theorem halasz_quantitative_mean_value : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ N : ℕ, 1≤ N →
    (halaszVinogradovCount ((10*k+1)*k) k N:ℝ) ≤
      (R₀+k+32:ℝ)^(256*k^4)*
        (N:ℝ)^(2*(((10*k+1)*k:ℕ):ℝ)-(halaszTotalDegree k:ℝ)+(k:ℝ)^2/2048) := by
  obtain ⟨R₀,hmean⟩ := halasz_classical_selected_moment
  refine ⟨R₀,?_⟩
  intro k hk N hN
  apply (hmean k hk N hN).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast halasz_selected_constant_growth (R₀ := R₀) hk
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_coordinate_degree (k : ℕ) :
    (∑ j : Fin k, ((j.val+1:ℕ):ℝ))=(k:ℝ)*(k+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring
lemma halasz_coordinate_total_degree {k : ℕ} (hk : 0< k) :
    ((∑ j : Fin k, (j.val+1):ℕ):ℝ)=(halaszTotalDegree k:ℝ) := by
  rw [halasz_total_degree_cast hk]
  simpa only [Nat.cast_sum] using halasz_coordinate_degree k
lemma halasz_normalized_weight_nonneg {k r M : ℕ} (γ : Fin k → ℝ) (j : Fin k) :
    0≤ halaszNormalizedWeight r M γ j := by
  unfold halaszNormalizedWeight
  positivity
lemma halasz_double_weight_nonneg {k r s M₁ M₂ : ℕ} (γ : Fin k → ℝ) (j : Fin k) :
    0≤ halaszDoubleWeight r s M₁ M₂ γ j := by
  unfold halaszDoubleWeight halaszDoubleWindow
  positivity
theorem halasz_normalized_double_moment {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    (γ : Fin k → ℝ) (hγ : ∀ j,γ j≠0) {C ε : ℝ}
    (hJ : (halaszVinogradovCount r k M:ℝ)≤
      C*(M:ℝ)^(2*(r:ℝ)-((∑ j : Fin k,(j.val+1):ℕ):ℝ)+ε)) :
    ‖∑ b : Fin M,halaszVinogradovPolynomial k M
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*r) ≤
      (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*
        ∏ j,halaszNormalizedWeight r M γ j := by
  let K := ∑ j : Fin k,(j.val+1)
  let e : ℝ := 2*(r:ℝ)-(K:ℝ)+ε
  let W := ∏ j,halaszNormalizedWeight r M γ j
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  have hW0 : 0≤ W := prod_nonneg (fun j _ => halasz_normalized_weight_nonneg γ j)
  have hweights : (∏ j,halaszDoubleWeight r r M M γ j)≤(M:ℝ)^K*W := by
    calc
      _ ≤ ∏ j : Fin k,(M:ℝ)^(j.val+1)*halaszNormalizedWeight r M γ j :=
        prod_le_prod (fun j _ => halasz_double_weight_nonneg γ j)
          (fun j _ => halasz_weight_normalized hr hM γ hγ j)
      _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  have hJ2 : (halaszVinogradovCount r k M:ℝ)^2≤(C*(M:ℝ)^e)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
  have hbase := halasz_double_specialized k M M r r hr hr hM γ hγ
  have hbound :
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^(2*r*r) ≤
      (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
        (C*(M:ℝ)^e)^2*((M:ℝ)^K*W) := by
    apply hbase.trans
    calc
      _ = (32*(r:ℝ))^k*(M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          (halaszVinogradovCount r k M:ℝ)^2*(∏ j,halaszDoubleWeight r r M M γ j) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hJ2 (by positivity)) hweights
        (prod_nonneg (fun j _ => halasz_double_weight_nonneg γ j)) (by positivity)
  apply hbound.trans_eq
  have hr2 : 2≤2*r := by omega
  have hexp : (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+2*e+(K:ℝ)=
      4*(r:ℝ)^2+2*ε := by
    dsimp only [e]
    push_cast [Nat.cast_sub hr,Nat.cast_sub hr2]
    ring
  calc
    _ = (32*(r:ℝ))^k*C^2*
        ((M:ℝ)^K*(M:ℝ)^((r-1)*(2*r))*(M:ℝ)^(r*(2*r-2))*
          ((M:ℝ)^e)^2*(M:ℝ)^K)*W := by ring
    _ = (32*(r:ℝ))^k*C^2*(M:ℝ)^(4*(r:ℝ)^2+2*ε)*W := by
      rw [← Real.rpow_natCast (M:ℝ) K,← Real.rpow_natCast (M:ℝ) ((r-1)*(2*r)),
        ← Real.rpow_natCast (M:ℝ) (r*(2*r-2)),
        ← Real.rpow_natCast ((M:ℝ)^e) 2,← Real.rpow_mul hM0.le]
      rw [← Real.rpow_add hM0,← Real.rpow_add hM0,← Real.rpow_add hM0,
        ← Real.rpow_add hM0]
      norm_num only [Nat.cast_ofNat]
      rw [show (K:ℝ)+(((r-1)*(2*r):ℕ):ℝ)+((r*(2*r-2):ℕ):ℝ)+e*2+(K:ℝ)=
        4*(r:ℝ)^2+2*ε by nlinarith only [hexp]]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
noncomputable def halaszLogTaylor (k : ℕ) (z h : ℝ) : ℝ :=
  ∑ i∈range k,(-1:ℝ)^i*(h/z)^(i+1)/(i+1)
lemma halasz_log_taylor_remainder (k : ℕ) {z h : ℝ}
    (hz : 0< z) (hh : 0≤ h) (hhz : h≤ z/2) :
    |Real.log (z+h)-Real.log z-halaszLogTaylor k z h|≤2*(h/z)^(k+1) := by
  have hu : 0≤ h/z := div_nonneg hh hz.le
  have hu2 : h/z≤1/2 := (div_le_iff₀ hz).mpr (by linarith)
  have hu1 : |-(h/z)|<1 := by rw [abs_neg,abs_of_nonneg hu]; linarith
  have hl := Real.abs_log_sub_add_sum_range_le hu1 k
  have he : (∑ i∈range k, (-(h/z))^(i+1)/((i+1:ℕ):ℝ)) =
      -halaszLogTaylor k z h := by
    rw [halaszLogTaylor,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul,mul_pow,pow_succ (-1:ℝ)]
    push_cast
    ring
  simp only [Nat.cast_add,Nat.cast_one] at he
  rw [he,sub_neg_eq_add,abs_neg,abs_of_nonneg hu] at hl
  have hlog : Real.log (z+h)=Real.log z+Real.log (1+h/z) := by
    rw [← Real.log_mul hz.ne' (by linarith : 1+h/z≠0)]
    congr 1
    field_simp
  rw [hlog]
  have hden : (h/z)^(k+1)/(1-h/z)≤2*(h/z)^(k+1) := by
    apply (div_le_iff₀ (by linarith : 0<1-h/z)).mpr
    nlinarith [pow_nonneg hu (k+1)]
  convert! hl.trans hden using 1
  congr 1
  ring
lemma halasz_exp_phase_lipschitz (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))‖≤|x-y| := by
  have he : Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))=
      Complex.exp (Complex.I*(y:ℂ))*
        (Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))
lemma halasz_log_taylor_phase (k : ℕ) {z h : ℝ} (t : ℝ)
    (hz : 0< z) (hh : 0≤ h) (hhz : h≤ z/2) :
    ‖Complex.exp (Complex.I*((t*Real.log (z+h):ℝ):ℂ))-
      Complex.exp (Complex.I*((t*(Real.log z+halaszLogTaylor k z h):ℝ):ℂ))‖≤
      2*|t| *(h/z)^(k+1) := by
  have hp := halasz_exp_phase_lipschitz (t*Real.log (z+h))
    (t*(Real.log z+halaszLogTaylor k z h))
  have he : t*Real.log (z+h)-t*(Real.log z+halaszLogTaylor k z h)=
      t*(Real.log (z+h)-Real.log z-halaszLogTaylor k z h) := by ring
  rw [he,abs_mul] at hp
  exact hp.trans (by
    have hh := mul_le_mul_of_nonneg_left (halasz_log_taylor_remainder k hz hh hhz)
      (abs_nonneg t)
    nlinarith)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
noncomputable def halaszLogCoefficient {k : ℕ} (t z : ℝ) (j : Fin k) : ℝ :=
  t*(-1:ℝ)^j.val/(2*Real.pi*(j.val+1)*z^(j.val+1))
lemma halasz_log_coefficient_ne_zero {k : ℕ} {t z : ℝ}
    (ht : t≠0) (hz : z≠0) (j : Fin k) : halaszLogCoefficient t z j≠0 := by
  unfold halaszLogCoefficient
  exact div_ne_zero (mul_ne_zero ht (pow_ne_zero _ (by norm_num)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (by positivity)) (pow_ne_zero _ hz))
lemma halasz_log_coefficient_abs {k : ℕ} (t z : ℝ) (j : Fin k) :
    |halaszLogCoefficient t z j|=|t|/(2*Real.pi*(j.val+1)*|z|^(j.val+1)) := by
  simp only [halaszLogCoefficient,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    mul_one,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos Real.pi_pos]
  rw [abs_of_nonneg (show 0≤(j.val:ℝ)+1 by positivity)]
lemma halasz_log_taylor_character (k : ℕ) (t : ℝ) {z : ℝ} (hz : z≠0) (a b : ℕ) :
    halaszVinogradovCharacter (fun j : Fin k => ((a^(j.val+1):ℕ):ℤ))
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => ((b^(j.val+1):ℕ):ℤ)))=
      Complex.exp (Complex.I*((t*halaszLogTaylor k z ((a*b:ℕ):ℝ):ℝ):ℂ)) := by
  have he (j : Fin k) :
      fourier ((a^(j.val+1):ℕ):ℤ)
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => ((b^(j.val+1):ℕ):ℤ)) j)=
      Complex.exp (Complex.I*((t*((-1:ℝ)^j.val*
        (((a*b:ℕ):ℝ)/z)^(j.val+1)/(j.val+1)):ℝ):ℂ)) := by
    dsimp only [halaszScaledFrequency]
    rw [fourier_coe_apply]
    dsimp only [halaszLogCoefficient]
    congr 1
    push_cast
    have hzC : (z:ℂ)≠0 := by exact_mod_cast hz
    have hpiC : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    simp only [div_pow,mul_pow]
    field_simp [hzC,hpiC]
  unfold halaszVinogradovCharacter
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  rw [halaszLogTaylor,← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [mul_sum,mul_sum]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_log_weight_identity {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z : ℝ} (ht : t≠0) (hz : 0< z) (j : Fin k) :
    halaszNormalizedWeight r M (halaszLogCoefficient t z) j =
      min (2*(r:ℝ)+1)
        ((5/2:ℝ)/(M:ℝ)^(j.val+1)+
          (r:ℝ)*|t|/(Real.pi*(j.val+1)*z^(j.val+1))+
          Real.pi*(j.val+1)*z^(j.val+1)/
            ((r:ℝ)*((M:ℝ)^(j.val+1))^2*|t|)) := by
  have hr0 : (r:ℝ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have hj0 : (j.val:ℝ)+1≠0 := by positivity
  have ht0 : |t|≠0 := abs_ne_zero.mpr ht
  unfold halaszNormalizedWeight
  rw [halasz_log_coefficient_abs,abs_of_pos hz]
  congr 1
  field_simp [hr0,hM0,hj0,ht0,hz.ne',Real.pi_ne_zero]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_log_weight_bound {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z N A B E η : ℝ} (ht : t≠0) (hz : 0< z) (j : Fin k)
    (h₁ : 1/(M:ℝ)^(j.val+1)≤ A*N^(-η))
    (h₂ : |t|/z^(j.val+1)≤ B*N^(-η))
    (h₃ : z^(j.val+1)/(((M:ℝ)^(j.val+1))^2*|t|)≤ E*N^(-η)) :
    halaszNormalizedWeight r M (halaszLogCoefficient t z) j ≤
      ((5/2:ℝ)*A+(r:ℝ)/(Real.pi*(j.val+1))*B+
        Real.pi*(j.val+1)/(r:ℝ)*E)*N^(-η) := by
  have hr0 : 0<(r:ℝ) := by exact_mod_cast (show 0< r by omega)
  have hj0 : 0<(j.val:ℝ)+1 := by positivity
  rw [halasz_log_weight_identity hr hM ht hz]
  apply (min_le_right _ _).trans
  have hh := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤5/2))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(r:ℝ)/(Real.pi*(j.val+1)))))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤ Real.pi*(j.val+1)/(r:ℝ)))
  convert! hh using 1
  · field_simp
  · ring
lemma halasz_three_degree_rates {N α lam d η : ℝ} (hN : 1≤ N)
    (h₁ : η≤α*d) (h₂ : η≤ d-lam) (h₃ : η≤ lam-d+2*α*d) :
    N^(-α*d)≤ N^(-η) ∧ N^(lam-d)≤ N^(-η) ∧
      N^(d-2*α*d-lam)≤ N^(-η) := by
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)⟩
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_inverse_short_power {M : ℕ} (hM : 1≤ M)
    {N α : ℝ} (hN : 0< N) (hscale : N^α≤2*(M:ℝ)) (d : ℕ) :
    1/(M:ℝ)^d≤(2:ℝ)^d*N^(-α*(d:ℝ)) := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  have hp : N^(α*(d:ℝ))≤(2:ℝ)^d*(M:ℝ)^d := by
    calc
      _ = (N^α)^d := by rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
      _ ≤ (2*(M:ℝ))^d := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hscale d
      _ = _ := mul_pow _ _ _
  calc
    _ ≤ (2:ℝ)^d/N^(α*(d:ℝ)) := by
      apply (div_le_div_iff₀ (pow_pos hM0 d) (Real.rpow_pos_of_pos hN _)).mpr
      simpa only [one_mul] using hp
    _ = _ := by rw [show -α*(d:ℝ)= -(α*(d:ℝ)) by ring,Real.rpow_neg hN.le]; ring
lemma halasz_height_over_long_power {t z N lam : ℝ} (hN : 0< N)
    (hz : N≤ z) (ht : |t|=N^lam) (d : ℕ) :
    |t|/z^d≤ N^(lam-(d:ℝ)) := by
  have hz0 : 0< z := hN.trans_le hz
  calc
    _ ≤ |t|/N^d := div_le_div_of_nonneg_left (abs_nonneg t)
      (pow_pos hN d) (pow_le_pow_left₀ hN.le hz d)
    _ = _ := by rw [ht,Real.rpow_sub hN,Real.rpow_natCast]
lemma halasz_long_over_short_height {M : ℕ} (hM : 1≤ M)
    {t z N α lam : ℝ} (hN : 0< N) (hz : 0≤ z) (hzhi : z≤2*N)
    (ht : |t|=N^lam) (hscale : N^α≤2*(M:ℝ)) (d : ℕ) :
    z^d/(((M:ℝ)^d)^2*|t|)≤(8:ℝ)^d*N^((d:ℝ)-2*α*(d:ℝ)-lam) := by
  have hinv := halasz_inverse_short_power hM hN hscale d
  have hsq := pow_le_pow_left₀ (by positivity : 0≤1/(M:ℝ)^d) hinv 2
  have hzpow := pow_le_pow_left₀ hz hzhi d
  have hmult := mul_le_mul hzpow hsq (by positivity) (by positivity)
  have hmult' := mul_le_mul_of_nonneg_right hmult
    (Real.rpow_nonneg hN.le (-lam))
  calc
    _ = (z^d*(1/(M:ℝ)^d)^2)*N^(-lam) := by
      rw [ht,Real.rpow_neg hN.le]
      ring
    _ ≤ ((2*N)^d*((2:ℝ)^d*N^(-α*(d:ℝ)))^2)*N^(-lam) := hmult'
    _ = (8:ℝ)^d*N^((d:ℝ)-2*α*(d:ℝ)-lam) := by
      rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_natCast N d,
        ← Real.rpow_natCast (N^(-α*(d:ℝ))) 2,← Real.rpow_mul hN.le]
      norm_num only [Nat.cast_ofNat]
      have he : (2:ℝ)^d*(2:ℝ)^(d*2)=(8:ℝ)^d := by
        rw [show d*2=2*d by omega,pow_mul,← mul_pow]
        norm_num
      calc
        _ = ((2:ℝ)^d*(2:ℝ)^(d*2))*(N^(d:ℝ)*N^((-α*(d:ℝ))*(2:ℝ))*N^(-lam)) := by ring
        _ = _ := by rw [he,← Real.rpow_add hN,← Real.rpow_add hN]; congr 2; ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
noncomputable def halaszLogWeightCost (k r : ℕ) : ℝ :=
  (8:ℝ)^(k+2)*(r+k+1)
lemma halasz_log_weight_cost_pos (k r : ℕ) : 0< halaszLogWeightCost k r := by
  unfold halaszLogWeightCost
  positivity
lemma halasz_log_degree_cost {k r : ℕ} (hr : 1≤ r) (j : Fin k) :
    (5/2:ℝ)*(2:ℝ)^(j.val+1)+(r:ℝ)/(Real.pi*(j.val+1))+
      Real.pi*(j.val+1)/(r:ℝ)*(8:ℝ)^(j.val+1) ≤ halaszLogWeightCost k r := by
  have hrR : 1≤(r:ℝ) := by exact_mod_cast hr
  have hd : 1≤(j.val:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j.val)
  have hdk : (j.val:ℝ)+1≤ k := by exact_mod_cast (show j.val+1≤ k by omega)
  have hpi : 1≤ Real.pi*((j.val:ℝ)+1) := by nlinarith [Real.pi_gt_three]
  have hdiv : (r:ℝ)/(Real.pi*(j.val+1))≤ r := div_le_self (by positivity) hpi
  have hdiv' : Real.pi*(j.val+1)/(r:ℝ)≤4*k := by
    apply (div_le_iff₀ (by positivity : 0<(r:ℝ))).mpr
    nlinarith [Real.pi_lt_four,show (0:ℝ)≤ k by positivity]
  have hdN : j.val+1≤ k := by omega
  have hpow8 : (8:ℝ)^(j.val+1)≤(8:ℝ)^k := pow_le_pow_right₀ (by norm_num) hdN
  have hpow2 : (2:ℝ)^(j.val+1)≤(8:ℝ)^k :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤8) _).trans hpow8
  have hterm := mul_le_mul hdiv' hpow8 (by positivity) (by positivity : (0:ℝ)≤4*k)
  have hP : 1≤(8:ℝ)^k := one_le_pow₀ (by norm_num)
  have hrP : (r:ℝ)≤ r*(8:ℝ)^k := le_mul_of_one_le_right (by positivity) hP
  unfold halaszLogWeightCost
  rw [show (8:ℝ)^(k+2)=64*(8:ℝ)^k by rw [pow_add]; norm_num only [pow_two]; ring]
  have hkP : 0≤(k:ℝ)*(8:ℝ)^k := by positivity
  have hrP0 : 0≤(r:ℝ)*(8:ℝ)^k := by positivity
  nlinarith only [hpow2,hdiv,hterm,hP,hrP,hkP,hrP0]
lemma halasz_log_coordinate_saving {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z N α lam η : ℝ} (hN : 1≤ N) (hz : N≤ z) (hzhi : z≤2*N)
    (ht : |t|=N^lam) (hscale : N^α≤2*(M:ℝ)) (j : Fin k)
    (h₁ : η≤α*(j.val+1)) (h₂ : η≤(j.val+1)-lam)
    (h₃ : η≤ lam-(j.val+1)+2*α*(j.val+1)) :
    halaszNormalizedWeight r M (halaszLogCoefficient t z) j ≤
      halaszLogWeightCost k r*N^(-η) := by
  have hN0 : 0< N := by linarith
  have hz0 : 0< z := hN0.trans_le hz
  have ht0 : t≠0 := by
    intro ht0
    have hp := Real.rpow_pos_of_pos hN0 lam
    rw [ht0,abs_zero] at ht
    linarith
  have hrate := halasz_three_degree_rates (d := ((j.val+1:ℕ):ℝ)) hN
    (by simpa only [Nat.cast_add,Nat.cast_one] using h₁)
    (by simpa only [Nat.cast_add,Nat.cast_one] using h₂)
    (by simpa only [Nat.cast_add,Nat.cast_one] using h₃)
  have ha := (halasz_inverse_short_power hM hN0 hscale (j.val+1)).trans
    (mul_le_mul_of_nonneg_left hrate.1 (by positivity : (0:ℝ)≤2^(j.val+1)))
  have hb := (halasz_height_over_long_power hN0 hz ht (j.val+1)).trans hrate.2.1
  have he := (halasz_long_over_short_height hM hN0 hz0.le hzhi ht hscale (j.val+1)).trans
    (mul_le_mul_of_nonneg_left hrate.2.2 (by positivity : (0:ℝ)≤8^(j.val+1)))
  have hh := halasz_log_weight_bound (B := 1) hr hM ht0 hz0 j ha
    (by simpa only [one_mul] using hb) he
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using halasz_log_degree_cost hr j)
    (Real.rpow_nonneg hN0.le _)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_log_weight_cost_trivial (k r : ℕ) : 2*(r:ℝ)+1≤ halaszLogWeightCost k r := by
  have hp : (8:ℝ)^2≤(8:ℝ)^(k+2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hp (show (0:ℝ)≤ r+k+1 by positivity)
  unfold halaszLogWeightCost
  norm_num at hmul
  nlinarith [show (0:ℝ)≤ k by positivity]
lemma halasz_selected_weight_product {k r M : ℕ} (γ : Fin k → ℝ)
    (S : Finset (Fin k)) {C N η : ℝ} (hN : 0< N)
    (htriv : ∀ j,halaszNormalizedWeight r M γ j≤ C)
    (hsel : ∀ j∈S,halaszNormalizedWeight r M γ j≤ C*N^(-η)) :
    (∏ j : Fin k,halaszNormalizedWeight r M γ j)≤ C^k*N^(-(S.card:ℝ)*η) := by
  let w : Fin k → ℝ := fun j => if j∈S then η else 0
  have hw : ∀ j,halaszNormalizedWeight r M γ j≤ C*N^(-w j) := by
    intro j
    by_cases hj : j∈S
    · simpa only [w,if_pos hj] using hsel j hj
    · simpa only [w,if_neg hj,neg_zero,Real.rpow_zero,mul_one] using htriv j
  have hs : (∑ j,w j)=(S.card:ℝ)*η := by
    simp [w]
  calc
    _ ≤ ∏ j,C*N^(-w j) :=
      prod_le_prod (fun j _ => halasz_normalized_weight_nonneg γ j) (fun j _ => hw j)
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        ← Real.rpow_sum_of_pos hN,sum_neg_distrib,hs]
      congr 2
      ring
theorem halasz_log_selected_weight_product {k r M : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    {t z N α lam η : ℝ} (hN : 1≤ N) (hz : N≤ z) (hzhi : z≤2*N)
    (ht : |t|=N^lam) (hscale : N^α≤2*(M:ℝ)) (S : Finset (Fin k))
    (h₁ : ∀ j∈S,η≤α*(j.val+1)) (h₂ : ∀ j∈S,η≤(j.val+1)-lam)
    (h₃ : ∀ j∈S,η≤ lam-(j.val+1)+2*α*(j.val+1)) :
    (∏ j : Fin k,halaszNormalizedWeight r M (halaszLogCoefficient t z) j)≤
      (halaszLogWeightCost k r)^k*N^(-(S.card:ℝ)*η) := by
  apply halasz_selected_weight_product _ S (by linarith : 0< N)
  · intro j
    exact (min_le_left _ _).trans (halasz_log_weight_cost_trivial k r)
  · intro j hj
    exact halasz_log_coordinate_saving hr hM hN hz hzhi ht hscale j
      (h₁ j hj) (h₂ j hj) (h₃ j hj)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_low_height_degree_margin {lam : ℝ}
    (hlo : 49/100≤ lam) (hhi : lam≤9/10) :
    (1:ℝ)/16+(6:ℝ)^2/1024≤ min (1/3:ℝ) (min (1-lam) (lam-1/3)) := by
  apply le_min
  · norm_num
  · apply le_min <;> linarith
lemma halasz_medium_degree_margin {lam : ℝ} (hlo : 9/10≤ lam) (hhi : lam≤48) :
    (1:ℝ)/32≤ lam/2-1/3-(3*lam+6)^2/1024 := by
  have hprod : 0≤(lam-9/10)*(48-lam) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma halasz_large_degree_margin {m : ℝ} (hm : 8≤ m) :
    m^2/4≤(2*m+1)*(m-6)-(12*m)^2/1024 := by
  have hh : 0≤ m*(m-8) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma halasz_large_degree_saving {m lam j : ℝ} (hm : 8≤ m)
    (hlamlo : 6*m-6≤ lam) (hlamhi : lam≤6*m)
    (hjlo : 8*m≤ j) (hjhi : j≤10*m) :
    m-6≤ min (j/4) (min (j-lam) (lam-j/2)) := by
  apply le_min
  · linarith
  · apply le_min <;> linarith
lemma halasz_small_taylor_exponent {lam k : ℝ} (hk : 3*lam+3≤ k) :
    lam-(k+1)/3≤-(4/3:ℝ) := by linarith
lemma halasz_large_taylor_exponent {lam m : ℝ} (hlam : lam≤6*m) :
    lam-(12*m+1)/2≤-(1/2:ℝ) := by linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def halaszLargeDegreeMap (m : ℕ) (hm : 1≤ m) (i : Fin (2*m+1)) : Fin (12*m) :=
  ⟨8*m-1+i.val,by omega⟩
lemma halasz_large_degree_map_injective {m : ℕ} (hm : 1≤ m) :
    Function.Injective (halaszLargeDegreeMap m hm) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  dsimp only [halaszLargeDegreeMap] at hv
  omega
def halaszLargeDegrees (m : ℕ) (hm : 1≤ m) : Finset (Fin (12*m)) :=
  univ.image (halaszLargeDegreeMap m hm)
lemma halasz_large_degrees_card {m : ℕ} (hm : 1≤ m) :
    (halaszLargeDegrees m hm).card=2*m+1 := by
  rw [halaszLargeDegrees,card_image_of_injective _ (halasz_large_degree_map_injective hm)]
  simp
lemma halasz_large_degrees_range {m : ℕ} (hm : 1≤ m) {j : Fin (12*m)}
    (hj : j∈halaszLargeDegrees m hm) : 8*m≤ j.val+1 ∧ j.val+1≤10*m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  dsimp only [halaszLargeDegreeMap]
  have hi := i.isLt
  omega
theorem halasz_large_degree_weight_product {m r M : ℕ} (hm : 8≤ m)
    (hr : 1≤ r) (hM : 1≤ M) {t z N lam : ℝ} (hN : 1≤ N)
    (hz : N≤ z) (hzhi : z≤2*N) (ht : |t|=N^lam)
    (hscale : N^(1/4:ℝ)≤2*(M:ℝ))
    (hlo : 6*(m:ℝ)-6≤ lam) (hhi : lam≤6*m) :
    (∏ j : Fin (12*m),halaszNormalizedWeight r M (halaszLogCoefficient t z) j)≤
      (halaszLogWeightCost (12*m) r)^(12*m)*N^(-((2*m+1:ℕ):ℝ)*((m:ℝ)-6)) := by
  have hm1 : 1≤ m := by omega
  have hdeg (j : Fin (12*m)) (hj : j∈halaszLargeDegrees m hm1) :
      (m:ℝ)-6≤ min (((j.val:ℝ)+1)/4)
        (min (((j.val:ℝ)+1)-lam) (lam-((j.val:ℝ)+1)/2)) := by
    have hj' := halasz_large_degrees_range hm1 hj
    apply halasz_large_degree_saving (by exact_mod_cast hm) hlo hhi
    · exact_mod_cast hj'.1
    · exact_mod_cast hj'.2
  have hh := halasz_log_selected_weight_product hr hM hN hz hzhi ht hscale
    (halaszLargeDegrees m hm1)
    (η := (m:ℝ)-6)
    (fun j hj => by have hd := (le_min_iff.mp (hdeg j hj)).1; linarith)
    (fun j hj => (le_min_iff.mp (le_min_iff.mp (hdeg j hj)).2).1)
    (fun j hj => by have hd := (le_min_iff.mp (le_min_iff.mp (hdeg j hj)).2).2; linarith)
  simpa only [halasz_large_degrees_card] using hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
def halaszSelectedMoment (k : ℕ) : ℕ := (10*k+1)*k
lemma halasz_selected_moment_pos {k : ℕ} (hk : 2≤ k) : 1≤ halaszSelectedMoment k := by
  unfold halaszSelectedMoment
  nlinarith
theorem halasz_selected_double_moment : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ M : ℕ, 1≤ M → ∀ γ : Fin k → ℝ, (∀ j,γ j≠0) →
    ‖∑ b : Fin M,halaszVinogradovPolynomial k M
      (halaszScaledFrequency γ (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^
        (2*halaszSelectedMoment k*halaszSelectedMoment k) ≤
      (32*(halaszSelectedMoment k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
        (M:ℝ)^(4*(halaszSelectedMoment k:ℝ)^2+(k:ℝ)^2/1024)*
          ∏ j,halaszNormalizedWeight (halaszSelectedMoment k) M γ j := by
  obtain ⟨R₀,hR⟩ := halasz_quantitative_mean_value
  refine ⟨R₀,?_⟩
  intro k hk M hM γ hγ
  have hJ := hR k hk M hM
  rw [← halasz_coordinate_total_degree (by omega : 0< k)] at hJ
  have h := halasz_normalized_double_moment (halasz_selected_moment_pos hk) hM γ hγ
    (C := (R₀+k+32:ℝ)^(256*k^4)) (ε := (k:ℝ)^2/2048) hJ
  convert! h using 1
  have he : 2*((k:ℝ)^2/2048)=(k:ℝ)^2/1024 := by ring
  rw [he,← pow_mul,show (256*k^4)*2=512*k^4 by omega]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_moment_root {x B M N d : ℝ} {p : ℕ}
    (hp : 0< p) (hx : 0≤ x) (hB : 0≤ B) (hM : 0< M) (hN : 0< N)
    (h : x^p≤ B*M^(2*p)*N^d) :
    x/M^2≤ B^((p:ℝ)⁻¹)*N^(d/(p:ℝ)) := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hden : 0<(M^2)^p := pow_pos (pow_pos hM 2) p
  have hn : (x/M^2)^p≤ B*N^d := by
    rw [div_pow]
    apply (div_le_iff₀ hden).mpr
    convert! h using 1
    rw [← pow_mul]
    ring
  have hroot : x/M^2≤(B*N^d)^((p:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity : 0≤ x/M^2)
      (mul_nonneg hB (Real.rpow_nonneg hN.le _)) hpR).mpr
    simpa only [Real.rpow_natCast] using hn
  apply hroot.trans_eq
  rw [Real.mul_rpow hB (Real.rpow_nonneg hN.le _),← Real.rpow_mul hN.le]
  rw [div_eq_mul_inv]
lemma halasz_moment_transfer {x A D M N ε σ d : ℝ} {p : ℕ}
    (hp : 0< p) (hx : 0≤ x) (hA : 0≤ A) (hD : 0≤ D)
    (hM : 1≤ M) (hMN : M≤ N) (hε : 0≤ε) (hδ : ε-σ≤ d)
    (h : x^p≤ A*M^(((2*p:ℕ):ℝ)+ε)*D*N^(-σ)) :
    x/M^2≤(A*D)^((p:ℝ)⁻¹)*N^(d/(p:ℝ)) := by
  have hM0 : 0< M := by linarith
  have hN : 1≤ N := hM.trans hMN
  have hN0 : 0< N := hM0.trans_le hMN
  apply halasz_moment_root hp hx (mul_nonneg hA hD) hM0 hN0
  apply h.trans
  have hscale : M^ε*N^(-σ)≤ N^d := by
    calc
      _ ≤ N^ε*N^(-σ) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hM0.le hMN hε) (Real.rpow_nonneg hN0.le _)
      _ = N^(ε-σ) := by rw [← Real.rpow_add hN0]; rfl
      _ ≤ N^d := Real.rpow_le_rpow_of_exponent_le hN hδ
  rw [Real.rpow_add hM0,Real.rpow_natCast]
  calc
    _ = (A*D*M^(2*p))*(M^ε*N^(-σ)) := by ring
    _ ≤ (A*D*M^(2*p))*N^d :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem halasz_large_log_polynomial : ∃ R₀ : ℕ, ∀ m : ℕ, 8≤ m →
    ∀ M : ℕ, 1≤ M → ∀ t z N lam : ℝ, (M:ℝ)≤ N → N≤ z → z≤2*N →
    |t|=N^lam → N^(1/4:ℝ)≤2*(M:ℝ) →
    6*(m:ℝ)-6≤ lam → lam≤6*m →
    let k := 12*m
    let r := halaszSelectedMoment k
    let p := 2*r*r
    ‖∑ b : Fin M,halaszVinogradovPolynomial k M
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
      ((32*(r:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*(halaszLogWeightCost k r)^k)^((p:ℝ)⁻¹)*
        N^(-(m:ℝ)^2/(4*(p:ℝ))) := by
  obtain ⟨R₀,hR⟩ := halasz_selected_double_moment
  refine ⟨R₀,?_⟩
  intro m hm M hM t z N lam hMN hz hzhi ht hscale hlo hhi
  dsimp only
  let k := 12*m
  let r := halaszSelectedMoment k
  let p := 2*r*r
  have hk : 2≤ k := by dsimp only [k]; omega
  have hr : 1≤ r := halasz_selected_moment_pos hk
  have hp : 0< p := by dsimp only [p]; positivity
  have hMR : 1≤(M:ℝ) := by exact_mod_cast hM
  have hN : 1≤ N := hMR.trans hMN
  have hN0 : 0< N := by linarith
  have ht0 : t≠0 := by
    intro ht0
    have hh := Real.rpow_pos_of_pos hN0 lam
    rw [ht0,abs_zero] at ht
    linarith
  have hz0 : z≠0 := by linarith
  have hbase := hR k hk M hM (halaszLogCoefficient t z)
    (halasz_log_coefficient_ne_zero ht0 hz0)
  have hweights := halasz_large_degree_weight_product hm hr hM hN hz hzhi ht hscale hlo hhi
  have hbound := hbase.trans (mul_le_mul_of_nonneg_left hweights (by positivity))
  let A := (32*(r:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)
  let D := (halaszLogWeightCost k r)^k
  have hexp : 4*(r:ℝ)^2=((2*p:ℕ):ℝ) := by
    dsimp only [p]
    push_cast
    ring
  have hbound' :
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^p ≤
      A*(M:ℝ)^(((2*p:ℕ):ℝ)+(k:ℝ)^2/1024)*D*
        N^(-(((2*m+1:ℕ):ℝ)*((m:ℝ)-6))) := by
    convert! hbound using 1
    dsimp only [A,D,k,r]
    rw [hexp]
    ring_nf
  have hmargin : (k:ℝ)^2/1024-((2*m+1:ℕ):ℝ)*((m:ℝ)-6)≤ -(m:ℝ)^2/4 := by
    have hh := halasz_large_degree_margin (by exact_mod_cast hm : (8:ℝ)≤ m)
    dsimp only [k]
    push_cast
    nlinarith only [hh]
  have hh := halasz_moment_transfer hp (by positivity)
    (show 0≤ A by dsimp only [A]; positivity)
    (show 0≤ D by dsimp only [D]; exact pow_nonneg (halasz_log_weight_cost_pos _ _).le _)
    hMR hMN (by positivity : (0:ℝ)≤(k:ℝ)^2/1024) hmargin hbound'
  convert! hh using 1
  congr 1
  congr 1
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_moment_constant_nat {k : ℕ} (hk : 2≤ k) (R₀ : ℕ) :
    (32*halaszSelectedMoment k)^k*(R₀+k+32)^(512*k^4)*
      (8^(k+2)*(halaszSelectedMoment k+k+1))^k ≤
    (R₀+k+32)^(6*(2*halaszSelectedMoment k*halaszSelectedMoment k)) := by
  let R := R₀+k+32
  let r := halaszSelectedMoment k
  have hRk : k≤ R := by dsimp [R]; omega
  have hR32 : 32≤ R := by dsimp [R]; omega
  have hR1 : 1≤ R := by omega
  have hkk : k≤ k^2 := by nlinarith
  have hr : r≤11*k^2 := by dsimp [r,halaszSelectedMoment]; nlinarith only [hkk]
  have hrlo : 10*k^2≤ r := by dsimp [r,halaszSelectedMoment]; nlinarith
  have hR2 : k^2≤ R^2 := Nat.pow_le_pow_left hRk 2
  have h32 : 1024≤ R^2 := by simpa using Nat.pow_le_pow_left hR32 2
  have hbase : 32*r≤ R^4 := by
    calc
      _ ≤ 352*k^2 := by nlinarith only [hr]
      _ ≤ 1024*k^2 := by omega
      _ ≤ R^2*k^2 := Nat.mul_le_mul_right _ h32
      _ ≤ R^2*R^2 := Nat.mul_le_mul_left _ hR2
      _ = _ := by ring
  have hshort : r+k+1≤ R^3 := by
    have hkpos : 1≤ k^2 := by nlinarith
    calc
      _ ≤ 13*k^2 := by nlinarith only [hr,hkk,hkpos]
      _ ≤ 32*k^2 := by omega
      _ ≤ R*k^2 := Nat.mul_le_mul_right _ hR32
      _ ≤ R*R^2 := Nat.mul_le_mul_left _ hR2
      _ = _ := by ring
  have hcost : 8^(k+2)*(r+k+1)≤ R^(k+5) := by
    calc
      _ ≤ R^(k+2)*R^3 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega : 8≤ R) _) hshort
      _ = _ := by rw [← pow_add]
  have hk4 : k^2≤ k^4 := by
    have hh := Nat.pow_le_pow_right (by omega : 1≤ k) (by norm_num : 2≤4)
    exact hh
  have hr2 : 100*k^4≤ r^2 := by
    have hh := Nat.pow_le_pow_left hrlo 2
    nlinarith only [hh]
  have he : 4*k+512*k^4+(k+5)*k≤6*(2*r*r) := by
    nlinarith only [hkk,hk4,hr2]
  calc
    _ ≤ (R^4)^k*R^(512*k^4)*(R^(k+5))^k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase k))
        (Nat.pow_le_pow_left hcost k)
    _ = R^(4*k+512*k^4+(k+5)*k) := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hR1 he
lemma halasz_moment_constant_root {k : ℕ} (hk : 2≤ k) (R₀ : ℕ) :
    ((32*(halaszSelectedMoment k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
      (halaszLogWeightCost k (halaszSelectedMoment k))^k)^
        (((2*halaszSelectedMoment k*halaszSelectedMoment k:ℕ):ℝ)⁻¹) ≤
      (R₀+k+32:ℝ)^6 := by
  have hp : 0<2*halaszSelectedMoment k*halaszSelectedMoment k := by
    have hr := halasz_selected_moment_pos hk
    positivity
  have hB : (32*(halaszSelectedMoment k:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)*
      (halaszLogWeightCost k (halaszSelectedMoment k))^k ≤
      (R₀+k+32:ℝ)^(6*(2*halaszSelectedMoment k*halaszSelectedMoment k)) := by
    dsimp only [halaszLogWeightCost]
    exact_mod_cast halasz_moment_constant_nat hk R₀
  apply (Real.rpow_inv_le_iff_of_pos (by dsimp only [halaszLogWeightCost]; positivity) (by positivity)
    (by exact_mod_cast hp)).mpr
  simpa only [Real.rpow_natCast,← pow_mul] using hB
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_medium_degree_saving {lam k d : ℝ}
    (hlo : 9/10≤ lam) (hhi : lam≤48) (hk0 : 0≤ k) (hk : k≤3*lam+6)
    (hdlo : 3*lam/2≤ d) (hdhi : d≤3*lam/2+1) :
    (1:ℝ)/32+k^2/1024≤ min (d/3) (min (d-lam) (lam-d/3)) := by
  have hm := halasz_medium_degree_margin hlo hhi
  have hk2 : k^2≤(3*lam+6)^2 := by nlinarith
  apply le_min
  · nlinarith
  · apply le_min <;> nlinarith
noncomputable def halaszMediumDegree (lam : ℝ) : ℕ := 3*⌈lam⌉₊+3
noncomputable def halaszMediumActive (lam : ℝ) : ℕ := ⌈3*lam/2⌉₊
lemma halasz_medium_degree_bounds {lam : ℝ} (hlo : 9/10≤ lam) :
    2≤ halaszMediumDegree lam ∧ 1≤ halaszMediumActive lam ∧
    halaszMediumActive lam≤ halaszMediumDegree lam ∧
    3*lam+3≤(halaszMediumDegree lam:ℝ) ∧
    (halaszMediumDegree lam:ℝ)≤3*lam+6 ∧
    3*lam/2≤(halaszMediumActive lam:ℝ) ∧
    (halaszMediumActive lam:ℝ)≤3*lam/2+1 := by
  have hc := Nat.le_ceil lam
  have hc' := Nat.ceil_lt_add_one (by linarith : 0≤ lam)
  have hd := Nat.le_ceil (3*lam/2)
  have hd' := Nat.ceil_lt_add_one (by linarith : 0≤3*lam/2)
  have hklo : 3*lam+3≤(halaszMediumDegree lam:ℝ) := by
    dsimp only [halaszMediumDegree]
    push_cast
    linarith
  have hkhi : (halaszMediumDegree lam:ℝ)≤3*lam+6 := by
    dsimp only [halaszMediumDegree]
    push_cast
    linarith
  have hdlo : 3*lam/2≤(halaszMediumActive lam:ℝ) := hd
  have hdhi : (halaszMediumActive lam:ℝ)≤3*lam/2+1 := hd'.le
  refine ⟨?_,?_,?_,hklo,hkhi,hdlo,hdhi⟩
  · unfold halaszMediumDegree
    omega
  · exact_mod_cast (show (1:ℝ)≤ halaszMediumActive lam by linarith)
  · exact_mod_cast (show (halaszMediumActive lam:ℝ)≤ halaszMediumDegree lam by linarith)
lemma halasz_single_degree_weight_product {k r M d : ℕ} (hr : 1≤ r) (hM : 1≤ M)
    (hd0 : 1≤ d) (hdk : d≤ k) {t z N lam η : ℝ} (hN : 1≤ N)
    (hz : N≤ z) (hzhi : z≤2*N) (ht : |t|=N^lam)
    (hscale : N^(1/3:ℝ)≤2*(M:ℝ))
    (h₁ : η≤(d:ℝ)/3) (h₂ : η≤(d:ℝ)-lam) (h₃ : η≤ lam-(d:ℝ)/3) :
    (∏ j : Fin k,halaszNormalizedWeight r M (halaszLogCoefficient t z) j)≤
      (halaszLogWeightCost k r)^k*N^(-η) := by
  let j : Fin k := ⟨d-1,by omega⟩
  have hj : (j.val:ℝ)+1=d := by
    dsimp only [j]
    rw [Nat.cast_sub hd0,Nat.cast_one]
    ring
  have hh := halasz_log_selected_weight_product hr hM hN hz hzhi ht hscale {j}
    (η := η)
    (fun i hi => by have hi' := mem_singleton.mp hi; subst i; rw [hj]; linarith)
    (fun i hi => by have hi' := mem_singleton.mp hi; subst i; rw [hj]; exact h₂)
    (fun i hi => by have hi' := mem_singleton.mp hi; subst i; rw [hj]; linarith)
  simpa using hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_large_degree_selection {lam : ℝ} (hlam : 48≤ lam) :
    8≤⌈lam/6⌉₊ ∧ 6*(⌈lam/6⌉₊:ℝ)-6≤ lam ∧ lam≤6*(⌈lam/6⌉₊:ℝ) ∧
      (12*⌈lam/6⌉₊:ℝ)≤2*lam+12 := by
  have hlo := Nat.le_ceil (lam/6)
  have hhi := Nat.ceil_lt_add_one (by linarith : 0≤ lam/6)
  refine ⟨?_,by linarith,by linarith,?_⟩
  · exact_mod_cast (show (8:ℝ)≤⌈lam/6⌉₊ by linarith)
  · linarith
lemma halasz_large_root_saving {m : ℕ} (hm : 8≤ m) {lam : ℝ}
    (hlo : 6*(m:ℝ)-6≤ lam) :
    1/((10^8:ℝ)*lam^2)≤
      (m:ℝ)^2/(4*((2*halaszSelectedMoment (12*m)*halaszSelectedMoment (12*m):ℕ):ℝ)) := by
  have hmR : (8:ℝ)≤ m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have hlam : 5*(m:ℝ)≤ lam := by linarith
  have hlam0 : 0< lam := by linarith
  have hr : (halaszSelectedMoment (12*m):ℝ)≤1584*(m:ℝ)^2 := by
    simp only [halaszSelectedMoment,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hr0 : 0<(halaszSelectedMoment (12*m):ℝ) := by
    exact_mod_cast (show 0< halaszSelectedMoment (12*m) from
      lt_of_lt_of_le Nat.zero_lt_one (halasz_selected_moment_pos (by omega)))
  have hp : 0<((2*halaszSelectedMoment (12*m)*halaszSelectedMoment (12*m):ℕ):ℝ) := by
    push_cast
    positivity
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<10^8*lam^2) (by positivity :
    (0:ℝ)<4*((2*halaszSelectedMoment (12*m)*halaszSelectedMoment (12*m):ℕ):ℝ))).mpr
  have hr2 : (halaszSelectedMoment (12*m):ℝ)^2≤1584^2*(m:ℝ)^4 := by
    calc
      _ ≤ (1584*(m:ℝ)^2)^2 := pow_le_pow_left₀ hr0.le hr 2
      _ = _ := by ring
  have hlam2 : 25*(m:ℝ)^2≤ lam^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlam2 (sq_nonneg (m:ℝ))
  push_cast
  nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem halasz_large_log_polynomial_saving : ∃ R₀ : ℕ, ∀ m : ℕ, 8≤ m →
    ∀ M : ℕ, 1≤ M → ∀ t z N lam : ℝ, (M:ℝ)≤ N → N≤ z → z≤2*N →
    |t|=N^lam → N^(1/4:ℝ)≤2*(M:ℝ) → 6*(m:ℝ)-6≤ lam → lam≤6*m →
    ‖∑ b : Fin M,halaszVinogradovPolynomial (12*m) M
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
      (R₀+12*m+32:ℝ)^6*N^(-1/((10^8:ℝ)*lam^2)) := by
  obtain ⟨R₀,hR⟩ := halasz_large_log_polynomial
  refine ⟨R₀,?_⟩
  intro m hm M hM t z N lam hMN hz hzhi ht hscale hlo hhi
  have h := hR m hm M hM t z N lam hMN hz hzhi ht hscale hlo hhi
  have hC := halasz_moment_constant_root (k := 12*m) (by omega) R₀
  push_cast at hC
  have hN : 1≤ N := (show (1:ℝ)≤ M by exact_mod_cast hM).trans hMN
  have hb := neg_le_neg (halasz_large_root_saving hm hlo)
  have he : -(m:ℝ)^2/(4*((2*halaszSelectedMoment (12*m)*halaszSelectedMoment (12*m):ℕ):ℝ)) ≤
      -1/((10^8:ℝ)*lam^2) := by simpa only [neg_div] using hb
  push_cast at h he
  exact h.trans (mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hN he)
    (Real.rpow_nonneg (by linarith) _) (by positivity))
theorem halasz_single_log_polynomial_saving : ∃ R₀ : ℕ, ∀ k : ℕ, 2≤ k →
    ∀ M : ℕ, 1≤ M → ∀ d : ℕ, 1≤ d → d≤ k → ∀ t z N lam q : ℝ,
    (M:ℝ)≤ N → N≤ z → z≤2*N → |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
    q+(k:ℝ)^2/1024≤ min ((d:ℝ)/3) (min ((d:ℝ)-lam) (lam-(d:ℝ)/3)) →
    ‖∑ b : Fin M,halaszVinogradovPolynomial k M
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
      (R₀+k+32:ℝ)^6*N^(-q/((2*halaszSelectedMoment k*halaszSelectedMoment k:ℕ):ℝ)) := by
  obtain ⟨R₀,hR⟩ := halasz_selected_double_moment
  refine ⟨R₀,?_⟩
  intro k hk M hM d hd hdk t z N lam q hMN hz hzhi ht hscale hsave
  let r := halaszSelectedMoment k
  let p := 2*r*r
  let ε : ℝ := (k:ℝ)^2/1024
  let A := (32*(r:ℝ))^k*(R₀+k+32:ℝ)^(512*k^4)
  let D := (halaszLogWeightCost k r)^k
  have hr : 1≤ r := halasz_selected_moment_pos hk
  have hp : 0< p := by dsimp only [p]; positivity
  have hN : 1≤ N := (show (1:ℝ)≤ M by exact_mod_cast hM).trans hMN
  have hN0 : 0< N := by linarith
  have ht0 : t≠0 := by
    intro ht0
    have hpos := Real.rpow_pos_of_pos hN0 lam
    rw [ht0,abs_zero] at ht
    linarith
  have hz0 : z≠0 := by linarith
  have hbase := hR k hk M hM (halaszLogCoefficient t z)
    (halasz_log_coefficient_ne_zero ht0 hz0)
  have hw := halasz_single_degree_weight_product hr hM hd hdk hN hz hzhi ht hscale
    (le_min_iff.mp hsave).1 (le_min_iff.mp (le_min_iff.mp hsave).2).1
    (le_min_iff.mp (le_min_iff.mp hsave).2).2
  have hh := hbase.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hexp : 4*(r:ℝ)^2=((2*p:ℕ):ℝ) := by dsimp only [p]; push_cast; ring
  have hbound :
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖^p ≤
        A*(M:ℝ)^(((2*p:ℕ):ℝ)+ε)*D*N^(-(q+ε)) := by
    convert! hh using 1
    dsimp only [A,D,ε,r]
    rw [hexp]
    ring
  have hroot := halasz_moment_transfer hp (by positivity)
    (show 0≤ A by dsimp only [A]; positivity)
    (show 0≤ D by dsimp only [D]; exact pow_nonneg (halasz_log_weight_cost_pos _ _).le _)
    (show (1:ℝ)≤ M by exact_mod_cast hM) hMN (by dsimp only [ε]; positivity)
    (show ε-(q+ε)≤-q by linarith) hbound
  exact hroot.trans (mul_le_mul_of_nonneg_right (halasz_moment_constant_root hk R₀)
    (Real.rpow_nonneg hN0.le _))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_bounded_root_saving {k : ℕ} (hk : 2≤ k) (hkhi : k≤150)
    {lam : ℝ} (hlam : 49/100≤ lam) :
    1/((10^15:ℝ)*lam^2) ≤
      (1/32:ℝ)/((2*halaszSelectedMoment k*halaszSelectedMoment k:ℕ):ℝ) := by
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hkR : (k:ℝ)≤150 := by exact_mod_cast hkhi
  have hk2 : (k:ℝ)^2≤150^2 := pow_le_pow_left₀ hk0 hkR 2
  have hr : (halaszSelectedMoment k:ℝ)≤225150 := by
    simp only [halaszSelectedMoment,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith
  have hr0 : 0<(halaszSelectedMoment k:ℝ) := by
    exact_mod_cast (show 0< halaszSelectedMoment k from
      lt_of_lt_of_le Nat.zero_lt_one (halasz_selected_moment_pos hk))
  have hr2 := pow_le_pow_left₀ hr0.le hr 2
  have hp : 0<((2*halaszSelectedMoment k*halaszSelectedMoment k:ℕ):ℝ) := by
    push_cast
    positivity
  have hlam0 : 0< lam := by linarith
  have hlam2 : (49/100:ℝ)^2≤ lam^2 := pow_le_pow_left₀ (by norm_num) hlam 2
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<10^15*lam^2) hp).mpr
  push_cast
  nlinarith
lemma halasz_low_degree_saving {lam : ℝ} (hlo : 49/100≤ lam) (hhi : lam≤9/10) :
    (1:ℝ)/32+(6:ℝ)^2/1024≤ min (1/3:ℝ) (min (1-lam) (lam-1/3)) := by
  have hh := halasz_low_height_degree_margin hlo hhi
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem halasz_bounded_log_polynomial : ∃ R₀ : ℕ, ∀ lam : ℝ,
    49/100≤ lam → lam≤48 → ∃ k : ℕ, 2≤ k ∧ k≤150 ∧
      lam-((k:ℝ)+1)/3≤-(1/2:ℝ) ∧
      ∀ M : ℕ, 1≤ M → ∀ t z N : ℝ, (M:ℝ)≤ N → N≤ z → z≤2*N →
      |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
        (R₀+182:ℝ)^6*N^(-1/((10^15:ℝ)*lam^2)) := by
  obtain ⟨R₀,hR⟩ := halasz_single_log_polynomial_saving
  refine ⟨R₀,?_⟩
  intro lam hlo hhi
  have hfinish (k d : ℕ) (hk : 2≤ k) (hkhi : k≤150) (hd : 1≤ d) (hdk : d≤ k)
      (hdeg : (1:ℝ)/32+(k:ℝ)^2/1024≤
        min ((d:ℝ)/3) (min ((d:ℝ)-lam) (lam-(d:ℝ)/3))) :
      ∀ M : ℕ,1≤ M → ∀ t z N : ℝ,(M:ℝ)≤ N → N≤ z → z≤2*N →
      |t|=N^lam → N^(1/3:ℝ)≤2*(M:ℝ) →
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2 ≤
        (R₀+182:ℝ)^6*N^(-1/((10^15:ℝ)*lam^2)) := by
    intro M hM t z N hMN hz hzhi ht hscale
    have hp := hR k hk M hM d hd hdk t z N lam (1/32) hMN hz hzhi ht hscale hdeg
    have hN : 1≤ N := (show (1:ℝ)≤ M by exact_mod_cast hM).trans hMN
    have he := neg_le_neg (halasz_bounded_root_saving hk hkhi hlo)
    have he' : -(1/32:ℝ)/((2*halaszSelectedMoment k*halaszSelectedMoment k:ℕ):ℝ)≤
        -1/((10^15:ℝ)*lam^2) := by simpa only [neg_div] using he
    apply hp.trans
    apply mul_le_mul
    · apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show R₀+k+32≤ R₀+182 by omega)
    · exact Real.rpow_le_rpow_of_exponent_le hN he'
    · exact Real.rpow_nonneg (by linarith) _
    · positivity
  by_cases hlow : lam≤9/10
  · refine ⟨6,by norm_num,by norm_num,by norm_num; linarith,?_⟩
    apply hfinish 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Nat.cast_ofNat,Nat.cast_one] using halasz_low_degree_saving hlo hlow
  · have hmed : 9/10≤ lam := by linarith
    obtain ⟨hk,hd,hdk,hkl,hkh,hdl,hdh⟩ := halasz_medium_degree_bounds hmed
    have hk150 : halaszMediumDegree lam≤150 := by
      exact_mod_cast (show (halaszMediumDegree lam:ℝ)≤150 by linarith)
    refine ⟨halaszMediumDegree lam,hk,hk150,?_,?_⟩
    · have ht := halasz_small_taylor_exponent hkl
      linarith
    · apply hfinish (halaszMediumDegree lam) (halaszMediumActive lam) hk hk150 hd hdk
      exact halasz_medium_degree_saving hmed hhi (by positivity) hkh hdl hdh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
lemma halasz_log_taylor_phase_factor (k : ℕ) (t : ℝ) {z : ℝ} (hz : z≠0) (a b : ℕ) :
    Complex.exp (Complex.I*((t*(Real.log z+halaszLogTaylor k z ((a*b:ℕ):ℝ)):ℝ):ℂ))=
      Complex.exp (Complex.I*((t*Real.log z:ℝ):ℂ))*
        halaszVinogradovCharacter (fun j : Fin k => ((a^(j.val+1):ℕ):ℤ))
          (halaszScaledFrequency (halaszLogCoefficient t z)
            (fun j => ((b^(j.val+1):ℕ):ℤ))) := by
  rw [halasz_log_taylor_character k t hz,← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem halasz_log_bilinear_taylor (k M₁ M₂ : ℕ) (t : ℝ) {z : ℝ}
    (hz : 0< z) (hM : ((M₁*M₂:ℕ):ℝ)≤ z/2) :
    ‖∑ b : Fin M₂,∑ a : Fin M₁,
      Complex.exp (Complex.I*((t*Real.log (z+(a.val+1)*(b.val+1)):ℝ):ℂ))‖≤
      ‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖+
        ((M₁*M₂:ℕ):ℝ)*(2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
  let U := ∑ b : Fin M₂,∑ a : Fin M₁,
    Complex.exp (Complex.I*((t*Real.log (z+(a.val+1)*(b.val+1)):ℝ):ℂ))
  let V := ∑ b : Fin M₂,∑ a : Fin M₁,
    Complex.exp (Complex.I*((t*(Real.log z+
      halaszLogTaylor k z (((a.val+1)*(b.val+1):ℕ):ℝ)):ℝ):ℂ))
  have hdiff : ‖U-V‖≤((M₁*M₂:ℕ):ℝ)*(2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
    dsimp only [U,V]
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _b : Fin M₂,∑ _a : Fin M₁,
          (2*|t| * (((M₁*M₂:ℕ):ℝ)/z)^(k+1)) := by
        apply sum_le_sum
        intro b _
        apply sum_le_sum
        intro a _
        have hab : ((a.val+1)*(b.val+1):ℕ)≤ M₁*M₂ :=
          Nat.mul_le_mul (by omega) (by omega)
        have habR : (((a.val+1)*(b.val+1):ℕ):ℝ)≤((M₁*M₂:ℕ):ℝ) := by exact_mod_cast hab
        have hh := halasz_log_taylor_phase k t hz
          (Nat.cast_nonneg ((a.val+1)*(b.val+1))) (habR.trans hM)
        have hp := pow_le_pow_left₀ (by positivity :
            0≤(((a.val+1)*(b.val+1):ℕ):ℝ)/z)
          (div_le_div_of_nonneg_right habR hz.le) (k+1)
        have hb := mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*|t|)
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hh.trans hb
      _ = _ := by simp; ring
  have hV : ‖V‖=‖∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
      (halaszScaledFrequency (halaszLogCoefficient t z)
        (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖ := by
    have he : V=Complex.exp (Complex.I*((t*Real.log z:ℝ):ℂ))*
        (∑ b : Fin M₂,halaszVinogradovPolynomial k M₁
          (halaszScaledFrequency (halaszLogCoefficient t z)
            (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))) := by
      dsimp only [V]
      simp_rw [halasz_log_taylor_phase_factor k t hz.ne']
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [halaszVinogradovPolynomial,mul_sum]
    rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  have hn : ‖U‖≤‖V‖+‖U-V‖ := by
    calc
      _ = ‖V+(U-V)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  exact hn.trans (by rw [hV]; exact add_le_add le_rfl hdiff)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_short_shift_error (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1) (N d : ℕ) :
    ‖(∑ n∈range N,f (n+d))-(∑ n∈range N,f n)‖≤2*d := by
  have he : (∑ n∈range N,f (n+d))-(∑ n∈range N,f n)=
      (∑ n∈range d,f (n+N))-(∑ n∈range d,f n) := by
    have h1 := sum_range_add f N d
    have h2 := sum_range_add f d N
    rw [Nat.add_comm d N] at h2
    have hh := h1.symm.trans h2
    simp_rw [Nat.add_comm] at hh ⊢
    linear_combination -hh
  rw [he]
  have h1 : ‖∑ n∈range d,f (n+N)‖≤ d := by
    calc
      _ ≤ ∑ n∈range d,‖f (n+N)‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  have h2 : ‖∑ n∈range d,f n‖≤ d := by
    calc
      _ ≤ ∑ n∈range d,‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n∈range d,(1:ℝ) := sum_le_sum (fun _ _ => hf _)
      _ = _ := by simp
  exact (norm_sub_le _ _).trans (by linarith)
theorem halasz_double_shift_averaging (f : ℕ → ℂ) (hf : ∀ n,‖f n‖≤1)
    (N M₁ M₂ : ℕ) (B : ℝ)
    (hB : ∀ n∈range N, ‖∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1))‖≤ B) :
    ((M₁*M₂:ℕ):ℝ)*‖∑ n∈range N,f n‖≤(N:ℝ)*B+2*((M₁*M₂:ℕ):ℝ)^2 := by
  let S := ∑ n∈range N,f n
  let T := ∑ a : Fin M₁,∑ b : Fin M₂,∑ n∈range N,f (n+(a.val+1)*(b.val+1))
  have he : T=∑ n∈range N,∑ a : Fin M₁,∑ b : Fin M₂,
      f (n+(a.val+1)*(b.val+1)) := by
    calc
      _ = ∑ a : Fin M₁,∑ n∈range N,∑ b : Fin M₂,f (n+(a.val+1)*(b.val+1)) := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
      _ = _ := sum_comm
  have hT : ‖T‖≤(N:ℝ)*B := by
    rw [he]
    apply (norm_sum_le _ _).trans
    exact (sum_le_sum hB).trans_eq (by simp)
  have herror : ‖T-((M₁*M₂:ℕ):ℂ)*S‖≤2*((M₁*M₂:ℕ):ℝ)^2 := by
    have he' : T-((M₁*M₂:ℕ):ℂ)*S=
        ∑ a : Fin M₁,∑ b : Fin M₂,((∑ n∈range N,
          f (n+(a.val+1)*(b.val+1)))-S) := by
      simp only [T,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_mul]
      ring
    rw [he']
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    calc
      _ ≤ ∑ _a : Fin M₁,∑ _b : Fin M₂,2*((M₁*M₂:ℕ):ℝ) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        have hh := halasz_short_shift_error f hf N ((a.val+1)*(b.val+1))
        have hab : (a.val+1)*(b.val+1)≤ M₁*M₂ := Nat.mul_le_mul (by omega) (by omega)
        exact hh.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hab)
      _ = _ := by simp [pow_two]; ring
  calc
    _ = ‖((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖T+(((M₁*M₂:ℕ):ℂ)*S-T)‖ := by congr 1; ring
    _ ≤ ‖T‖+‖((M₁*M₂:ℕ):ℂ)*S-T‖ := norm_add_le _ _
    _ = ‖T‖+‖T-((M₁*M₂:ℕ):ℂ)*S‖ := by rw [norm_sub_rev]
    _ ≤ _ := add_le_add hT herror
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset
theorem halasz_log_shift_bound (k H M : ℕ) (hM : 1≤ M) (t : ℝ)
    {x A : ℝ} (hx : 0< x) (hMx : (M:ℝ)^2≤ x/2)
    (hpoly : ∀ n∈range H,
      ‖∑ b : Fin M,halaszVinogradovPolynomial k M
        (halaszScaledFrequency (halaszLogCoefficient t (x+n))
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(M:ℝ)^2≤ A) :
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log (x+n):ℝ):ℂ))‖≤
      (H:ℝ)*(A+2*|t| *((M:ℝ)^2/x)^(k+1))+2*(M:ℝ)^2 := by
  let f : ℕ → ℂ := fun n => Complex.exp (Complex.I*((t*Real.log (x+n):ℝ):ℂ))
  let T := 2*|t| *((M:ℝ)^2/x)^(k+1)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast (show 0< M by omega)
  have hM2 : 0<(M:ℝ)^2 := sq_pos_of_pos hM0
  have hf : ∀ n,‖f n‖≤1 := by
    intro n
    dsimp only [f]
    rw [Complex.norm_exp_I_mul_ofReal]
  have hB : ∀ n∈range H,‖∑ a : Fin M,∑ b : Fin M,
      f (n+(a.val+1)*(b.val+1))‖≤(M:ℝ)^2*(A+T) := by
    intro n hn
    have hxn : 0< x+n := by positivity
    have hlocal := halasz_log_bilinear_taylor k M M t hxn
      (by push_cast; nlinarith [show (0:ℝ)≤ n by positivity])
    have hp := (div_le_iff₀ hM2).mp (hpoly n hn)
    have hquot : (M:ℝ)^2/(x+n)≤(M:ℝ)^2/x :=
      div_le_div_of_nonneg_left (sq_nonneg _) hx (by linarith [show (0:ℝ)≤ n from Nat.cast_nonneg n])
    have herror := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0≤(M:ℝ)^2/(x+n)) hquot (k+1))
      (by positivity : 0≤2*|t|)
    have heq : (∑ a : Fin M,∑ b : Fin M,f (n+(a.val+1)*(b.val+1)))=
        ∑ b : Fin M,∑ a : Fin M,Complex.exp
          (Complex.I*((t*Real.log ((x+n)+(a.val+1)*(b.val+1)):ℝ):ℂ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      dsimp only [f]
      congr 3
      push_cast
      ring_nf
    rw [heq]
    apply hlocal.trans
    push_cast at hp hlocal ⊢
    simp only [← pow_two] at hp hlocal ⊢
    have hE := mul_le_mul_of_nonneg_left herror (sq_nonneg (M:ℝ))
    dsimp only [T] at *
    nlinarith
  have hh := halasz_double_shift_averaging f hf H M M ((M:ℝ)^2*(A+T)) hB
  dsimp only [f] at hh
  apply (mul_le_mul_iff_right₀ hM2).mp
  convert! hh using 1
  · push_cast
    ring
  · dsimp only [T]
    push_cast
    ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
noncomputable def halaszShortScale (N α : ℝ) : ℕ := ⌊N^α⌋₊
lemma halasz_short_scale_bounds {N α : ℝ} (hN : 1≤ N) (hα : 0≤α) :
    1≤ halaszShortScale N α ∧ N^α≤2*(halaszShortScale N α:ℝ) ∧
      (halaszShortScale N α:ℝ)≤ N^α := by
  have hy : 1≤ N^α := Real.one_le_rpow hN hα
  have hy0 : 0≤ N^α := by linarith
  have hp : 1≤ halaszShortScale N α := (Nat.le_floor_iff hy0).mpr (by exact_mod_cast hy)
  have hpR : 1≤(halaszShortScale N α:ℝ) := by exact_mod_cast hp
  refine ⟨hp,?_,Nat.floor_le hy0⟩
  have hh : N^α<(halaszShortScale N α:ℝ)+1 := Nat.lt_floor_add_one _
  linarith
lemma halasz_short_scale_square {N α : ℝ} (hN : 1≤ N) (hα : 0≤α) :
    (halaszShortScale N α:ℝ)^2≤ N^(2*α) := by
  have hb := (halasz_short_scale_bounds hN hα).2.2
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
  convert! hh using 1
  rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0≤ N)]
  congr 1
  ring
lemma halasz_short_scale_le_base {N α : ℝ} (hN : 1≤ N) (hα : 0≤α) (hα1 : α≤1) :
    (halaszShortScale N α:ℝ)≤ N := by
  apply (halasz_short_scale_bounds hN hα).2.2.trans
  convert! Real.rpow_le_rpow_of_exponent_le hN hα1 using 1
  exact (Real.rpow_one N).symm
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_taylor_scale {M k : ℕ} {N x t α lam : ℝ}
    (hN : 1≤ N) (hx : N≤ x) (hM : (M:ℝ)^2≤ N^(2*α)) (ht : |t|=N^lam)
    (hexp : lam+(2*α-1)*((k:ℝ)+1)≤-(1/2:ℝ)) :
    2*|t| * ((M:ℝ)^2/x)^(k+1)≤2*N^(-(1/2:ℝ)) := by
  have hN0 : 0< N := by linarith
  have hx0 : 0< x := hN0.trans_le hx
  have hquot : (M:ℝ)^2/x≤ N^(2*α-1) := by
    calc
      _ ≤ N^(2*α)/x := div_le_div_of_nonneg_right hM hx0.le
      _ ≤ N^(2*α)/N := div_le_div_of_nonneg_left
        (Real.rpow_nonneg hN0.le _) hN0 hx
      _ = _ := by rw [Real.rpow_sub hN0,Real.rpow_one]
  have hp := pow_le_pow_left₀ (by positivity : 0≤(M:ℝ)^2/x) hquot (k+1)
  calc
    _ ≤ 2*|t| * (N^(2*α-1))^(k+1) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2*N^(lam+(2*α-1)*((k:ℝ)+1)) := by
      rw [ht,← Real.rpow_natCast,← Real.rpow_mul hN0.le]
      push_cast
      rw [Real.rpow_add hN0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN hexp) (by norm_num)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
theorem halasz_phase_from_polynomial {N H k : ℕ} (hN : 1≤ N) (hH : H≤ N)
    {a t α lam A : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) (hα : 0≤α) (hαhi : α≤1/3)
    (hA : 0≤ A) (hhalf : (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2) (ht : |t|=(N:ℝ)^lam)
    (htaylor : lam+(2*α-1)*((k:ℝ)+1)≤-(1/2:ℝ))
    (hpoly : ∀ z∈Set.Icc (N:ℝ) (2*N),
      ‖∑ b : Fin (halaszShortScale N α),halaszVinogradovPolynomial k (halaszShortScale N α)
        (halaszScaledFrequency (halaszLogCoefficient t z)
          (fun j => (((b.val+1)^(j.val+1):ℕ):ℤ)))‖/(halaszShortScale N α:ℝ)^2≤ A) :
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log ((N:ℝ)+a+n):ℝ):ℂ))‖≤
      (N:ℝ)*A+4*(N:ℝ)^(2/3:ℝ) := by
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  let M := halaszShortScale N α
  have hM := (halasz_short_scale_bounds hNR hα).1
  have hM2 : (M:ℝ)^2≤(N:ℝ)^(2*α) := halasz_short_scale_square hNR hα
  have hM23 : (M:ℝ)^2≤(N:ℝ)^(2/3:ℝ) := hM2.trans
    (Real.rpow_le_rpow_of_exponent_le hNR (by linarith))
  have hMx : (M:ℝ)^2≤((N:ℝ)+a)/2 := by linarith [ha.1]
  have hx : 0<(N:ℝ)+a := by linarith [ha.1]
  have h := halasz_log_shift_bound k H M hM t hx hMx (A := A) (fun n hn => by
    apply hpoly
    have hnN : n+1≤ N := by have := mem_range.mp hn; omega
    have hnNR : (n:ℝ)+1≤ N := by exact_mod_cast hnN
    exact ⟨by linarith [ha.1,show (0:ℝ)≤ n from Nat.cast_nonneg n],by linarith [ha.2]⟩)
  have he := halasz_taylor_scale hNR (show (N:ℝ)≤(N:ℝ)+a by linarith [ha.1]) hM2 ht htaylor
  have hHR : (H:ℝ)≤ N := by exact_mod_cast hH
  have herr : (H:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ)))≤2*(N:ℝ)^(2/3:ℝ) := by
    calc
      _ ≤ (N:ℝ)*(2*(N:ℝ)^(-(1/2:ℝ))) :=
        mul_le_mul_of_nonneg_right hHR (by positivity)
      _ = 2*((N:ℝ)^(1:ℝ)*(N:ℝ)^(-(1/2:ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2*(N:ℝ)^(1/2:ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hNR (by norm_num : (1/2:ℝ)≤2/3)) (by norm_num)
  apply h.trans
  have hmain := mul_le_mul_of_nonneg_right hHR hA
  have herror := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H)
  nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
theorem halasz_log_phase_bound : ∃ C : ℝ, 1≤ C ∧ ∀ N H : ℕ,
    1≤ N → H≤ N → ∀ a t lam : ℝ, a∈Set.Icc (0:ℝ) 1 → 49/100≤ lam →
    (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2 → |t|=(N:ℝ)^lam →
    ‖∑ n∈range H,Complex.exp (Complex.I*((t*Real.log ((N:ℝ)+a+n):ℝ):ℂ))‖≤
      (N:ℝ)*(C*(lam+1)^6*(N:ℝ)^(-1/((10^15:ℝ)*lam^2)))+
        4*(N:ℝ)^(2/3:ℝ) := by
  obtain ⟨R₁,hR₁⟩ := halasz_bounded_log_polynomial
  obtain ⟨R₂,hR₂⟩ := halasz_large_log_polynomial_saving
  let R := max R₁ R₂
  let C : ℝ := (R+200:ℝ)^6
  have hC : 1≤ C := by
    dsimp only [C]
    exact one_le_pow₀ (by have := (Nat.cast_nonneg R : (0:ℝ)≤ R); linarith)
  refine ⟨C,hC,?_⟩
  intro N H hN hH a t lam ha hlam hhalf ht
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hlam0 : 0< lam := by linarith
  have hlam1 : 1≤ lam+1 := by linarith
  have hC0 : 0≤ C := by linarith
  have hA0 : 0≤ C*(lam+1)^6*(N:ℝ)^(-1/((10^15:ℝ)*lam^2)) := by positivity
  by_cases hsmall : lam≤48
  · obtain ⟨k,hk,hkhi,htay,hpoly⟩ := hR₁ lam hlam hsmall
    apply halasz_phase_from_polynomial hN hH ha (by norm_num : (0:ℝ)≤1/3)
      (by norm_num : (1/3:ℝ)≤1/3) hA0 hhalf ht
      (by convert! htay using 1; ring)
    intro z hz
    have hM := halasz_short_scale_bounds hNR (by norm_num : (0:ℝ)≤1/3)
    have hp := hpoly (halaszShortScale N (1/3)) hM.1 t z N
      (halasz_short_scale_le_base hNR (by norm_num) (by norm_num)) hz.1 hz.2 ht hM.2.1
    apply hp.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
    calc
      (R₁+182:ℝ)^6 ≤ C := by
        apply pow_le_pow_left₀ (by positivity)
        have hR : R₁≤ R := le_max_left _ _
        have hRR : (R₁:ℝ)≤ R := by exact_mod_cast hR
        linarith
      _ ≤ C*(lam+1)^6 := le_mul_of_one_le_right hC0 (one_le_pow₀ hlam1)
  · have hlarge : 48≤ lam := by linarith
    obtain ⟨hm,hlo,hhi,hkbound⟩ := halasz_large_degree_selection hlarge
    let m := ⌈lam/6⌉₊
    apply halasz_phase_from_polynomial (k := 12*m) hN hH ha
      (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1/3) hA0 hhalf ht
    · have hh := halasz_large_taylor_exponent (m := m) hhi
      convert! hh using 1; push_cast; ring
    · intro z hz
      have hM := halasz_short_scale_bounds hNR (by norm_num : (0:ℝ)≤1/4)
      have hp := hR₂ m hm (halaszShortScale N (1/4)) hM.1 t z N lam
        (halasz_short_scale_le_base hNR (by norm_num) (by norm_num)) hz.1 hz.2
        ht hM.2.1 hlo hhi
      apply hp.trans
      apply mul_le_mul
      · calc
          (R₂+12*m+32:ℝ)^6 ≤ ((R+200:ℝ)*(lam+1))^6 := by
            apply pow_le_pow_left₀ (by positivity)
            have hR : R₂≤ R := le_max_right _ _
            have hRR : (R₂:ℝ)≤ R := by exact_mod_cast hR
            have hR0 : 0≤(R:ℝ) := Nat.cast_nonneg _
            have hRL : 0≤(R:ℝ)*lam := mul_nonneg hR0 hlam0.le
            dsimp only [m]
            nlinarith
          _ = C*(lam+1)^6 := by rw [mul_pow]
      · apply Real.rpow_le_rpow_of_exponent_le hNR
        rw [neg_div,neg_div]
        apply neg_le_neg
        apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<10^8*lam^2)
        nlinarith [sq_nonneg lam]
      · exact Real.rpow_nonneg hN0.le _
      · positivity
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_telescoping_weights (w : ℕ → ℝ) (H : ℕ) :
    (∑ n∈range H,(w n-w (n+1)))=w 0-w H := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ,ih]; ring
theorem halasz_weighted_prefix (f : ℕ → ℂ) (w : ℕ → ℝ) (H : ℕ) (B : ℝ)
    (hw : ∀ n≤ H,0≤ w n) (hdec : ∀ n< H,w (n+1)≤ w n)
    (hB : ∀ n≤ H,‖∑ i∈range n,f i‖≤ B) :
    ‖∑ n∈range H,(w n:ℂ)*f n‖≤ w 0*B := by
  have hB0 : 0≤ B := by simpa only [sum_range_zero,norm_zero] using hB 0 (Nat.zero_le H)
  by_cases hH : H=0
  · subst H
    simpa only [sum_range_zero,norm_zero] using mul_nonneg (hw 0 le_rfl) hB0
  have hlast : H-1≤ H := Nat.sub_le H 1
  have heq := sum_range_by_parts w f H
  simp only [Complex.real_smul,Complex.ofReal_sub] at heq
  rw [heq]
  calc
    _ ≤ ‖(w (H-1):ℂ)*(∑ n∈range H,f n)‖+
        ‖∑ n∈range (H-1),((w (n+1):ℂ)-(w n:ℂ))*(∑ i∈range (n+1),f i)‖ := norm_sub_le _ _
    _ ≤ w (H-1)*B+∑ n∈range (H-1),(w n-w (n+1))*B := by
      apply add_le_add
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _ hlast)]
        exact mul_le_mul_of_nonneg_left (hB H le_rfl) (hw _ hlast)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro n hn
        have hnH : n< H := by have := mem_range.mp hn; omega
        have hdiff : 0≤ w n-w (n+1) := sub_nonneg.mpr (hdec n hnH)
        rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hdec n hnH)),neg_sub]
        exact mul_le_mul_of_nonneg_left (hB (n+1) (by omega)) hdiff
    _ = w 0*B := by rw [← sum_mul,halasz_telescoping_weights]; ring
lemma halasz_cpow_real_phase {x : ℝ} (hx : 0< x) (s : ℂ) :
    (x:ℂ)^(-s)=(x^(-s.re):ℝ)*
      Complex.exp (Complex.I*((-s.im*Real.log x:ℝ):ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Real.rpow_def_of_pos hx,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.ofReal_log hx.le]
  congr 1
  apply Complex.ext <;> simp [mul_comm]
theorem halasz_weighted_log_prefix {x : ℝ} (hx : 0< x) (s : ℂ) (hσ : 0≤ s.re)
    (H : ℕ) (B : ℝ)
    (hB : ∀ n≤ H,‖∑ i∈range n,Complex.exp
      (Complex.I*((-s.im*Real.log (x+i):ℝ):ℂ))‖≤ B) :
    ‖∑ n∈range H,((x+n:ℝ):ℂ)^(-s)‖≤ x^(-s.re)*B := by
  have heq : (∑ n∈range H,((x+n:ℝ):ℂ)^(-s))=
      ∑ n∈range H,((x+n)^(-s.re):ℝ)*Complex.exp
        (Complex.I*((-s.im*Real.log (x+n):ℝ):ℂ)) := by
    apply sum_congr rfl
    intro n _
    exact halasz_cpow_real_phase (by positivity) s
  rw [heq]
  have h := halasz_weighted_prefix
    (fun n => Complex.exp (Complex.I*((-s.im*Real.log (x+n):ℝ):ℂ)))
    (fun n => (x+n)^(-s.re)) H B
    (fun n _ => Real.rpow_nonneg (by positivity) _)
    (fun n _ => Real.rpow_le_rpow_of_nonpos (by positivity)
      (by push_cast; linarith) (neg_nonpos.mpr hσ)) hB
  simpa only [Nat.cast_zero,add_zero] using h
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Set
lemma halasz_cubic_balance {δ x L : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hL : 0 < L) :
    δ*x-x^3/(1000*L^2) ≤
      1000*δ^(3/2:ℝ)*L-x^3/(2000*L^2) := by
  have hr : δ^(3/2:ℝ) = δ*Real.sqrt δ := by
    by_cases hz : δ=0
    · simp [hz]
    have hδ0 : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hδ0,Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hd : Real.sqrt δ^2 = δ := Real.sq_sqrt hδ
  have hl2 : 0 < L^2 := sq_pos_of_pos hL
  have hx3 : 0 ≤ x^3 := pow_nonneg hx _
  have he : x^3/(1000*L^2) = 2*(x^3/(2000*L^2)) := by
    field_simp
    ring
  rw [he,hr]
  by_cases hsmall : x ≤ 1000*Real.sqrt δ*L
  · have hh := mul_le_mul_of_nonneg_left hsmall hδ
    have hn : 0 ≤ x^3/(2000*L^2) := by positivity
    nlinarith only [hh,hn]
  · have hbig : 1000*Real.sqrt δ*L ≤ x := (lt_of_not_ge hsmall).le
    have hs := mul_self_le_mul_self (by positivity : 0 ≤ 1000*Real.sqrt δ*L) hbig
    have hs' : 2000*δ*L^2 ≤ x^2 := by
      have hn : 0 ≤ δ*L^2 := by positivity
      nlinarith only [hs,hd,hn]
    have hc : δ*x ≤ x^3/(2000*L^2) := by
      apply (le_div_iff₀ (by positivity : 0 < 2000*L^2)).mpr
      have hh := mul_le_mul_of_nonneg_right hs' hx
      nlinarith only [hh]
    have hn : 0 ≤ 1000*(δ*Real.sqrt δ)*L := by positivity
    linarith only [hc,hn]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_cubic_maximum {δ y L : ℝ} (hδ : 0≤δ) (hy : 0≤ y) (hL : 0< L) :
    δ*y-y^3/((10^15:ℝ)*L^2)≤(10^9:ℝ)*δ^(3/2:ℝ)*L := by
  have hh := halasz_cubic_balance hδ hy (show 0<(10^6:ℝ)*L by positivity)
  have he : (1000:ℝ)*((10^6:ℝ)*L)^2=(10^15:ℝ)*L^2 := by ring
  rw [he] at hh
  have hn : 0≤ y^3/(2000*((10^6:ℝ)*L)^2) := by positivity
  nlinarith
lemma halasz_log_cubic_identity {N L lam : ℝ} (hL : 0< L)
    (hy : 0< Real.log N) (hLlam : L=lam*Real.log N) :
    (-1/((10^15:ℝ)*lam^2))*Real.log N =
      -(Real.log N)^3/((10^15:ℝ)*L^2) := by
  have hlam : 0< lam := by nlinarith
  rw [hLlam]
  field_simp
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
theorem halasz_log_dirichlet_block : ∃ C : ℝ, 1≤ C ∧ ∀ N H : ℕ,
    1≤ N → H≤ N → ∀ a : ℝ, a∈Set.Icc (0:ℝ) 1 → ∀ s : ℂ,
    2/3≤ s.re → ∀ L lam : ℝ, 0< L → 1≤ Real.log N →
    L=lam*Real.log N → 49/100≤ lam →
    (N:ℝ)^(2/3:ℝ)≤(N:ℝ)/2 → |s.im|=(N:ℝ)^lam →
    ‖∑ n∈range H,(((N:ℝ)+a+n:ℝ):ℂ)^(-s)‖≤
      C*(L+1)^6*Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)+4 := by
  obtain ⟨C,hC,hphase⟩ := halasz_log_phase_bound
  refine ⟨C,hC,?_⟩
  intro N H hN hH a ha s hσ L lam hL hy hLy hlam hhalf ht
  have hNR : 1≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hx : 0<(N:ℝ)+a := by linarith [ha.1]
  have hlam0 : 0< lam := by linarith
  have hlamL : lam≤ L := by nlinarith
  let δ := max (1-s.re) 0
  let η := 1/((10^15:ℝ)*lam^2)
  let A := C*(lam+1)^6*(N:ℝ)^(-η)
  have hA : 0≤ A := by dsimp only [A]; positivity
  have hw := halasz_weighted_log_prefix hx s (by linarith : 0≤ s.re) H
    ((N:ℝ)*A+4*(N:ℝ)^(2/3:ℝ)) (fun n hn => by
      have hh := hphase N n hN (hn.trans hH) a (-s.im) lam ha hlam hhalf
        (by simpa only [abs_neg] using ht)
      simpa only [A,η,neg_div] using hh)
  have hwbase : ((N:ℝ)+a)^(-s.re)≤(N:ℝ)^(-s.re) :=
    Real.rpow_le_rpow_of_nonpos hN0 (by linarith [ha.1]) (by linarith)
  apply hw.trans
  apply (mul_le_mul_of_nonneg_right hwbase (by positivity)).trans
  have hmain : (N:ℝ)^(-s.re)*((N:ℝ)*A)=
      C*(lam+1)^6*Real.exp ((1-s.re)*Real.log N-
        (Real.log N)^3/((10^15:ℝ)*L^2)) := by
    have hp : (N:ℝ)^(-s.re)*(N:ℝ)*(N:ℝ)^(-η)=
        (N:ℝ)^(1-s.re-η) := by
      calc
        _ = (N:ℝ)^(-s.re+1)*(N:ℝ)^(-η) := by
          rw [Real.rpow_add hN0,Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
    dsimp only [A]
    calc
      _ = C*(lam+1)^6*((N:ℝ)^(-s.re)*(N:ℝ)*(N:ℝ)^(-η)) := by ring
      _ = C*(lam+1)^6*Real.exp ((1-s.re-η)*Real.log N) := by
        rw [hp,Real.rpow_def_of_pos hN0]
        congr 2
        ring
      _ = _ := by
        congr 2
        have he := halasz_log_cubic_identity hL (show 0< Real.log N by linarith) hLy
        dsimp only [η]
        calc
          _ = (1-s.re)*Real.log N+(-1/((10^15:ℝ)*lam^2))*Real.log N := by ring
          _ = _ := by rw [he]; ring
  have htail : (N:ℝ)^(-s.re)*(N:ℝ)^(2/3:ℝ)≤1 := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hNR
    linarith
  have hcubic : (1-s.re)*Real.log N-(Real.log N)^3/((10^15:ℝ)*L^2)≤
      (10^9:ℝ)*δ^(3/2:ℝ)*L := by
    have hh := halasz_cubic_maximum (show 0≤δ from le_max_right _ _)
      (show 0≤ Real.log N by linarith) hL
    have hm := mul_le_mul_of_nonneg_right (show 1-s.re≤δ from le_max_left _ _)
      (show 0≤ Real.log N by linarith)
    linarith
  have hcoef : C*(lam+1)^6≤ C*(L+1)^6 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) 6) (by linarith)
  have hresult := mul_le_mul hcoef (Real.exp_le_exp.mpr hcubic)
    (Real.exp_pos _).le (by positivity : 0≤ C*(L+1)^6)
  rw [mul_add,hmain]
  nlinarith only [hresult,htail]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem halasz_dyadic_prefix (f : ℕ → ℂ) {B : ℝ} (hB : 0≤ B)
    (hzero : ‖f 0‖≤ B)
    (K : ℕ) (hblock : ∀ k< K, ∀ H : ℕ, H≤2^k → ‖∑ i∈range H,f (2^k+i)‖≤ B) :
    ∀ M : ℕ, M≤2^K → ‖∑ n∈range M,f n‖≤((K:ℝ)+1)*B := by
  induction K with
  | zero =>
    intro M hM
    have hM1 : M≤1 := by simpa only [pow_zero] using hM
    interval_cases M
    · simpa using hB
    · simpa using hzero
  | succ K ih =>
    have hprev : ∀ k< K, ∀ H : ℕ, H≤2^k → ‖∑ i∈range H,f (2^k+i)‖≤ B :=
      fun k hk H hH => hblock k (by omega) H hH
    intro M hM
    by_cases hsmall : M≤2^K
    · have hh := ih hprev M hsmall
      push_cast
      linarith
    · have hsplit : M=2^K+(M-2^K) := by omega
      have htail : M-2^K≤2^K := by rw [pow_succ] at hM; omega
      conv_lhs => rw [hsplit, sum_range_add]
      apply (norm_add_le _ _).trans
      have hleft := ih hprev (2^K) le_rfl
      have hright := hblock K (by omega) (M-2^K) htail
      push_cast
      linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
lemma halasz_weak_strip_cost {δ L : ℝ} (hδ : 0≤δ) (hL : 0< L)
    (hδhi : δ≤4*L^(-(2/3:ℝ))) :
    δ^(3/2:ℝ)*L≤(4:ℝ)^(3/2:ℝ) := by
  calc
    _ ≤ (4*L^(-(2/3:ℝ)))^(3/2:ℝ)*L := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hδ hδhi (by norm_num)) hL.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL.le _),
        ← Real.rpow_mul hL.le]
      norm_num only [show (-(2/3:ℝ))*(3/2)=-1 by norm_num,Real.rpow_neg_one]
      field_simp
lemma halasz_dyadic_log (k : ℕ) : Real.log ((2^k:ℕ):ℝ)=(k:ℝ)*Real.log 2 := by
  push_cast
  rw [Real.log_pow]
lemma halasz_dyadic_size {k : ℕ} (hk : 3≤ k) :
    1≤ Real.log ((2^k:ℕ):ℝ) ∧
      ((2^k:ℕ):ℝ)^(2/3:ℝ)≤((2^k:ℕ):ℝ)/2 := by
  have hkR : (3:ℝ)≤ k := by exact_mod_cast hk
  have hlog2 : (1/2:ℝ)≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  refine ⟨?_,?_⟩
  · rw [halasz_dyadic_log]
    nlinarith
  · have hp : ((2^k:ℕ):ℝ)=(2:ℝ)^(k:ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    rw [hp,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have he : (k:ℝ)*(2/3)≤(k:ℝ)-1 := by linarith
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he
    simpa only [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one] using hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
theorem halasz_dyadic_dirichlet : ∃ C : ℝ, 1≤ C ∧ ∀ K : ℕ, ∀ L : ℝ,
    1≤ L → (K:ℝ)*Real.log 2≤(100/49:ℝ)*L → ∀ a : ℝ,
    a∈Set.Icc (0:ℝ) 1 → ∀ s : ℂ, 2/3≤ s.re → |s.im|=Real.exp L →
    max (1-s.re) 0≤4*L^(-(2/3:ℝ)) →
    ‖∑ n∈range (2^K-1),(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖≤
      ((K:ℝ)+1)*C*(L+1)^6 := by
  obtain ⟨C₀,hC₀,hblock⟩ := halasz_log_dirichlet_block
  let D := (10^9:ℝ)*(4:ℝ)^(3/2:ℝ)
  let C := C₀*Real.exp D+8
  have hCE : 0≤ C₀*Real.exp D := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hC : 1≤ C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro K L hL hKL a ha s hσ ht hδ
  have hL0 : 0< L := by linarith
  have hpow : 1≤(L+1)^6 := one_le_pow₀ (by linarith)
  have hB0 : 0≤ C*(L+1)^6 := by positivity
  let f : ℕ → ℂ := fun n => if n=0 then 0 else (((n:ℝ)+a:ℝ):ℂ)^(-s)
  have hf0 : ‖f 0‖≤ C*(L+1)^6 := by simpa [f] using hB0
  have hblocks : ∀ k< K, ∀ H : ℕ, H≤2^k →
      ‖∑ i∈range H,f (2^k+i)‖≤ C*(L+1)^6 := by
    intro k hk H hH
    have hNk : 1≤2^k := Nat.one_le_pow _ _ (by norm_num)
    have heq : (∑ i∈range H,f (2^k+i))=
        ∑ i∈range H,((((2^k:ℕ):ℝ)+a+i:ℝ):ℂ)^(-s) := by
      apply sum_congr rfl
      intro i _
      have hn : 2^k+i≠0 := by omega
      simp only [f,if_neg hn,Nat.cast_add]
      congr 2
      ring
    rw [heq]
    by_cases hsmall : k<3
    · have hNH : H≤4 := by interval_cases k <;> norm_num at hH ⊢ <;> omega
      have hs : ‖∑ i∈range H,((((2^k:ℕ):ℝ)+a+i:ℝ):ℂ)^(-s)‖≤ H := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _i∈range H,(1:ℝ) := by
            apply sum_le_sum
            intro i _
            have hx : (1:ℝ)≤((2^k:ℕ):ℝ)+a+i := by
              have hNR : (1:ℝ)≤(2^k:ℕ) := by exact_mod_cast hNk
              have hi : (0:ℝ)≤ i := Nat.cast_nonneg _
              linarith [ha.1]
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith :
              (0:ℝ)<((2^k:ℕ):ℝ)+a+i)]
            simp only [Complex.neg_re]
            exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
          _ = _ := by simp
      have hHR : (H:ℝ)≤4 := by exact_mod_cast hNH
      have hCB : 8≤ C*(L+1)^6 := by
        have hC8 : 8≤ C := by dsimp only [C]; linarith
        nlinarith
      linarith
    · have hk3 : 3≤ k := by omega
      obtain ⟨hlog,hhalf⟩ := halasz_dyadic_size hk3
      have hy : 0< Real.log ((2^k:ℕ):ℝ) := by linarith
      let lam := L/Real.log ((2^k:ℕ):ℝ)
      have hLy : L=lam*Real.log ((2^k:ℕ):ℝ) := by dsimp only [lam]; field_simp
      have hlam : 49/100≤ lam := by
        apply (le_div_iff₀ hy).mpr
        have hkR : (k:ℝ)≤ K := by exact_mod_cast hk.le
        have hlog2 : 0≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hh := mul_le_mul_of_nonneg_right hkR hlog2
        rw [halasz_dyadic_log]
        nlinarith
      have ht' : |s.im|=((2^k:ℕ):ℝ)^lam := by
        rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<(2^k:ℕ)),ht]
        congr 1
        dsimp only [lam]
        field_simp
      have hb := hblock (2^k) H hNk hH a ha s hσ L lam hL0 hlog hLy hlam hhalf ht'
      have hcost := halasz_weak_strip_cost (show 0≤ max (1-s.re) 0 from le_max_right _ _) hL0 hδ
      have hexp : Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)≤ Real.exp D := by
        apply Real.exp_le_exp.mpr
        dsimp only [D]
        nlinarith
      have hc : C₀*(L+1)^6*Real.exp ((10^9:ℝ)*(max (1-s.re) 0)^(3/2:ℝ)*L)≤
          C₀*(L+1)^6*Real.exp D := mul_le_mul_of_nonneg_left hexp (by positivity)
      apply hb.trans
      dsimp only [C]
      nlinarith
  have hp := halasz_dyadic_prefix f hB0 hf0 K hblocks (2^K) le_rfl
  have heq : (∑ n∈range (2^K),f n)=
      ∑ n∈range (2^K-1),(((n+1:ℕ):ℝ)+a:ℂ)^(-s) := by
    have hK : 2^K=(2^K-1)+1 := by have := Nat.one_le_pow K 2 (by norm_num); omega
    rw [hK,sum_range_succ']
    simp only [f,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,ite_true,Nat.add_sub_cancel,Complex.ofReal_add,
      Nat.cast_zero,add_zero]
  rw [heq] at hp
  simpa only [mul_assoc] using hp
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
noncomputable def halaszDyadicCutoffDegree (L : ℝ) : ℕ := ⌈2*L/Real.log 2⌉₊+1
lemma halasz_dyadic_cutoff_bounds {L : ℝ} (hL : 100≤ L) :
    let K := halaszDyadicCutoffDegree L
    1≤2^K-1 ∧ (K:ℝ)*Real.log 2≤(100/49:ℝ)*L ∧
      (K:ℝ)≤4*L+2 ∧
      (Real.exp L)^2≤((2^K-1:ℕ):ℝ) ∧
      ((2^K-1:ℕ):ℝ)≤4*(Real.exp L)^2 := by
  have hL0 : 0< L := by linarith
  have hlog : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hloglo : (1/2:ℝ)≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hloghi : Real.log 2≤1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  let K := halaszDyadicCutoffDegree L
  have hceil : 2*L/Real.log 2≤(⌈2*L/Real.log 2⌉₊:ℝ) := Nat.le_ceil _
  have hceilhi := Nat.ceil_lt_add_one (show 0≤2*L/Real.log 2 by positivity)
  have hK : (K:ℝ)<2*L/Real.log 2+2 := by dsimp only [K,halaszDyadicCutoffDegree]; push_cast; linarith
  have hKlo : 2*L+Real.log 2≤(K:ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hceil hlog.le
    have he : 2*L/Real.log 2*Real.log 2=2*L := by field_simp
    rw [he] at hh
    dsimp only [K,halaszDyadicCutoffDegree]
    push_cast
    linarith
  have hKhi : (K:ℝ)*Real.log 2≤2*L+2*Real.log 2 := by
    have hh := mul_lt_mul_of_pos_right hK hlog
    have he : (2*L/Real.log 2+2)*Real.log 2=2*L+2*Real.log 2 := by field_simp
    rw [he] at hh
    exact hh.le
  have hKlinear : (K:ℝ)≤4*L+2 := by
    have hq : 2*L/Real.log 2≤4*L := (div_le_iff₀ hlog).mpr (by nlinarith)
    linarith
  have hpow : ((2^K:ℕ):ℝ)=Real.exp ((K:ℝ)*Real.log 2) := by
    push_cast
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have hexp (y : ℝ) : Real.exp (2*y)=(Real.exp y)^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  have hpowlo : 2*(Real.exp L)^2≤((2^K:ℕ):ℝ) := by
    rw [hpow]
    have hh := Real.exp_le_exp.mpr hKlo
    have he : Real.exp (2*L+Real.log 2)=2*(Real.exp L)^2 := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),hexp]
      ring
    rwa [he] at hh
  have hpowhi : ((2^K:ℕ):ℝ)≤4*(Real.exp L)^2 := by
    rw [hpow]
    have hh := Real.exp_le_exp.mpr hKhi
    have he : Real.exp (2*L+2*Real.log 2)=4*(Real.exp L)^2 := by
      rw [Real.exp_add,hexp,hexp,Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    rwa [he] at hh
  have hE : 1≤ Real.exp L := Real.one_le_exp_iff.mpr (by linarith)
  have hNcast : ((2^K-1:ℕ):ℝ)=((2^K:ℕ):ℝ)-1 := by
    rw [Nat.cast_sub (Nat.one_le_pow K 2 (by norm_num)),Nat.cast_one]
  have hN : 1≤2^K-1 := by
    have hh : (1:ℝ)≤((2^K-1:ℕ):ℝ) := by rw [hNcast]; nlinarith
    exact_mod_cast hh
  refine ⟨hN,by nlinarith,hKlinear,?_,?_⟩
  · rw [hNcast]
    nlinarith
  · rw [hNcast]
    linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter MeasureTheory
open scoped Topology
noncomputable def halaszHurwitzDifference (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  (((n+1:ℕ):ℝ)+a:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s)
lemma halasz_shifted_cpow_difference {x a : ℝ} (hx : 0< x) (ha : 0≤ a)
    {s : ℂ} (hs : 0< s.re) :
    ‖((x+a:ℝ):ℂ)^(-s)-(x:ℂ)^(-s)‖≤‖s‖*x^(-(s.re+1))*a := by
  have hs0 : -s≠0 := neg_ne_zero.mpr (fun h => by subst s; simp at hs)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y:ℂ)^(-s))
    (f' := fun y => -s*(y:ℂ)^(-s-1)) (a := x) (b := x+a)
    (C := ‖s‖*x^(-(s.re+1)))
    (fun y hy => (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt)
    (fun y hy => by
      rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]
      simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
      rw [show -s.re-1= -(s.re+1) by ring]
      exact Real.rpow_le_rpow_of_nonpos hx hy.1 (by linarith))
    (x+a) (by constructor <;> linarith)
  simpa only [add_sub_cancel_left] using hh
lemma halasz_hurwitz_difference_norm {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    (n : ℕ) {s : ℂ} (hs : 0< s.re) :
    ‖halaszHurwitzDifference a n s‖≤‖s‖*((n+1:ℕ):ℝ)^(-(s.re+1)) := by
  have hh := halasz_shifted_cpow_difference
    (x := ((n+1:ℕ):ℝ)) (by positivity) ha.1 hs
  have hpos : 0≤‖s‖*((n+1:ℕ):ℝ)^(-(s.re+1)) := by positivity
  have hh' := hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 hpos)
  simpa only [halaszHurwitzDifference,Complex.ofReal_add,Complex.ofReal_natCast] using hh'
lemma halasz_hurwitz_difference_summable {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) : Summable (fun n => halaszHurwitzDifference a n s) := by
  have hp : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(s.re+1))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
  exact (hp.mul_left ‖s‖).of_norm_bounded (halasz_hurwitz_difference_norm ha · hs)
lemma halasz_hurwitz_difference_differentiable {a : ℝ} (ha : 0≤ a) (n : ℕ) :
    Differentiable ℂ (halaszHurwitzDifference a n) := by
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast (show n+1≠0 by omega)
  have hna : ((((n+1:ℕ):ℝ)+a):ℂ)≠0 := by
    exact_mod_cast (show (((n+1:ℕ):ℝ)+a)≠0 from (by positivity))
  exact (differentiable_id.neg.const_cpow (Or.inl hna)).sub
    (differentiable_id.neg.const_cpow (Or.inl hn))
lemma halasz_hurwitz_difference_tsum_differentiableAt {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 0< s.re) :
    DifferentiableAt ℂ (fun z => ∑' n,halaszHurwitzDifference a n z) s := by
  let V := Metric.ball s (s.re/2)
  have hp : Summable (fun n : ℕ => (‖s‖+s.re/2)*((n+1:ℕ):ℝ)^(-(s.re/2+1))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -(s.re/2+1)< -1)).comp_injective
      Nat.succ_injective).mul_left _
  have hb : ∀ n z,z∈V → ‖halaszHurwitzDifference a n z‖≤
      (‖s‖+s.re/2)*((n+1:ℕ):ℝ)^(-(s.re/2+1)) := by
    intro n z hz
    have hdist : ‖z-s‖< s.re/2 := by simpa only [V,Metric.mem_ball,dist_eq_norm] using hz
    have hre : s.re/2< z.re := by
      have h := (Complex.abs_re_le_norm (z-s)).trans_lt hdist
      rw [Complex.sub_re] at h
      have := (abs_lt.mp h).1
      linarith
    have hn : ‖z‖≤‖s‖+s.re/2 := by
      have hh := norm_add_le (z-s) s
      rw [sub_add_cancel] at hh
      linarith
    exact (halasz_hurwitz_difference_norm ha n (by linarith)).trans
      (mul_le_mul hn
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤ n+1 by omega))
          (by linarith)) (by positivity) (by positivity))
  exact (Complex.differentiableOn_tsum_of_summable_norm hp
    (fun n => (halasz_hurwitz_difference_differentiable ha.1 n).differentiableOn)
    Metric.isOpen_ball hb).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs)))
end TwoPointCorrelations
end OAI
namespace OAI
open scoped BigOperators
namespace TwoPointCorrelations
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open scoped ComplexConjugate
open Filter Finset
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
noncomputable def squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)
noncomputable def characterTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
lemma characterTwist_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖characterTwist χ t n‖ ≤ 1 := by
  simpa only [characterTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using
    χ.norm_le_one (n : ZMod q)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
def PrimeReciprocalInput : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ sievePrimesUpTo y, 1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C
lemma sievePrimesUpTo_prime (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
    Nat.Prime p := (mem_filter.mp hp).2
lemma sievePrimesUpTo_le (y : ℝ) (hy : 0 ≤ y) (p : ℕ)
    (hp : p ∈ sievePrimesUpTo y) : (p : ℝ) ≤ y := by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TwoPointCorrelations
end OAI
namespace Erdos970
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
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
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by
    exact ((RCLike.ofRealCLM (K := 𝕜)).continuous.measurable.comp (show Measurable B1 by unfold B1; fun_prop)).aestronglyMeasurable) (M := 1 / 2)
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
end Erdos970
namespace Erdos970
namespace Real
open _root_.Real _root_.Filter _root_.Asymptotics
end Real
section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology
end Issue1584
namespace Mertens
open _root_.Real Erdos970.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert! MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
end LogZetaInteg
end
section
open MeasureTheory Set
end
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem sum_prime_div_eq_log_log : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [sum_prime_div_eq]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
end Mertens
end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma sievePrimesUpTo_eq_Ioc (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem primeReciprocalInput : PrimeReciprocalInput := by
  obtain ⟨C, hC⟩ := Erdos970.Mertens.sum_prime_div_eq_log_log
  refine ⟨C, fun x hx => ?_⟩
  rw [sievePrimesUpTo_eq_Ioc]
  exact hC x hx
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma mrt_sievePrimesUpTo_nat (N : ℕ) : sievePrimesUpTo (N : ℝ) = primesUpTo N := by
  ext p
  simp only [sievePrimesUpTo, primesUpTo, mem_filter, mem_Iic, Nat.floor_natCast,
    mem_range, Nat.lt_succ_iff]
lemma mrt_prime_inverse_square_sum (N : ℕ) :
    (∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
  have hs : primesUpTo N ⊆ Ioo 0 (N + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨(mem_filter.mp hp).2.pos, mem_range.mp (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ n ∈ Ioo 0 (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2 := by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
lemma mrt_sievePrimesUpTo_mono {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
lemma mrtPrimeBand_prime {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  sievePrimesUpTo_prime Q p (mem_sdiff.mp hp).1
lemma mrtPrimeBand_bounds {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, sievePrimesUpTo_le Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    mrtPrimeBand_prime hp⟩)
lemma mrtPrimeBand_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (mrt_sievePrimesUpTo_mono hPQ)
theorem mrt_prime_band_mertens : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [mrtPrimeBand_mass hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def mrtPrimePowerTail (a : ℝ) (X : ℕ) : Finset ℕ :=
  mrtPrimeBand (Real.exp ((Real.log (X:ℝ))^a)) X
theorem mrt_prime_power_tail_mass :
    ∃ C : ℝ, 0≤ C ∧ ∀ a : ℝ, 0≤ a → a≤1 → ∀ X : ℕ,
      1≤ Real.log (X:ℝ) →
      (1-a)*Real.log (Real.log (X:ℝ))-C ≤
        ∑ p ∈ mrtPrimePowerTail a X, 1/(p:ℝ) := by
  obtain ⟨C,hC,hm⟩ := mrt_prime_band_mertens
  refine ⟨C,hC,?_⟩
  intro a ha ha1 X hL
  have hL0 : 0< Real.log (X:ℝ) := by linarith
  have hX0 : (0:ℝ)< X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL0)
  have hpow : 1≤(Real.log (X:ℝ))^a := Real.one_le_rpow hL ha
  have hP : 2≤ Real.exp ((Real.log (X:ℝ))^a) := by
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ))^a)]
  have hPX : Real.exp ((Real.log (X:ℝ))^a) ≤ (X:ℝ) := by
    calc
      _ ≤ Real.exp (Real.log (X:ℝ)) := Real.exp_le_exp.mpr
        (Real.rpow_le_self_of_one_le hL ha1)
      _ = _ := Real.exp_log hX0
  have hh := (abs_le.mp (hm _ _ hP hPX)).1
  rw [Real.log_exp,Real.log_rpow hL0] at hh
  change (1-a)*Real.log (Real.log (X:ℝ))-C ≤
    ∑ p ∈ mrtPrimeBand (Real.exp ((Real.log (X:ℝ))^a)) X, 1/(p:ℝ)
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped ComplexConjugate Classical
lemma mrt_liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville,ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
lemma mrt_prime_sum_real (S : Finset ℕ) (g : ℕ → ℂ) :
    (∑ p ∈ S, (1+(g p).re)/(p:ℝ)) =
      (∑ p ∈ S, 1/(p:ℝ))+(∑ p ∈ S, g p/((p:ℝ):ℂ)).re := by
  simp only [Complex.re_sum,Complex.div_ofReal_re,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring
lemma mrt_liouville_distance_sum (g : ℕ → ℂ) (N : ℕ) :
    squaredDistance liouville g N =
      ∑ p ∈ primesUpTo N, (1+(g p).re)/(p:ℝ) := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p hp
  rw [mrt_liouville_prime (mem_filter.mp hp).2]
  simp
lemma mrt_liouville_distance_band_lower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (P : ℝ) :
    (∑ p ∈ mrtPrimeBand P N, 1/(p:ℝ))+
      (∑ p ∈ mrtPrimeBand P N, characterTwist χ t p/((p:ℝ):ℂ)).re ≤
        squaredDistance liouville (characterTwist χ t) N := by
  rw [mrt_liouville_distance_sum,← mrt_prime_sum_real]
  apply sum_le_sum_of_subset_of_nonneg
  · rw [mrtPrimeBand,mrt_sievePrimesUpTo_nat]
    exact sdiff_subset
  · intro p _ _
    apply div_nonneg _ (Nat.cast_nonneg p)
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (characterTwist χ t p)).trans
      (characterTwist_norm_le_one χ t p))).1
    linarith
noncomputable def mrtLiouvillePrimeTail (X : ℕ) : Finset ℕ :=
  mrtPrimePowerTail (3/4) X
theorem mrt_liouville_prime_tail_mass :
    ∃ C : ℝ, 0≤ C ∧ ∀ X : ℕ, 1≤ Real.log (X:ℝ) →
      (1/4:ℝ)*Real.log (Real.log (X:ℝ))-C ≤
        ∑ p ∈ mrtLiouvillePrimeTail X, 1/(p:ℝ) := by
  obtain ⟨C,hC,hm⟩ := mrt_prime_power_tail_mass
  refine ⟨C,hC,?_⟩
  intro X hL
  simpa only [mrtLiouvillePrimeTail,show (1-(3/4:ℝ))=1/4 by norm_num] using
    hm (3/4) (by norm_num) (by norm_num) X hL
theorem mrt_liouville_distance_from_prime_tail (K : ℝ)
    (htail : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0< q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤ X →
        -K ≤ (∑ p ∈ mrtLiouvillePrimeTail X,
          characterTwist χ t p/((p:ℝ):ℂ)).re) :
    ∃ K' : ℝ, 0≤ K' ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0< q →
      (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤ X →
        (1/10:ℝ)*Real.log (Real.log (X:ℝ))-K' ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C,hC,hm⟩ := mrt_liouville_prime_tail_mass
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C+|K|,by positivity,?_⟩
  filter_upwards [htail,hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with X ht hL
  intro q hq hqX χ t htx
  have hb := mrt_liouville_distance_band_lower χ t X
    (Real.exp ((Real.log (X:ℝ))^(3/4:ℝ)))
  change (∑ p ∈ mrtLiouvillePrimeTail X, 1/(p:ℝ))+
    (∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p/((p:ℝ):ℂ)).re ≤ _ at hb
  have hp := ht q hq hqX χ t htx
  have hh := hm X hL
  have hLL : 0≤ Real.log (Real.log (X:ℝ)) := Real.log_nonneg hL
  linarith [le_abs_self K]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped ComplexConjugate Classical
lemma mrt_local_euler_log_error {z : ℂ} (hz : ‖z‖≤1/2) :
    |Real.log ‖(1-z)⁻¹‖-z.re| ≤ ‖z‖^2 := by
  have hz1 : ‖z‖<1 := by linarith
  have hi : (1-‖z‖)⁻¹≤2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0<1-‖z‖)).mpr
    linarith
  have hr : ‖Complex.log (1-z)⁻¹-z‖≤‖z‖^2 := by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖^2*2/2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hh := (Complex.abs_re_le_norm (Complex.log (1-z)⁻¹-z)).trans hr
  simpa only [Complex.sub_re,Complex.log_re] using hh
noncomputable def mrtCharacterPrimeEuler {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (S : Finset ℕ) : ℂ :=
  ∏ p ∈ S, (1-characterTwist χ t p/(p:ℂ))⁻¹
theorem mrt_character_euler_log_error {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (S : Finset ℕ) (hS : S⊆primesUpTo N) :
    |Real.log ‖mrtCharacterPrimeEuler χ t S‖-
      (∑ p ∈ S, characterTwist χ t p/(p:ℂ)).re| ≤ 2 := by
  let z := fun p : ℕ => characterTwist χ t p/(p:ℂ)
  have hz (p : ℕ) (hp : p∈S) : ‖z p‖≤1/(p:ℝ) := by
    dsimp only [z]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p) (Nat.cast_nonneg p)
  have hhalf (p : ℕ) (hp : p∈S) : ‖z p‖≤1/2 := by
    have hp2 : (2:ℝ)≤ p := by exact_mod_cast (mem_filter.mp (hS hp)).2.two_le
    exact (hz p hp).trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hne (p : ℕ) (hp : p∈S) : 1-z p≠0 := by
    intro he
    have he' : z p=1 := (sub_eq_zero.mp he).symm
    have hh := hhalf p hp
    rw [he',norm_one] at hh
    norm_num at hh
  have hlog : Real.log ‖mrtCharacterPrimeEuler χ t S‖ =
      ∑ p ∈ S, Real.log ‖(1-z p)⁻¹‖ := by
    unfold mrtCharacterPrimeEuler
    rw [norm_prod]
    exact Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (inv_ne_zero (hne p hp)))
  have hsq : (∑ p ∈ S, ‖z p‖^2) ≤ 2 := by
    calc
      _ ≤ ∑ p ∈ S, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        calc
          _ ≤ (1/(p:ℝ))^2 := pow_le_pow_left₀ (norm_nonneg _) (hz p hp) 2
          _ = _ := by rw [div_pow,one_pow]
      _ ≤ ∑ p ∈ primesUpTo N, 1/(p:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
      _ ≤ 2 := mrt_prime_inverse_square_sum N
  rw [hlog,Complex.re_sum]
  change |(∑ p ∈ S, Real.log ‖(1-z p)⁻¹‖)-(∑ p ∈ S, (z p).re)|≤2
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun p hp => mrt_local_euler_log_error (hhalf p hp))).trans hsq)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszMertensConstant : ℝ := Real.log 4 + 4
lemma halaszMertensConstant_nonneg : 0 ≤ halaszMertensConstant := by
  unfold halaszMertensConstant
  positivity
lemma halasz_prime_prefix_mass {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      halaszMertensConstant := by
  rw [sievePrimesUpTo_eq_Ioc]
  exact Erdos970.Mertens.sum_log_prime_div_eq_log hx
lemma halasz_prime_band_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (mrt_sievePrimesUpTo_mono hPQ)
lemma halasz_prime_band_mertens {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * halaszMertensConstant := by
  rw [halasz_prime_band_mass hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [halasz_prime_prefix_mass hP, halasz_prime_prefix_mass (hP.trans hPQ)])
lemma halasz_prime_prefix_mass_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_prefix_mass hx)).2]
lemma halasz_prime_band_mass_le {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_band_mertens hP hPQ)).2]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
lemma mrt_log_lipschitz_half {a b : ℝ} (ha : 1/2≤ a) (hb : 1/2≤ b) :
    |Real.log a-Real.log b|≤2*|a-b| := by
  have ha0 : 0< a := by linarith
  have hb0 : 0< b := by linarith
  have upper {x y : ℝ} (hx : 0< x) (hy : 1/2≤ y) :
      Real.log x-Real.log y≤2*|x-y| := by
    have hy0 : 0< y := by linarith
    calc
      _ = Real.log (x/y) := (Real.log_div (ne_of_gt hx) (ne_of_gt hy0)).symm
      _ ≤ x/y-1 := Real.log_le_sub_one_of_pos (div_pos hx hy0)
      _ = (x-y)/y := by field_simp
      _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hy0)
      _ ≤ 2*|x-y| := (div_le_iff₀ hy0).mpr (by nlinarith [abs_nonneg (x-y)])
  apply abs_le.mpr
  constructor
  · have hh := upper hb0 ha
    rw [abs_sub_comm b a] at hh
    linarith
  · exact upper ha0 hb
lemma mrt_local_euler_log_lipschitz {z w : ℂ}
    (hz : ‖z‖≤1/2) (hw : ‖w‖≤1/2) :
    |Real.log ‖(1-z)⁻¹‖-Real.log ‖(1-w)⁻¹‖|≤2*‖z-w‖ := by
  have hza : 1/2≤‖(1:ℂ)-z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at hh
    linarith
  have hwa : 1/2≤‖(1:ℂ)-w‖ := by
    have hh := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at hh
    linarith
  have hn : |‖(1:ℂ)-z‖-‖(1:ℂ)-w‖|≤‖z-w‖ := by
    have hh := abs_norm_sub_norm_le ((1:ℂ)-z) ((1:ℂ)-w)
    rw [show (1-z)-(1-w)=w-z by ring, norm_sub_rev w z] at hh
    exact hh
  calc
    _ = |Real.log ‖(1:ℂ)-z‖-Real.log ‖(1:ℂ)-w‖| := by
      rw [norm_inv,norm_inv,Real.log_inv,Real.log_inv,neg_sub_neg,abs_sub_comm]
    _ ≤ 2*|‖(1:ℂ)-z‖-‖(1:ℂ)-w‖| := mrt_log_lipschitz_half hza hwa
    _ ≤ 2*‖z-w‖ := mul_le_mul_of_nonneg_left hn (by norm_num)
noncomputable def mrtCharacterShiftedEuler {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t δ : ℝ) (S : Finset ℕ) : ℂ :=
  ∏ p ∈ S, (1-(characterTwist χ t p/(p:ℂ))*
    (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹
lemma mrt_character_euler_shift_local {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0≤δ) {p : ℕ} (hp : p.Prime) :
    |Real.log ‖(1-characterTwist χ t p/(p:ℂ))⁻¹‖-
      Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹‖| ≤
          2*δ*(Real.log (p:ℝ)/(p:ℝ)) := by
  let z : ℂ := characterTwist χ t p/(p:ℂ)
  let r : ℝ := Real.exp (-δ*Real.log (p:ℝ))
  have hp0 : (0:ℝ)< p := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ)≤ p := by exact_mod_cast hp.two_le
  have hl : 0≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
  have hr0 : 0≤ r := (Real.exp_pos _).le
  have hr1 : r≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr : 1-r≤δ*Real.log (p:ℝ) := by
    have hh := Real.add_one_le_exp (-δ*Real.log (p:ℝ))
    dsimp only [r]
    linarith
  have hz : ‖z‖≤1/(p:ℝ) := by
    dsimp only [z]
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p) hp0.le
  have hz2 : ‖z‖≤1/2 := hz.trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hzr : ‖z*(r:ℂ)‖≤1/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right (norm_nonneg z) hr1).trans hz2
  have hd : ‖z-z*(r:ℂ)‖≤δ*(Real.log (p:ℝ)/(p:ℝ)) := by
    calc
      _ = ‖z‖*(1-r) := by
        rw [show z-z*(r:ℂ)=z*(1-(r:ℂ)) by ring, norm_mul,
          ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr1)]
      _ ≤ (1/(p:ℝ))*(δ*Real.log (p:ℝ)) :=
        mul_le_mul hz hr (sub_nonneg.mpr hr1) (by positivity)
      _ = _ := by ring
  exact (mrt_local_euler_log_lipschitz hz2 hzr).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2))
theorem mrt_character_euler_shift_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0≤δ) (X : ℕ) (S : Finset ℕ)
    (hS : S⊆primesUpTo X) :
    |Real.log ‖mrtCharacterPrimeEuler χ t S‖-
      Real.log ‖mrtCharacterShiftedEuler χ t δ S‖| ≤
        2*δ*(∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ)) := by
  have hp (p : ℕ) (hh : p∈S) : p.Prime := (mem_filter.mp (hS hh)).2
  have hz (p : ℕ) (hh : p∈S) : ‖characterTwist χ t p/(p:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_natCast]
    have h2 : (2:ℝ)≤ p := by exact_mod_cast (hp p hh).two_le
    exact (div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p)
      (Nat.cast_nonneg p)).trans (one_div_le_one_div_of_le (by norm_num) h2)
  have hr (p : ℕ) (hh : p∈S) :
      0≤ Real.exp (-δ*Real.log (p:ℝ)) ∧ Real.exp (-δ*Real.log (p:ℝ))≤1 := by
    refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
    have h1 : (1:ℝ)≤ p := by exact_mod_cast (hp p hh).one_le
    nlinarith [Real.log_nonneg h1]
  have hne {z : ℂ} (hh : ‖z‖≤1/2) : 1-z≠0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    rw [he',norm_one] at hh
    norm_num at hh
  have hns (p : ℕ) (hh : p∈S) :
      1-(characterTwist χ t p/(p:ℂ))*(Real.exp (-δ*Real.log (p:ℝ)):ℂ)≠0 := by
    apply hne
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr p hh).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr p hh).2).trans (hz p hh)
  have hlog1 : Real.log ‖mrtCharacterPrimeEuler χ t S‖ =
      ∑ p ∈ S, Real.log ‖(1-characterTwist χ t p/(p:ℂ))⁻¹‖ := by
    rw [mrtCharacterPrimeEuler,norm_prod]
    exact Real.log_prod (fun p hh => norm_ne_zero_iff.mpr (inv_ne_zero (hne (hz p hh))))
  have hlog2 : Real.log ‖mrtCharacterShiftedEuler χ t δ S‖ =
      ∑ p ∈ S, Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-δ*Real.log (p:ℝ)):ℂ))⁻¹‖ := by
    rw [mrtCharacterShiftedEuler,norm_prod]
    exact Real.log_prod (fun p hh => norm_ne_zero_iff.mpr (inv_ne_zero (hns p hh)))
  rw [hlog1,hlog2,← sum_sub_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun p hh => mrt_character_euler_shift_local χ t hδ (hp p hh)))
theorem mrt_character_euler_logarithmic_shift {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {X : ℕ}
    (hX : 1≤ Real.log (X:ℝ)) (S : Finset ℕ) (hS : S⊆primesUpTo X) :
    |Real.log ‖mrtCharacterPrimeEuler χ t S‖-
      Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) S‖| ≤
        2+2*halaszMertensConstant := by
  have hl0 : 0< Real.log (X:ℝ) := by linarith
  have hX1 : (1:ℝ)≤ X := by
    by_contra hh
    have hh' : (X:ℝ)<1 := lt_of_not_ge hh
    have hnatlt : X<1 := by exact_mod_cast hh'
    have hnat : X=0 := by omega
    norm_num [hnat] at hX
  have hs : (∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ))≤
      Real.log (X:ℝ)+halaszMertensConstant := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hS ?_)
    · simpa only [mrt_sievePrimesUpTo_nat] using halasz_prime_prefix_mass_le hX1
    · intro p hp _
      have hp1 : (1:ℝ)≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
      exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)
  calc
    _ ≤ 2*(1/Real.log (X:ℝ))*(∑ p ∈ S, Real.log (p:ℝ)/(p:ℝ)) :=
      mrt_character_euler_shift_bound χ t (by positivity) X S hS
    _ ≤ 2*(1/Real.log (X:ℝ))*(Real.log (X:ℝ)+halaszMertensConstant) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2+2*halaszMertensConstant/Real.log (X:ℝ) := by
      field_simp [ne_of_gt hl0]
    _ ≤ 2+2*halaszMertensConstant := by
      have hh := div_le_self
        (mul_nonneg (by norm_num : (0:ℝ)≤2) halaszMertensConstant_nonneg) hX
      linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
lemma mrt_character_shifted_factor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t eps : ℝ) {p : ℕ} (hp : p≠0) :
    χ p*(p:ℂ)^(-(1+(eps:ℂ)-(t:ℂ)*Complex.I)) =
      (characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ) := by
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp
  have he : -(1+(eps:ℂ)-(t:ℂ)*Complex.I) =
      -1+(-(eps:ℂ)+(t:ℂ)*Complex.I) := by ring
  rw [he,Complex.cpow_add _ _ hpC,Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hpC,← Complex.natCast_log]
  have hs : (Real.log (p:ℝ):ℂ)*(-(eps:ℂ)+(t:ℂ)*Complex.I) =
      (-eps*Real.log (p:ℝ):ℝ)+((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [hs,Complex.exp_add,← Complex.ofReal_exp]
  unfold characterTwist
  ring
theorem mrt_character_shifted_euler_limit {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {eps : ℝ} (heps : 0< eps) :
    Tendsto (fun N : ℕ => mrtCharacterShiftedEuler χ t eps (primesUpTo N)) atTop
      (nhds (LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(eps:ℂ)-(t:ℂ)*Complex.I))) := by
  have hs : 1<(1+(eps:ℂ)-(t:ℂ)*Complex.I).re := by
    simpa using heps
  have hh := χ.LSeries_eulerProduct hs
  have hN : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_add_atTop_nat 1
  convert! hh.comp hN using 1
  funext N
  change (∏ p ∈ primesUpTo N,
    (1-(characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹) = _
  change _ = ∏ p ∈ primesUpTo N,
    (1-χ p*(p:ℂ)^(-(1+(eps:ℂ)-(t:ℂ)*Complex.I)))⁻¹
  apply prod_congr rfl
  intro p hp
  rw [mrt_character_shifted_factor χ t eps (mem_filter.mp hp).2.ne_zero]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma mrt_finite_exp_sum (S : Finset ℕ) :
    (∑ k ∈ S, Real.exp (-(k:ℝ)))≤2 := by
  let r : ℝ := Real.exp (-1)
  have hr0 : 0≤ r := (Real.exp_pos _).le
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr2 : r≤1/2 := by
    dsimp only [r]
    rw [Real.exp_neg,inv_eq_one_div]
    exact (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.add_one_le_exp 1])
  have he (k : ℕ) : Real.exp (-(k:ℝ))=r^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  calc
    _ ≤ ∑' k : ℕ, r^k :=
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum S (by intros; positivity)
    _ = (1-r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ 2 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ (by linarith : 0<1-r)).mpr (by linarith)
theorem mrt_character_prime_tail_bound {X : ℕ} (hX : 1≤ Real.log (X:ℝ))
    (S : Finset ℕ) (hS : ∀ p∈S, p.Prime ∧ X< p) :
    (∑ p ∈ S, Real.exp (-Real.log (p:ℝ)/Real.log (X:ℝ))/(p:ℝ)) ≤
      4+4*halaszMertensConstant := by
  let L : ℝ := Real.log (X:ℝ)
  let bin : ℕ → ℕ := fun p => ⌊Real.log (p:ℝ)/L⌋₊
  let K := S.image bin
  have hL : 1≤ L := hX
  have hL0 : 0< L := by linarith
  have hC : 0≤ halaszMertensConstant := halaszMertensConstant_nonneg
  have hpdata (p : ℕ) (hp : p∈S) :
      0<(p:ℝ) ∧ L< Real.log (p:ℝ) ∧
      (bin p:ℝ)*L≤ Real.log (p:ℝ) ∧
      Real.log (p:ℝ)<((bin p:ℝ)+1)*L ∧ 1≤ bin p := by
    have hp0 : (0:ℝ)< p := by exact_mod_cast (hS p hp).1.pos
    have hXp : (X:ℝ)< p := by exact_mod_cast (hS p hp).2
    have hX0 : (0:ℝ)< X := by
      by_contra hh
      have hx : X=0 := by exact_mod_cast (le_antisymm (le_of_not_gt hh) (Nat.cast_nonneg X))
      norm_num [hx] at hX
    have hlog : L< Real.log (p:ℝ) := Real.strictMonoOn_log hX0 hp0 hXp
    have hratio : 1< Real.log (p:ℝ)/L := (lt_div_iff₀ hL0).mpr (by simpa using hlog)
    have hlo := Nat.floor_le (show 0≤ Real.log (p:ℝ)/L by linarith)
    have hhi := Nat.lt_floor_add_one (Real.log (p:ℝ)/L)
    refine ⟨hp0,hlog,?_,?_,?_⟩
    · exact (le_div_iff₀ hL0).mp hlo
    · exact (div_lt_iff₀ hL0).mp hhi
    · exact (Nat.one_le_floor_iff _).mpr hratio.le
  have hbin (k : ℕ) (hk : k∈K) :
      (∑ p ∈ S.filter (fun p => bin p=k), Real.log (p:ℝ)/(p:ℝ))≤
        2*L+2*halaszMertensConstant := by
    obtain ⟨p,hp,hpk⟩ := mem_image.mp hk
    have hk1 : (1:ℝ)≤ k := by exact_mod_cast (hpk ▸ (hpdata p hp).2.2.2.2)
    have ha : 1≤ Real.exp (((k:ℝ)-1)*L) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hL0.le)
    have hab : Real.exp (((k:ℝ)-1)*L)≤ Real.exp (((k:ℝ)+1)*L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsub : S.filter (fun p => bin p=k) ⊆
        mrtPrimeBand (Real.exp (((k:ℝ)-1)*L)) (Real.exp (((k:ℝ)+1)*L)) := by
      intro p hp
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      obtain ⟨hp0,_,hlo,hhi,_⟩ := hpdata p hp
      rw [hpk] at hlo hhi
      have hlow : Real.exp (((k:ℝ)-1)*L)<(p:ℝ) := by
        rw [← Real.exp_log hp0]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have hupp : (p:ℝ)≤ Real.exp (((k:ℝ)+1)*L) := by
        rw [← Real.exp_log hp0]
        exact Real.exp_le_exp.mpr hhi.le
      apply mem_sdiff.mpr
      constructor
      · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hupp),
          (hS p hp).1⟩
      · intro hh
        have hh' := (Nat.le_floor_iff (Real.exp_pos _).le).mp
          (mem_Iic.mp (mem_filter.mp hh).1)
        linarith
    calc
      _ ≤ ∑ p ∈ mrtPrimeBand (Real.exp (((k:ℝ)-1)*L))
          (Real.exp (((k:ℝ)+1)*L)), Real.log (p:ℝ)/(p:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by
          intro p hp _
          have hp1 : (1:ℝ)≤ p := by exact_mod_cast (mrtPrimeBand_prime hp).one_le
          exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p))
      _ ≤ _ := by
        have hh := halasz_prime_band_mass_le ha hab
        rw [Real.log_exp,Real.log_exp] at hh
        nlinarith
  have hterm (p : ℕ) (hp : p∈S) :
      Real.exp (-Real.log (p:ℝ)/L)/(p:ℝ)≤
        (Real.exp (-(bin p:ℝ))/L)*(Real.log (p:ℝ)/(p:ℝ)) := by
    obtain ⟨hp0,hlog,hlo,_,_⟩ := hpdata p hp
    have he : Real.exp (-Real.log (p:ℝ)/L)≤ Real.exp (-(bin p:ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact (div_le_iff₀ hL0).mpr (by nlinarith)
    have hr : 1≤ Real.log (p:ℝ)/L :=
      (le_div_iff₀ hL0).mpr (by simpa only [one_mul] using hlog.le)
    calc
      _ ≤ Real.exp (-(bin p:ℝ))/(p:ℝ) := div_le_div_of_nonneg_right he hp0.le
      _ ≤ (Real.exp (-(bin p:ℝ))/(p:ℝ))*(Real.log (p:ℝ)/L) :=
        le_mul_of_one_le_right (by positivity) hr
      _ = _ := by ring
  have hmap : ∀p∈S,bin p∈K := fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
  calc
    _ ≤ ∑ p ∈ S, (Real.exp (-(bin p:ℝ))/L)*(Real.log (p:ℝ)/(p:ℝ)) :=
      sum_le_sum hterm
    _ = ∑ k ∈ K, (Real.exp (-(k:ℝ))/L)*
        ∑ p ∈ S.filter (fun p => bin p=k), Real.log (p:ℝ)/(p:ℝ) := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ ∑ k ∈ K, (Real.exp (-(k:ℝ))/L)*(2*L+2*halaszMertensConstant) :=
      sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hbin k hk) (by positivity))
    _ = ((2*L+2*halaszMertensConstant)/L)*∑ k ∈ K, Real.exp (-(k:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ ((2*L+2*halaszMertensConstant)/L)*2 :=
      mul_le_mul_of_nonneg_left (mrt_finite_exp_sum K) (by positivity)
    _ ≤ 4+4*halaszMertensConstant := by
      have hh : 2*L+2*halaszMertensConstant≤
          (2+2*halaszMertensConstant)*L := by
        nlinarith [halaszMertensConstant_nonneg]
      have hd := (div_le_iff₀ hL0).mpr hh
      nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
lemma mrt_character_shifted_norm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤ eps) {p : ℕ} (hp : p.Prime) :
    ‖(characterTwist χ t p/(p:ℂ))*(Real.exp (-eps*Real.log (p:ℝ)):ℂ)‖≤1/2 := by
  have hp2 : (2:ℝ)≤ p := by exact_mod_cast hp.two_le
  have hn : ‖characterTwist χ t p/(p:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p)
      (Nat.cast_nonneg p)).trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have he : Real.exp (-eps*Real.log (p:ℝ))≤1 := by
    apply Real.exp_le_one_iff.mpr
    have hl := Real.log_nonneg (show (1:ℝ)≤ p by linarith)
    nlinarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hn
lemma mrt_character_shifted_log_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤ eps) (S : Finset ℕ) (hS : ∀p∈S,p.Prime) :
    Real.log ‖mrtCharacterShiftedEuler χ t eps S‖ =
      ∑ p ∈ S, Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹‖ := by
  rw [mrtCharacterShiftedEuler,norm_prod]
  apply Real.log_prod
  intro p hp
  apply norm_ne_zero_iff.mpr
  apply inv_ne_zero
  intro he
  have hz := mrt_character_shifted_norm χ t heps (hS p hp)
  rw [show (characterTwist χ t p/(p:ℂ))*
    (Real.exp (-eps*Real.log (p:ℝ)):ℂ)=1 from (sub_eq_zero.mp he).symm,norm_one] at hz
  norm_num at hz
lemma mrt_character_shifted_log_local {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {eps : ℝ} (heps : 0≤ eps) {p : ℕ} (hp : p.Prime) :
    |Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
      (Real.exp (-eps*Real.log (p:ℝ)):ℂ))⁻¹‖| ≤
        2*Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ) := by
  have hh := mrt_local_euler_log_lipschitz (mrt_character_shifted_norm χ t heps hp)
    (show ‖(0:ℂ)‖≤1/2 by norm_num)
  simp only [sub_zero,inv_one,norm_one,Real.log_one] at hh
  have hb : ‖characterTwist χ t p/(p:ℂ)‖≤1/(p:ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (characterTwist_norm_le_one χ t p) (Nat.cast_nonneg p)
  have hn : ‖(characterTwist χ t p/(p:ℂ))*
      (Real.exp (-eps*Real.log (p:ℝ)):ℂ)‖≤
      Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    convert! mul_le_mul_of_nonneg_right hb (Real.exp_pos (-eps*Real.log (p:ℝ))).le using 1
    ring
  apply hh.trans
  calc
    _ ≤ 2*(Real.exp (-eps*Real.log (p:ℝ))/(p:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by norm_num)
    _ = _ := by ring
lemma mrt_character_shifted_finite_tail {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X Y : ℕ} (hX : 1≤ Real.log (X:ℝ)) (hXY : X≤ Y) :
    |Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo Y)‖-
      Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖| ≤
        8+8*halaszMertensConstant := by
  have heps : 0≤1/Real.log (X:ℝ) := by positivity
  have hsub : primesUpTo X⊆primesUpTo Y := by
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (by omega)),hprime⟩
  let S := primesUpTo Y \ primesUpTo X
  have hS : ∀p∈S,p.Prime ∧ X< p := by
    intro p hp
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hp
    have hprime := (mem_filter.mp hy).2
    refine ⟨hprime,?_⟩
    by_contra hh
    exact hx (mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩)
  rw [mrt_character_shifted_log_sum χ t heps (primesUpTo Y) (fun p hp => (mem_filter.mp hp).2),
    mrt_character_shifted_log_sum χ t heps (primesUpTo X) (fun p hp => (mem_filter.mp hp).2),
    ← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ p ∈ S, |Real.log ‖(1-(characterTwist χ t p/(p:ℂ))*
        (Real.exp (-(1/Real.log (X:ℝ))*Real.log (p:ℝ)):ℂ))⁻¹‖| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 2*Real.exp (-(1/Real.log (X:ℝ))*Real.log (p:ℝ))/(p:ℝ) :=
      sum_le_sum (fun p hp => mrt_character_shifted_log_local χ t heps (hS p hp).1)
    _ = 2*∑ p ∈ S, Real.exp (-Real.log (p:ℝ)/Real.log (X:ℝ))/(p:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [show -(1/Real.log (X:ℝ))*Real.log (p:ℝ)=
        -Real.log (p:ℝ)/Real.log (X:ℝ) by ring]
      ring
    _ ≤ 8+8*halaszMertensConstant := by
      have hh := mrt_character_prime_tail_bound hX S hS
      nlinarith
theorem mrt_character_LSeries_truncation {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 1≤ Real.log (X:ℝ)) :
    |Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖| ≤
        8+8*halaszMertensConstant := by
  have heps : 0<1/Real.log (X:ℝ) := by positivity
  have hs : 1<(1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I).re := by
    simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
    linarith
  have hn := χ.LSeries_ne_zero_of_one_lt_re hs
  have ht := mrt_character_shifted_euler_limit χ t heps
  have hlog := (Real.continuousAt_log (norm_ne_zero_iff.mpr hn)).tendsto.comp ht.norm
  apply le_of_tendsto ((hlog.sub tendsto_const_nhds).abs)
  filter_upwards [eventually_ge_atTop X] with Y hXY
  exact mrt_character_shifted_finite_tail χ t hX hXY
theorem mrt_character_euler_LSeries_comparison {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {X : ℕ} (hX : 1≤ Real.log (X:ℝ)) :
    |Real.log ‖mrtCharacterPrimeEuler χ t (primesUpTo X)‖-
      Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖| ≤
        10+10*halaszMertensConstant := by
  have hshift := mrt_character_euler_logarithmic_shift χ t hX (primesUpTo X) Subset.rfl
  have htail := mrt_character_LSeries_truncation χ t hX
  have hh := abs_sub_le (Real.log ‖mrtCharacterPrimeEuler χ t (primesUpTo X)‖)
    (Real.log ‖mrtCharacterShiftedEuler χ t (1/Real.log (X:ℝ)) (primesUpTo X)‖)
    (Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖)
  rw [abs_sub_comm] at htail
  linarith
theorem mrt_character_prime_tail_LSeries_ratio {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {Y X : ℕ}
    (hY : 1≤ Real.log (Y:ℝ)) (hX : 1≤ Real.log (X:ℝ)) (hYX : Y≤ X) :
    |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p/(p:ℂ)).re-
      (Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
        Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖)| ≤
        24+20*halaszMertensConstant := by
  have hsub : primesUpTo Y⊆primesUpTo X := by
    intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (by omega)),hprime⟩
  rw [sum_sdiff_eq_sub hsub,Complex.sub_re]
  have hEX := abs_le.mp (mrt_character_euler_log_error χ t X (primesUpTo X) Subset.rfl)
  have hEY := abs_le.mp (mrt_character_euler_log_error χ t Y (primesUpTo Y) Subset.rfl)
  have hLX := abs_le.mp (mrt_character_euler_LSeries_comparison χ t hX)
  have hLY := abs_le.mp (mrt_character_euler_LSeries_comparison χ t hY)
  apply abs_le.mpr
  constructor <;> linarith [hEX.1,hEX.2,hEY.1,hEY.2,hLX.1,hLX.2,hLY.1,hLY.2]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Set
open scoped Classical
lemma mrt_hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x≠0) :
    HasDerivAt (fun y => Real.log ‖f y‖) (f'/f x).re x := by
  have hre : HasDerivAt (fun y => (f y).re) f'.re x := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun y => (f y).im) f'.im x := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsq : HasDerivAt (fun y => Complex.normSq (f y))
      ((f'.re*(f x).re+(f x).re*f'.re)+(f'.im*(f x).im+(f x).im*f'.im)) x := by
    simpa only [Complex.normSq_apply, Pi.mul_apply, Pi.add_apply] using!
      (hre.mul hre).add (him.mul him)
  have hsq0 : Complex.normSq (f x)≠0 := by
    exact fun h => hne (Complex.normSq_eq_zero.mp h)
  have hh := (hsq.log hsq0).div_const 2
  have he : (fun y => Real.log (Complex.normSq (f y))/2) =
      (fun y => Real.log ‖f y‖) := by
    funext y
    rw [Complex.normSq_eq_norm_sq,Real.log_pow]
    ring
  rw [he] at hh
  convert! hh using 1
  rw [Complex.div_re]
  ring
lemma mrt_log_norm_sigma_bound {f f' : ℝ → ℂ} {a b K : ℝ}
    (hab : a≤ b) (hf : ∀x∈Icc a b,HasDerivAt f (f' x) x)
    (hne : ∀x∈Icc a b,f x≠0)
    (hbound : ∀x∈Ico a b,‖f' x/f x‖≤ K) :
    |Real.log ‖f b‖-Real.log ‖f a‖|≤ K*(b-a) := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x => Real.log ‖f x‖)
    (f' := fun x => (f' x/f x).re)
    (fun x hx => (mrt_hasDerivAt_log_norm (hf x hx) (hne x hx)).hasDerivWithinAt)
    (fun x hx => (by
      simpa only [Real.norm_eq_abs] using
        (Complex.abs_re_le_norm (f' x/f x)).trans (hbound x hx))) b (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs] using hh
lemma mrt_character_LSeries_real_deriv {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0< q) (t : ℝ) {σ : ℝ} (hσ : 1<σ) :
    HasDerivAt (fun x : ℝ => LSeries (fun n : ℕ ↦ (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ ↦ (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ := by
  have hs : 1<((σ:ℂ)-(t:ℂ)*Complex.I).re := by simpa using hσ
  have hconv : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (χ n : ℂ))<((σ:ℂ)-(t:ℂ)*Complex.I).re := by
    rw [χ.absicssaOfAbsConv_eq_one (Nat.ne_of_gt hq)]
    exact_mod_cast hs
  have hc := (LSeries_hasDerivAt hconv).differentiableAt.hasDerivAt
  have hh := hc.comp (σ:ℂ) ((hasDerivAt_id (σ:ℂ)).sub_const ((t:ℂ)*Complex.I))
  simpa only [mul_one, Function.comp_apply, id_eq] using! hh.comp_ofReal
theorem mrt_character_LSeries_sigma_ratio {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0< q) (t : ℝ) {Y X : ℕ} (hY : 1≤ Real.log (Y:ℝ)) (hYX : Y≤ X)
    {K : ℝ} (hK : 0≤ K)
    (hbound : ∀ σ ∈ Ico (1+1/Real.log (X:ℝ)) (1+1/Real.log (Y:ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ ↦ (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)‖≤ K*Real.log (Y:ℝ)) :
    |Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (X:ℝ):ℝ)-(t:ℂ)*Complex.I)‖-
      Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1+(1/Real.log (Y:ℝ):ℝ)-(t:ℂ)*Complex.I)‖|≤ K := by
  have hY0 : (0:ℝ)< Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hYXr : (Y:ℝ)≤ X := by exact_mod_cast hYX
  have hlog : Real.log (Y:ℝ)≤ Real.log (X:ℝ) := Real.log_le_log hY0 hYXr
  have hX : 1≤ Real.log (X:ℝ) := hY.trans hlog
  have hLY : 0< Real.log (Y:ℝ) := by linarith
  have hLX : 0< Real.log (X:ℝ) := by linarith
  let a := 1+1/Real.log (X:ℝ)
  let b := 1+1/Real.log (Y:ℝ)
  have hab : a≤ b := add_le_add_right (one_div_le_one_div_of_le hLY hlog) 1
  have ha : 1< a := by dsimp only [a]; linarith [one_div_pos.mpr hLX]
  have hf : ∀σ∈Icc a b,HasDerivAt
      (fun x : ℝ => LSeries (fun n : ℕ ↦ (χ n : ℂ)) ((x:ℂ)-(t:ℂ)*Complex.I))
      (deriv (LSeries (fun n : ℕ ↦ (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)) σ :=
    fun σ hσ => mrt_character_LSeries_real_deriv χ hq t (ha.trans_le hσ.1)
  have hne : ∀σ∈Icc a b,LSeries (fun n : ℕ ↦ (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)≠0 := by
    intro σ hσ
    apply χ.LSeries_ne_zero_of_one_lt_re
    simpa using ha.trans_le hσ.1
  have hbnd : ∀σ∈Ico a b,
      ‖deriv (LSeries (fun n : ℕ ↦ (χ n : ℂ))) ((σ:ℂ)-(t:ℂ)*Complex.I)/
        LSeries (fun n : ℕ ↦ (χ n : ℂ)) ((σ:ℂ)-(t:ℂ)*Complex.I)‖≤ K*Real.log (Y:ℝ) := by
    intro σ hσ
    exact hbound σ hσ
  have hh := mrt_log_norm_sigma_bound hab hf hne hbnd
  have hwidth : b-a≤1/Real.log (Y:ℝ) := by
    dsimp only [a,b]
    linarith [one_div_pos.mpr hLX]
  have hcost : (K*Real.log (Y:ℝ))*(b-a)≤ K := by
    calc
      _ ≤ (K*Real.log (Y:ℝ))*(1/Real.log (Y:ℝ)) :=
        mul_le_mul_of_nonneg_left hwidth (mul_nonneg hK hLY.le)
      _ = K := by field_simp
  have hh' := hh.trans hcost
  rw [abs_sub_comm] at hh'
  simpa only [a,b,Complex.ofReal_add,Complex.ofReal_one] using hh'
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter Asymptotics MeasureTheory
open scoped Classical Topology
lemma mrt_character_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (k n : ℕ) :
    χ ((q*k+n:ℕ):ZMod q)=χ (n:ZMod q) := by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
lemma mrt_character_period_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (∑ n∈range q,χ (n:ZMod q))=0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    calc
      _ = ∑ n : Fin (q+1),χ (n.val:ZMod (q+1)) :=
        (Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n:ZMod (q+1))) (q+1)).symm
      _ = ∑ n : ZMod (q+1),χ n := by
        apply sum_congr rfl
        intro n _
        exact congrArg χ (ZMod.natCast_zmod_val (n := q+1) n)
      _ = 0 := hs
lemma mrt_character_full_periods {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (k : ℕ) :
    (∑ n∈range (q*k),χ (n:ZMod q))=0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    simp_rw [mrt_character_shift]
    exact mrt_character_period_sum χ hχ
lemma mrt_character_prefix_remainder {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    (∑ n∈range N,χ (n:ZMod q))=∑ n∈range (N%q),χ (n:ZMod q) := by
  have hN : N=q*(N/q)+N%q := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm
  conv_lhs => rw [hN,sum_range_add,mrt_character_full_periods χ hχ,zero_add]
  exact sum_congr rfl (fun n _ => mrt_character_shift χ (N/q) n)
theorem mrt_character_prefix_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    ‖∑ n∈range N,χ (n:ZMod q)‖≤(q:ℝ) := by
  rw [mrt_character_prefix_remainder χ hχ]
  calc
    _ ≤ ∑ n∈range (N%q),‖χ (n:ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range (N%q),(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = (N%q:ℕ) := by simp
    _ ≤ (q:ℝ) := by exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le
lemma mrt_character_Icc_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    (∑ n∈Icc 1 N,χ (n:ZMod q))=∑ n∈range (N+1),χ (n:ZMod q) := by
  have hq : q≠1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n=(1:ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N=Ioc 0 N := by ext n; simp; omega
  rw [hset,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),Nat.cast_zero,
    MulChar.map_zero χ,zero_add]
theorem mrt_character_Icc_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) (N : ℕ) :
    ‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤(q:ℝ) := by
  rw [mrt_character_Icc_eq χ hχ]
  exact mrt_character_prefix_norm χ hχ (N+1)
lemma mrt_character_sum_bigO {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    (fun N : ℕ => ∑ n∈Icc 1 N,χ (n:ZMod q)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^(0:ℝ)) := by
  refine isBigO_iff.mpr ⟨(q:ℝ),Eventually.of_forall (fun N => ?_)⟩
  simpa only [Real.rpow_zero,norm_one,mul_one] using mrt_character_Icc_norm χ hχ N
theorem mrt_character_LFunction_Abel {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ≠1) {s : ℂ} (hs : 1< s.re) :
    DirichletCharacter.LFunction χ s =
      s*∫ t in Set.Ioi (1:ℝ),
        (∑ n∈Icc 1 ⌊t⌋₊,χ (n:ZMod q))*(t:ℂ)^(-(s+1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n:ZMod q)) (by norm_num : (0:ℝ)≤0)
    (by linarith : (0:ℝ)< s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (mrt_character_sum_bigO χ hχ)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtCharacterSummatory (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod q)
noncomputable def mrtCharacterAbelKernel (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  mrtCharacterSummatory χ t * (t : ℂ) ^ (-(s + 1))
noncomputable def mrtCharacterAbelIntegral (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), mrtCharacterAbelKernel χ s t
omit [NeZero q] in
lemma mrtCharacterSummatory_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (mrtCharacterSummatory χ) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod q))).comp
    Nat.measurable_floor
lemma mrtCharacterSummatory_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖mrtCharacterSummatory χ t‖ ≤ (q : ℝ) :=
  mrt_character_Icc_norm χ hχ ⌊t⌋₊
lemma mrtCharacterAbelKernel_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖mrtCharacterAbelKernel χ s t‖ ≤ (q : ℝ) * t ^ (-(s.re + 1)) := by
  rw [mrtCharacterAbelKernel, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (mrtCharacterSummatory_norm χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
lemma mrtCharacterAbelKernel_integral_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), mrtCharacterAbelKernel χ s t‖ ≤ (q : ℝ) / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (q : ℝ))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mrtCharacterAbelKernel_norm_le χ hχ s ht
    _ = (q : ℝ) / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring
theorem mrtCharacterAbelIntegral_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖mrtCharacterAbelIntegral χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [mrtCharacterAbelIntegral, norm_mul]
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / s.re) :=
      mul_le_mul_of_nonneg_left (mrtCharacterAbelKernel_integral_norm χ hχ hs) (norm_nonneg s)
    _ = _ := by ring
theorem mrtCharacterAbelIntegral_eq_LFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    mrtCharacterAbelIntegral χ s = DirichletCharacter.LFunction χ s :=
  (mrt_character_LFunction_Abel χ hχ hs).symm
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtCharacterAbelInput (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (mrtCharacterSummatory χ)
omit [NeZero q] in
lemma mrtCharacterAbelInput_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (mrtCharacterAbelInput χ) :=
  (mrtCharacterSummatory_measurable χ).indicator measurableSet_Ioi
lemma mrtCharacterAbelInput_norm (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖mrtCharacterAbelInput χ t‖ ≤ (q : ℝ) := by
  by_cases ht : 1 < t
  · simpa only [mrtCharacterAbelInput, Set.mem_Ioi, Set.indicator_apply, if_pos ht] using
      mrtCharacterSummatory_norm χ hχ t
  · simp only [mrtCharacterAbelInput, Set.mem_Ioi, Set.indicator_apply, if_neg ht, norm_zero]
    exact Nat.cast_nonneg q
lemma mrtCharacterAbelInput_locallyIntegrable (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (mrtCharacterAbelInput χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (q : ℝ)).mono
    (mrtCharacterAbelInput_measurable χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using mrtCharacterAbelInput_norm χ hχ t
lemma mrtCharacterAbelInput_bigO_atTop (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    mrtCharacterAbelInput χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound (q : ℝ) (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using mrtCharacterAbelInput_norm χ hχ t
omit [NeZero q] in
lemma mrtCharacterAbelInput_bigO_zero (χ : DirichletCharacter ℂ q) (b : ℝ) :
    mrtCharacterAbelInput χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [mrtCharacterAbelInput, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]
omit [NeZero q] in
lemma mrtCharacterAbelIntegral_eq_mellin (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mrtCharacterAbelIntegral χ s = s * mellin (mrtCharacterAbelInput χ) (-s) := by
  unfold mrtCharacterAbelIntegral mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • mrtCharacterAbelInput χ t) =
      (Set.Ioi (1 : ℝ)).indicator (mrtCharacterAbelKernel χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [mrtCharacterAbelInput, Set.indicator_apply, Set.mem_Ioi, if_pos ht,
        smul_eq_mul, mrtCharacterAbelKernel]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [mrtCharacterAbelInput, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]
theorem mrtCharacterAbelIntegral_differentiableAt (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mrtCharacterAbelIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (mrtCharacterAbelInput χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (mrtCharacterAbelInput_locallyIntegrable χ hχ) (mrtCharacterAbelInput_bigO_atTop χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact mrtCharacterAbelInput_bigO_zero χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : mrtCharacterAbelIntegral χ = fun z => z * mellin (mrtCharacterAbelInput χ) (-z) :=
    funext (mrtCharacterAbelIntegral_eq_mellin χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)
theorem mrtCharacterAbelIntegral_eq_LFunction_of_pos (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    mrtCharacterAbelIntegral χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (mrtCharacterAbelIntegral χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (mrtCharacterAbelIntegral_differentiableAt χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] mrtCharacterAbelIntegral χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact (mrtCharacterAbelIntegral_eq_LFunction χ hχ hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm
theorem mrt_character_LFunction_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [← mrtCharacterAbelIntegral_eq_LFunction_of_pos χ hχ hs]
  exact mrtCharacterAbelIntegral_norm χ hχ hs
theorem mrt_character_LFunction_norm_halfPlane (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (2 * q : ℝ) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  calc
    _ ≤ (q : ℝ) * ‖s‖ / s.re := mrt_character_LFunction_norm_le χ hχ hs0
    _ ≤ (q : ℝ) * ‖s‖ / (1/2) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s))
        (by norm_num) hs
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
noncomputable def mrtCharacterInverseConstant : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖
lemma mrtCharacterInverseConstant_pos : 0 < mrtCharacterInverseConstant := by
  unfold mrtCharacterInverseConstant
  have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith
omit [NeZero q] in
lemma mrtCharacter_twisted_moebius_norm (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
omit [NeZero q] in
lemma mrtCharacter_inverse_series_norm_le (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s‖ ≤
      mrtCharacterInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ)
  have hbase : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hbase
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs with hn
      · rfl
      · exact div_le_div_of_nonneg_right (mrtCharacter_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
    _ ≤ mrtCharacterInverseConstant := by unfold mrtCharacterInverseConstant; linarith
theorem mrtCharacter_LFunction_inv_norm (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ mrtCharacterInverseConstant := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hn := χ.LSeries_ne_zero_of_one_lt_re hσ
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply (mul_left_cancel₀ hn)
    simpa only [mul_inv_cancel₀ hn, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hσ, hi]
  exact mrtCharacter_inverse_series_norm_le χ hs
noncomputable def mrtCharacterNormalizedLFunction (χ : DirichletCharacter ℂ q) (t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) /
    DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ))
lemma mrtCharacterNormalizedLFunction_zero (χ : DirichletCharacter ℂ q) (t : ℝ) :
    mrtCharacterNormalizedLFunction χ t 0 = 1 := by
  simp only [mrtCharacterNormalizedLFunction, mul_zero, add_zero]
  exact div_self (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num))
lemma mrtCharacterNormalizedLFunction_differentiable (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (mrtCharacterNormalizedLFunction χ t) := by
  unfold mrtCharacterNormalizedLFunction
  have ha : Differentiable ℂ (fun z : ℂ => (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) := by
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).comp ha).div_const _
lemma mrtCharacterNormalizedLFunction_norm (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mrtCharacterNormalizedLFunction χ t z‖ ≤
      (2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4) := by
  have hC : 0 ≤ mrtCharacterInverseConstant := mrtCharacterInverseConstant_pos.le
  let s : ℂ := (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
  have hr : -(1 : ℝ) ≤ z.re := by
    have h := (abs_re_le_norm z).trans hz
    exact (abs_le.mp h).1
  have hs : (1 / 2 : ℝ) ≤ s.re := by
    norm_num [s, Complex.mul_re]
    linarith
  have hsbound : ‖s‖ ≤ |t| + 4 := by
    calc
      ‖s‖ ≤ ‖(2 : ℂ) + Complex.I * (t : ℂ)‖ + ‖(3 / 2 : ℂ) * z‖ := norm_add_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖) + ‖(3 / 2 : ℂ) * z‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = 2 + |t| + (3 / 2 : ℝ) * ‖z‖ := by
        norm_num [norm_mul]
      _ ≤ |t| + 4 := by linarith
  have hn := mrt_character_LFunction_norm_halfPlane χ hχ hs
  have hi := mrtCharacter_LFunction_inv_norm χ (s := (2 : ℂ) + Complex.I * (t : ℂ))
    (by simp)
  unfold mrtCharacterNormalizedLFunction
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ ((2 * q : ℝ) * ‖s‖) * mrtCharacterInverseConstant :=
      mul_le_mul hn hi (norm_nonneg _) (by positivity)
    _ = ((2 * q : ℝ) * mrtCharacterInverseConstant) * ‖s‖ := by ring
    _ ≤ ((2 * q : ℝ) * mrtCharacterInverseConstant) * (|t| + 4) :=
      mul_le_mul_of_nonneg_left hsbound (by positivity)
end TwoPointCorrelations
end OAI
namespace Erdos970
def ballDR (R : ℝ) : Set ℂ := Metric.ball (0 : ℂ) R
lemma lem_ballDR (R : ℝ) (hR : R > 0) : closure (ballDR R) = Metric.closedBall (0 : ℂ) R := by
  unfold ballDR
  exact closure_ball 0 (ne_of_gt hR)
lemma lem_DRcompact (R : ℝ) (hR : R > 0) : IsCompact (closure (ballDR R)) := by
  rw [lem_ballDR R hR]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact Metric.isClosed_closedBall
  · exact Metric.isBounded_closedBall
open Complex MeasureTheory intervalIntegral
open scoped Interval
open Filter Topology
open Classical
open scoped Topology
end Erdos970
namespace Erdos970
lemma DRinD1 (R : ℝ) (_hR : 0 < R) (hR' : R < 1) :
    Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 := by
  exact Metric.closedBall_subset_ball hR'
def zerosetKfR (R : ℝ) (_hR : 0 < R) (f : ℂ → ℂ) : Set ℂ :=
  {ρ : ℂ | ρ ∈ Metric.closedBall (0 : ℂ) R ∧ f ρ = 0}
lemma lemKinDR (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) :
    zerosetKfR R hR f ⊆ Metric.closedBall (0 : ℂ) R := by
  intro ρ hρ
  rw [zerosetKfR] at hρ
  exact hρ.1
lemma lemKRinK1 (R : ℝ) (hR : 0 < R) (hR' : R < 1) (f : ℂ → ℂ) :
    zerosetKfR R hR f ⊆ {ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0} := by
  intro ρ hρ
  simp only [zerosetKfR, Set.mem_ofPred_eq] at hρ ⊢
  constructor
  · exact DRinD1 R hR hR' hρ.1
  · exact hρ.2
lemma lem_bolzano_weierstrass {D : Set ℂ} (hD : IsCompact D) {Z : Set ℂ} (hZ_inf : Z.Infinite) (hZ_sub_D : Z ⊆ D) :
    ∃ ρ₀ ∈ D, AccPt ρ₀ (Filter.principal Z) :=
  Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf hD hZ_sub_D
lemma lem_zeros_have_limit_point (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f)) := by
  apply lem_bolzano_weierstrass
  ·                                                
    rw [← lem_ballDR R hR]
    exact lem_DRcompact R hR
  · exact h_Kf_inf
  · exact lemKinDR R hR f
open Filter Metric Set Bornology Function
lemma lem_identity_theorem (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_subset : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
  have hf_open : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := AnalyticOnNhd.mono hf h_subset
  have h_conn : IsConnected (Metric.ball (0 : ℂ) 1) := Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)
  have h_preconn : IsPreconnected (Metric.ball (0 : ℂ) 1) := h_conn.isPreconnected
  have h_zeros_subset : {ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0} ⊆ {z | f z = 0} := by
    intro z hz
    exact hz.2
  have h_acc_zero : AccPt ρ₀ (Filter.principal ({z | f z = 0})) := by
    exact AccPt.mono h_acc (principal_mono.2 h_zeros_subset)
  have h_closure : ρ₀ ∈ closure ({z | f z = 0} \ {ρ₀}) := by
    have h_cluster : ClusterPt ρ₀ (Filter.principal ({z | f z = 0} \ {ρ₀})) :=
      (accPt_principal_iff_clusterPt).mp h_acc_zero
    exact (mem_closure_iff_clusterPt).2 h_cluster
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hf_open h_preconn hρ₀_in_D1 h_closure
lemma lem_identity_theoremR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_DR : ρ₀ ∈ Metric.closedBall (0 : ℂ) R)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1 := DRinD1 R hR hR' hρ₀_in_DR
  exact lem_identity_theorem f hf ρ₀ hρ₀_in_D1 h_acc
lemma lem_identity_theoremKR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_rho0 : ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨ρ₀, hρ₀_in_R, h_acc⟩ := h_exists_rho0
  apply lem_identity_theoremR R hR hR' f hf ρ₀ hρ₀_in_R
  exact AccPt.mono h_acc (principal_mono.2 (lemKRinK1 R hR hR' f))
lemma lem_identity_infiniteKR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_exists_rho0 := lem_zeros_have_limit_point R hR f h_Kf_inf
  exact lem_identity_theoremKR R hR hR' f hf h_exists_rho0
lemma lem_Contra_finiteKR (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_nonzero : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    Set.Finite (zerosetKfR R hR f) := by
  by_contra h_not_finite
  have h_Kf_inf : Set.Infinite (zerosetKfR R hR f) := h_not_finite
  have h_eq_zero := lem_identity_infiniteKR R hR hR' f hf h_Kf_inf
  obtain ⟨z, hz_in_ball, hz_nonzero⟩ := h_exists_nonzero
  have h_f_z_zero : f z = 0 := h_eq_zero hz_in_ball
  exact hz_nonzero h_f_z_zero
open Classical
lemma lem_frho_zero (R R1 : ℝ)
    (hR1_pos : 0 < R1)
    (_hR1_lt_R : R1 < R)
    (f : ℂ → ℂ)
    (_h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (ρ : ℂ) (h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f) :
    f ρ = 0 := h_rho_in_KfR1.2
lemma lem_m_rho_is_nat (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hR_lt_1 : R < 1) :
    ∀ (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f),
    analyticOrderAt f ρ ≠ ⊤ := by
  intro ρ h_rho_in_KfR1
  have hρ_closed_R1 : ρ ∈ Metric.closedBall (0 : ℂ) R1 := h_rho_in_KfR1.1
  have hR1_le_R : R1 ≤ R := by linarith
  have hR1_lt_one : R1 < 1 := by linarith
  have hρ_ball1 : ρ ∈ Metric.ball (0 : ℂ) 1 := by
    have hdist_le : dist ρ (0 : ℂ) ≤ R1 := (Metric.mem_closedBall.mp hρ_closed_R1)
    have hdist_lt : dist ρ (0 : ℂ) < 1 := by linarith
    simpa [Metric.mem_ball] using hdist_lt
  have hf_at_ρ : AnalyticAt ℂ f ρ := by
    have hsubset : Metric.closedBall (0 : ℂ) R1 ⊆ Metric.closedBall (0 : ℂ) 1 :=
      Metric.closedBall_subset_closedBall (le_of_lt hR1_lt_one)
    have hρ_closed1 : ρ ∈ Metric.closedBall (0 : ℂ) 1 := hsubset hρ_closed_R1
    exact h_f_analytic ρ hρ_closed1
  by_contra htop
  have h_eventually_zero : ∀ᶠ z in nhds ρ, f z = 0 := by
    have h_equiv : (analyticOrderAt f ρ = ⊤ ↔ ∀ᶠ z in nhds ρ, f z = 0) := by
      simp [analyticOrderAt, hf_at_ρ]
    exact h_equiv.mp (by simpa using htop)
  have hf_on_ball : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      (Metric.ball_subset_closedBall : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1) hz
    exact h_f_analytic z hz'
  have h_preconn : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    (Metric.isConnected_ball (by exact (zero_lt_one : (0 : ℝ) < 1))).isPreconnected
  have h_eqOn_zero : Set.EqOn f 0 (Metric.ball (0 : ℂ) 1) :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hf_on_ball h_preconn hρ_ball1
      h_eventually_zero
  have h0_in_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp [Metric.mem_ball]
  have : f 0 = 0 := by
    have h := h_eqOn_zero h0_in_ball
    simpa [Pi.zero_apply] using h
  exact h_f_nonzero_at_zero this
lemma analyticOrderAt_ge_one_of_zero (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hz : f z = 0) (hfinite : analyticOrderAt f z ≠ ⊤) : analyticOrderAt f z ≥ 1 := by
  have h_order_ne_zero : analyticOrderAt f z ≠ 0 := by
    intro h_order_zero
    have h_f_ne_zero : f z ≠ 0 := by
      rw [← AnalyticAt.analyticOrderAt_eq_zero hf]
      exact h_order_zero
    exact h_f_ne_zero hz
  cases' h : analyticOrderAt f z with n
  ·                                 
    rw [h] at hfinite
    exact False.elim (hfinite rfl)
  ·                                                 
    rw [h] at h_order_ne_zero
    have n_ne_zero : n ≠ 0 := by
      intro n_zero
      rw [n_zero, Nat.cast_zero] at h_order_ne_zero
      exact h_order_ne_zero rfl
    have n_ge_one : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr n_ne_zero
    exact Nat.cast_le.mpr n_ge_one
lemma lem_m_rho_ge_1 (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hR_lt_1 : R < 1) :
    ∀ (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 (by linarith) f),
    analyticOrderAt f ρ ≥ 1 := by
  intro ρ h_rho_in_KfR1
  have h_f_rho_zero : f ρ = 0 := lem_frho_zero R R1 hR1_pos hR1_lt_R f h_f_analytic ρ h_rho_in_KfR1
  have h_order_finite : analyticOrderAt f ρ ≠ ⊤ := lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 ρ h_rho_in_KfR1
  have h_f_analytic_at_rho : AnalyticAt ℂ f ρ := by
    apply h_f_analytic
    have h_R1_lt_1 : R1 < 1 := by linarith
    have h_rho_in_R1 : ρ ∈ Metric.closedBall 0 R1 := h_rho_in_KfR1.1
    exact Metric.closedBall_subset_closedBall (le_of_lt h_R1_lt_1) h_rho_in_R1
  exact analyticOrderAt_ge_one_of_zero f ρ h_f_analytic_at_rho h_f_rho_zero h_order_finite
lemma lem_analytic_zero_factor (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ) (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 (by linarith) f) :
    ∃ h_σ : ℂ → ℂ, AnalyticAt ℂ h_σ σ ∧ h_σ σ ≠ 0 ∧
    ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ z := by
  classical
  have hσ_closed_R1 : σ ∈ Metric.closedBall (0 : ℂ) R1 := hσ.1
  have hR1_le_R : R1 ≤ R := by linarith
  have hR1_lt_one : R1 < 1 := by linarith
  have hσ_closed1 : σ ∈ Metric.closedBall (0 : ℂ) 1 :=
    (Metric.closedBall_subset_closedBall (le_of_lt hR1_lt_one)) hσ_closed_R1
  have hfσ : AnalyticAt ℂ f σ := h_f_analytic σ hσ_closed1
  have h_order_finite : analyticOrderAt f σ ≠ ⊤ :=
    lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 σ hσ
  rcases (hfσ.analyticOrderAt_ne_top).mp h_order_finite with ⟨g, hgσ, hgσ_ne, h_eq⟩
  have h_eq' : ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * g z := by
    refine h_eq.mono ?_
    intro z hz
    simpa [smul_eq_mul, analyticOrderNatAt] using hz
  exact ⟨g, hgσ, hgσ_ne, h_eq'⟩
lemma lem_sum_m_rho_bound [Fact DiskBounds] (B R R1 : ℝ) (hB : 1 < B)
    (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ : ℂ → (ℂ → ℂ))
    (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z) :
    (∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ)) ≤ (1/Real.log (R/R1)) * Real.log B := by
  exact ((Fact.out (p := DiskBounds)) B R R1 hB hR1_pos hR1_lt_R hR_lt_1 f
    h_f_analytic hf0_eq_one h_finite_zeros h_σ h_σ_spec hf_le_B).1

variable {R R1 r B : ℝ} {f : ℂ → ℂ} {h_σ : ℂ → (ℂ → ℂ)}
variable (hr_pos : 0 < r) (hr_lt_R1 : r < R1) (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1)
variable (hR1_pos : 0 < R1)
variable (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
variable (h_f_zero : f 0 = 1)
variable (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
variable (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
lemma final_ineq1 [Fact DiskBounds]
    (B : ℝ) (hB : 1 < B) (r1 r R R1 : ℝ) (hr1pos : 0 < r1) (hr1_lt_r : r1 < r) (hr_lt_R1 : r < R1)
    (hR1_lt_R : R1 < R) (hR : R < 1)
    (f : ℂ → ℂ)
    (h_f_analytic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (by linarith) f).Finite)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (by linarith) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
      ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ z)
    (h_f_bounded : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r1 \ zerosetKfR R1 (by linarith) f,
    ‖(deriv f z / f z) - ∑ ρ ∈ h_finite_zeros.toFinset,
                 (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
    (16 * r^2 / ((r - r1)^3) +
    1 / ((R^2 / R1 - R1) * Real.log (R / R1))) * Real.log B := by
  exact ((Fact.out (p := DiskBounds)) B R R1 hB (by linarith) hR1_lt_R hR f
    h_f_analytic h_f_zero h_finite_zeros h_σ h_σ_spec
    (fun z hz => h_f_bounded z (by simpa using hz))).2 r1 r hr1pos hr1_lt_r hr_lt_R1

end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtCharacterNormalizedZeros (χ : DirichletCharacter ℂ q) (t : ℝ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) (mrtCharacterNormalizedLFunction χ t)
lemma mrtCharacterNormalizedZeros_finite (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) : (mrtCharacterNormalizedZeros χ t).Finite := by
  apply Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num)
    (mrtCharacterNormalizedLFunction χ t)
  · intro z _
    exact (mrtCharacterNormalizedLFunction_differentiable χ hχ t).analyticAt z
  · refine ⟨0, by simp, ?_⟩
    rw [mrtCharacterNormalizedLFunction_zero]
    exact one_ne_zero
noncomputable def mrtCharacterLogDerivativeConstant : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))
theorem mrtCharacterNormalized_logderiv [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : mrtCharacterNormalizedLFunction χ t z ≠ 0) :
    ‖deriv (mrtCharacterNormalizedLFunction χ t) z / mrtCharacterNormalizedLFunction χ t z -
      ∑ ρ ∈ (mrtCharacterNormalizedZeros_finite χ hχ t).toFinset,
        (analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat / (z - ρ)‖ ≤
      mrtCharacterLogDerivativeConstant *
        Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) := by
  let f := mrtCharacterNormalizedLFunction χ t
  have hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f w := by
    intro w _
    exact (mrtCharacterNormalizedLFunction_differentiable χ hχ t).analyticAt w
  have hf0 : f 0 = 1 := mrtCharacterNormalizedLFunction_zero χ t
  have hfin : (Erdos970.zerosetKfR (7 / 8) (by norm_num) f).Finite :=
    mrtCharacterNormalizedZeros_finite χ hχ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ mrtCharacterInverseConstant := by
    unfold mrtCharacterInverseConstant
    have hsum : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hB : 1 < (2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4) := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : 1 ≤ (2 * q : ℝ) * mrtCharacterInverseConstant := by nlinarith
    have hm := le_mul_of_one_le_left (show 0 ≤ |t|+4 by positivity) hscale
    linarith [abs_nonneg t]
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (15 / 16 : ℝ),
      ‖f w‖ ≤ (2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4) := by
    intro w hw
    apply mrtCharacterNormalizedLFunction_norm χ hχ t
    have hw' : ‖w‖ ≤ 15 / 16 := by simpa using hw
    linarith
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f := by
    refine ⟨by simpa using hz, ?_⟩
    intro h
    exact hn h.2
  exact Erdos970.final_ineq1 ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) hB
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf hf0 hfin hg hbound z hz'
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators Classical
variable {q : ℕ} [NeZero q]
noncomputable def mrtCharacterPhysicalPoint (t : ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
noncomputable def mrtCharacterRealDiskPoint (σ : ℝ) : ℂ :=
  (((2 / 3 : ℝ) * (σ - 2) : ℝ) : ℂ)
lemma mrtCharacterPhysicalPoint_real (σ t : ℝ) :
    mrtCharacterPhysicalPoint t (mrtCharacterRealDiskPoint σ) =
      (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold mrtCharacterPhysicalPoint mrtCharacterRealDiskPoint
  push_cast
  ring
lemma mrtCharacterNormalizedLFunction_deriv (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    deriv (mrtCharacterNormalizedLFunction χ t) z =
      (deriv (DirichletCharacter.LFunction χ) (mrtCharacterPhysicalPoint t z) * (3 / 2 : ℂ)) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) := by
  have ha : HasDerivAt (mrtCharacterPhysicalPoint t) (3 / 2 : ℂ) z := by
    exact (hasDerivAt_const_mul (3 / 2 : ℂ)).const_add
      ((2 : ℂ) + Complex.I * (t : ℂ))
  exact (((DirichletCharacter.differentiable_LFunction hχ _).hasDerivAt.comp z ha).div_const
    (DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)))).deriv
lemma mrtCharacterNormalized_logderiv_eq (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ)
    (hn : DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) ≠ 0) :
    deriv (mrtCharacterNormalizedLFunction χ t) z / mrtCharacterNormalizedLFunction χ t z =
      (3 / 2 : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (mrtCharacterPhysicalPoint t z) /
          DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z)) := by
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  rw [mrtCharacterNormalizedLFunction_deriv χ hχ]
  change (_ / _) / (DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) / _) = _
  field_simp [hn, hc]
lemma mrtCharacterNormalizedZeros_physical_zero (χ : DirichletCharacter ℂ q)
    (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ mrtCharacterNormalizedZeros χ t) :
    DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t ρ) = 0 := by
  have hzero : mrtCharacterNormalizedLFunction χ t ρ = 0 := hρ.2
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num)
  exact (div_eq_zero_iff.mp hzero).resolve_right hc
lemma mrtCharacterNormalizedZeros_re (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ mrtCharacterNormalizedZeros χ t) :
    ρ.re < -(2 / 3 : ℝ) := by
  by_contra! h
  have hs : 1 ≤ (mrtCharacterPhysicalPoint t ρ).re := by
    norm_num [mrtCharacterPhysicalPoint, Complex.mul_re]
    linarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs
    (mrtCharacterNormalizedZeros_physical_zero χ t hρ)
lemma mrtCharacterRealDiskPoint_norm {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖mrtCharacterRealDiskPoint σ‖ ≤ 3 / 4 := by
  rw [mrtCharacterRealDiskPoint, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith
lemma mrtCharacter_zeroTerm_re_nonneg (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ mrtCharacterNormalizedZeros χ t) :
    0 ≤ (((analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat : ℂ) /
      (mrtCharacterRealDiskPoint σ - ρ)).re := by
  have hr := mrtCharacterNormalizedZeros_re χ hχ t hρ
  have hd : 0 ≤ (mrtCharacterRealDiskPoint σ - ρ).re := by
    simp only [Complex.sub_re, mrtCharacterRealDiskPoint, Complex.ofReal_re]
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem mrtCharacter_neg_logderiv_re_le [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * mrtCharacterLogDerivativeConstant *
          Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) := by
  let z := mrtCharacterRealDiskPoint σ
  have hp : DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) ≠ 0 := by
    rw [mrtCharacterPhysicalPoint_real]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : mrtCharacterNormalizedLFunction χ t z ≠ 0 := by
    exact div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := mrtCharacterNormalized_logderiv χ hχ t (mrtCharacterRealDiskPoint_norm hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs : 0 ≤ ∑ ρ ∈ (mrtCharacterNormalizedZeros_finite χ hχ t).toFinset,
      (((analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat : ℂ) / (z - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact mrtCharacter_zeroTerm_re_nonneg χ hχ t hσ
      ((mrtCharacterNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [mrtCharacterNormalized_logderiv_eq χ hχ t z hp, mrtCharacterPhysicalPoint_real] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith
lemma mrtCharacter_zero_multiplicity_pos (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ mrtCharacterNormalizedZeros χ t) :
    1 ≤ (analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat := by
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (mrtCharacterNormalizedLFunction χ t) z := by
    intro z _
    exact (mrtCharacterNormalizedLFunction_differentiable χ hχ t).analyticAt z
  have hf0 : mrtCharacterNormalizedLFunction χ t 0 ≠ 0 := by
    rw [mrtCharacterNormalizedLFunction_zero]
    exact one_ne_zero
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (mrtCharacterNormalizedLFunction χ t) hf hf0
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (mrtCharacterNormalizedLFunction χ t) hf hf0
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
lemma mrtCharacter_real_zero_mem (χ : DirichletCharacter ℂ q)
    (t : ℝ) {β : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    mrtCharacterRealDiskPoint β ∈ mrtCharacterNormalizedZeros χ t := by
  have hn : ‖mrtCharacterRealDiskPoint β‖ ≤ 7 / 8 := by
    rw [mrtCharacterRealDiskPoint, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨by simpa using hn, ?_⟩
  change DirichletCharacter.LFunction χ
    (mrtCharacterPhysicalPoint t (mrtCharacterRealDiskPoint β)) / _ = 0
  rw [mrtCharacterPhysicalPoint_real, hzero, zero_div]
lemma mrtCharacter_zero_sum_lower (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 / 2 : ℝ) / (σ - β) ≤
      ∑ ρ ∈ (mrtCharacterNormalizedZeros_finite χ hχ t).toFinset,
        (((analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat : ℂ) /
          (mrtCharacterRealDiskPoint σ - ρ)).re := by
  let w := mrtCharacterRealDiskPoint β
  have hw := mrtCharacter_real_zero_mem χ t hβ hβ1 hzero
  have hm := mrtCharacter_zero_multiplicity_pos χ hχ t hw
  have hd0 : 0 < σ - β := by linarith
  have hd : 0 < (2 / 3 : ℝ) * (σ - β) := mul_pos (by norm_num) hd0
  have hdiff : mrtCharacterRealDiskPoint σ - w =
      (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ) := by
    dsimp [w, mrtCharacterRealDiskPoint]
    push_cast
    ring
  have hterm : (3 / 2 : ℝ) / (σ - β) ≤
      (((analyticOrderAt (mrtCharacterNormalizedLFunction χ t) w).toNat : ℂ) /
        (mrtCharacterRealDiskPoint σ - w)).re := by
    rw [hdiff]
    change (3 / 2 : ℝ) / (σ - β) ≤
      ((((analyticOrderAt (mrtCharacterNormalizedLFunction χ t) w).toNat : ℝ) : ℂ) /
        (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((2 / 3 : ℝ) * (σ - β)) := by field_simp [ne_of_gt hd0]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) hd.le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => mrtCharacter_zeroTerm_re_nonneg χ hχ t hσ
      ((mrtCharacterNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ))
    ((mrtCharacterNormalizedZeros_finite χ hχ t).mem_toFinset.mpr hw))
theorem mrtCharacter_neg_logderiv_re_le_of_zero [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * mrtCharacterLogDerivativeConstant *
          Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) - 1 / (σ - β) := by
  let z := mrtCharacterRealDiskPoint σ
  have hp : DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) ≠ 0 := by
    rw [mrtCharacterPhysicalPoint_real]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : mrtCharacterNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := mrtCharacterNormalized_logderiv χ hχ t (mrtCharacterRealDiskPoint_norm hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs := mrtCharacter_zero_sum_lower χ hχ t hσ hβ hβ1 hzero
  have hfrac : (3 / 2 : ℝ) / (σ - β) = (3 / 2 : ℝ) * (1 / (σ - β)) := by ring
  rw [hfrac] at hs
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [mrtCharacterNormalized_logderiv_eq χ hχ t z hp, mrtCharacterPhysicalPoint_real] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
noncomputable def mrtCharacterHeight (q : ℕ) (t : ℝ) : ℝ :=
  Real.log ((q:ℝ)*(|t|+2))
lemma mrt_character_height_split (q : ℕ) [NeZero q] (t : ℝ) :
    mrtCharacterHeight q t=Real.log (q:ℝ)+Real.log (|t|+2) := by
  exact Real.log_mul (by exact_mod_cast NeZero.ne q) (by positivity)
lemma mrt_character_height_ge (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log (|t|+2) ≤ mrtCharacterHeight q t := by
  rw [mrt_character_height_split]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  linarith [Real.log_nonneg hq]
lemma mrt_character_height_pos (q : ℕ) [NeZero q] (t : ℝ) :
    0 < mrtCharacterHeight q t :=
  (Real.log_pos (by linarith [abs_nonneg t] : 1 < |t|+2)).trans_le
    (mrt_character_height_ge q t)
lemma mrt_character_log_modulus_le_height (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log (q:ℝ) ≤ mrtCharacterHeight q t := by
  rw [mrt_character_height_split]
  linarith [Real.log_nonneg (show 1 ≤ |t|+2 by linarith [abs_nonneg t])]
lemma mrt_character_height_double (q : ℕ) [NeZero q] (t : ℝ) :
    mrtCharacterHeight q (2*t) ≤ 2*mrtCharacterHeight q t := by
  have hq : 0 ≤ Real.log (q:ℝ) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hd : Real.log (|2*t|+2) ≤ 2*Real.log (|t|+2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _  ≤  Real.log ((|t|+2)^2) := by
        apply Real.log_le_log (by positivity)
        nlinarith [abs_nonneg t,sq_nonneg (|t|)]
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [mrt_character_height_split,mrt_character_height_split]
  linarith
lemma mrtCharacterLogDerivativeConstant_pos : 0 < mrtCharacterLogDerivativeConstant := by
  have hl : 0 < Real.log ((15/16:ℝ)/(7/8)) := Real.log_pos (by norm_num)
  unfold mrtCharacterLogDerivativeConstant
  positivity
lemma mrt_character_log_disk_growth (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log ((2*q:ℝ)*mrtCharacterInverseConstant*(|t|+4)) ≤
      (Real.log (4*mrtCharacterInverseConstant)/Real.log 2+1)*mrtCharacterHeight q t := by
  have hK : 1 ≤ mrtCharacterInverseConstant := by
    unfold mrtCharacterInverseConstant
    exact le_add_of_nonneg_right (tsum_nonneg (fun _ => norm_nonneg _))
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hA : 0 < 4*mrtCharacterInverseConstant := by positivity
  have hlogA : 0 ≤ Real.log (4*mrtCharacterInverseConstant) :=
    Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : Real.log 2 ≤ mrtCharacterHeight q t :=
    (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])).trans
      (mrt_character_height_ge q t)
  have hr : Real.log (4*mrtCharacterInverseConstant) ≤
      (Real.log (4*mrtCharacterInverseConstant)/Real.log 2)*mrtCharacterHeight q t := by
    calc
      _ = (Real.log (4*mrtCharacterInverseConstant)/Real.log 2)*Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _  ≤  _ := mul_le_mul_of_nonneg_left hH (div_nonneg hlogA hlog2.le)
  have hc : (2*q:ℝ)*mrtCharacterInverseConstant*(|t|+4) ≤
      (4*mrtCharacterInverseConstant)*((q:ℝ)*(|t|+2)) := by
    calc
      _ = ((q:ℝ)*mrtCharacterInverseConstant)*(2*(|t|+4)) := by ring
      _  ≤  ((q:ℝ)*mrtCharacterInverseConstant)*(4*(|t|+2)) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) (by positivity)
      _ = _ := by ring
  calc
    _  ≤  Real.log ((4*mrtCharacterInverseConstant)*((q:ℝ)*(|t|+2))) :=
      Real.log_le_log (by positivity) hc
    _ = Real.log (4*mrtCharacterInverseConstant)+mrtCharacterHeight q t :=
      Real.log_mul hA.ne' (by positivity)
    _  ≤  _ := by nlinarith
theorem mrt_character_logderiv_growth_constant [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ)+Complex.I*(t:ℂ))/
        DirichletCharacter.LFunction χ ((σ:ℂ)+Complex.I*(t:ℂ))).re ≤
          C*mrtCharacterHeight q t ∧
      ∀ β : ℝ, 3/4 ≤ β → β ≤ 1 →
        DirichletCharacter.LFunction χ ((β:ℂ)+Complex.I*(t:ℂ))=0 →
        (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ)+Complex.I*(t:ℂ))/
          DirichletCharacter.LFunction χ ((σ:ℂ)+Complex.I*(t:ℂ))).re ≤
            C*mrtCharacterHeight q t-1/(σ-β) := by
  let C := (2/3:ℝ)*mrtCharacterLogDerivativeConstant*
    (Real.log (4*mrtCharacterInverseConstant)/Real.log 2+1)
  have hC : 0 < C := by
    have hD := mrtCharacterLogDerivativeConstant_pos
    have hK := mrtCharacterInverseConstant_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK1 : 1 ≤ mrtCharacterInverseConstant := by
      unfold mrtCharacterInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg (fun _ => norm_nonneg _))
    have hlogK : 0 ≤ Real.log (4*mrtCharacterInverseConstant) :=
      Real.log_nonneg (by linarith)
    dsimp only [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ t σ hσ hσ2
  have hE : (2/3:ℝ)*mrtCharacterLogDerivativeConstant*
      Real.log ((2*q:ℝ)*mrtCharacterInverseConstant*(|t|+4)) ≤ C*mrtCharacterHeight q t := by
    dsimp only [C]
    calc
      _  ≤  ((2/3:ℝ)*mrtCharacterLogDerivativeConstant)*
          ((Real.log (4*mrtCharacterInverseConstant)/Real.log 2+1)*mrtCharacterHeight q t) :=
        mul_le_mul_of_nonneg_left (mrt_character_log_disk_growth q t)
          (mul_nonneg (by norm_num) mrtCharacterLogDerivativeConstant_pos.le)
      _ = _ := by ring
  refine ⟨(mrtCharacter_neg_logderiv_re_le χ hχ t hσ hσ2).trans hE,?_⟩
  intro β hβ hβ1 hzero
  exact (mrtCharacter_neg_logderiv_re_le_of_zero χ hχ t hσ hσ2 hβ hβ1 hzero).trans
    (sub_le_sub_right hE _)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
theorem mrt_character_normalized_zero_count [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ (mrtCharacterNormalizedZeros_finite χ hχ t).toFinset,
      ((analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat : ℝ)) ≤
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
          Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) := by
  let f := mrtCharacterNormalizedLFunction χ t
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z := by
    intro z _
    exact (mrtCharacterNormalizedLFunction_differentiable χ hχ t).analyticAt z
  have hf0 : f 0 = 1 := mrtCharacterNormalizedLFunction_zero χ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [hf0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  let g : ℂ → ℂ → ℂ := fun ρ => Classical.choose (hfactor ρ)
  have hg : ∀ ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
    intro ρ hρ
    exact ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩
  have hK : 1 ≤ mrtCharacterInverseConstant := by
    unfold mrtCharacterInverseConstant
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hB : 1 < (2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4) := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : 1 ≤ (2 * q : ℝ) * mrtCharacterInverseConstant := by nlinarith
    have hm := le_mul_of_one_le_left (show 0 ≤ |t|+4 by positivity) hscale
    linarith [abs_nonneg t]
  exact Erdos970.lem_sum_m_rho_bound
    ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) (15 / 16) (7 / 8) hB
    (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [hf0]; exact one_ne_zero) hf0 (mrtCharacterNormalizedZeros_finite χ hχ t) g
    (fun z hz => mrtCharacterNormalizedLFunction_norm χ hχ t (hz.trans (by norm_num))) hg
theorem mrt_character_normalized_logderiv_norm [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : mrtCharacterNormalizedLFunction χ t z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtCharacterNormalizedZeros χ t, η ≤ ‖z - ρ‖) :
    ‖deriv (mrtCharacterNormalizedLFunction χ t) z / mrtCharacterNormalizedLFunction χ t z‖ ≤
      (mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) *
          Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) := by
  let S := (mrtCharacterNormalizedZeros_finite χ hχ t).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt (mrtCharacterNormalizedLFunction χ t) ρ).toNat
  have hsum : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((mrtCharacterNormalizedZeros_finite χ hχ t).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hcount := div_le_div_of_nonneg_right (mrt_character_normalized_zero_count χ hχ t) hη.le
  have herr := mrtCharacterNormalized_logderiv χ hχ t hz hn
  have htri := norm_add_le
    (deriv (mrtCharacterNormalizedLFunction χ t) z / mrtCharacterNormalizedLFunction χ t z -
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at htri
  calc
    _ ≤ mrtCharacterLogDerivativeConstant *
        Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4)) +
          ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
            Real.log ((2 * q : ℝ) * mrtCharacterInverseConstant * (|t| + 4))) / η := by
      exact htri.trans (add_le_add herr (hsum.trans hcount))
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
noncomputable def mrtDiskZeros (f : ℂ → ℂ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) f
lemma mrtDiskZeros_finite (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) : (mrtDiskZeros f).Finite := by
  apply Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num) f hf
  exact ⟨0, by simp, by rw [h0]; exact one_ne_zero⟩
private lemma mrt_disk_factorization (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) :
    ∃ g : ℂ → ℂ → ℂ, ∀ ρ ∈ mrtDiskZeros f,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g ρ w := by
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ mrtDiskZeros f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ mrtDiskZeros f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.lem_analytic_zero_factor
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [h0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  exact ⟨fun ρ => Classical.choose (hfactor ρ), fun ρ hρ =>
    ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩⟩
theorem mrt_disk_logderiv [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0) :
    ‖deriv f z / f z -
      ∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
        (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      mrtCharacterLogDerivativeConstant * B := by
  obtain ⟨g, hg⟩ := mrt_disk_factorization f hf h0
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f :=
    ⟨by simpa using hz, fun h => hn h.2⟩
  have h := Erdos970.final_ineq1 (Real.exp B) (Real.one_lt_exp_iff.mpr hB)
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf h0 (mrtDiskZeros_finite f hf h0) hg hbound z hz'
  simpa only [mrtDiskZeros, Real.log_exp, mrtCharacterLogDerivativeConstant] using h
theorem mrt_disk_zero_count [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B) :
    (∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
      ((analyticOrderAt f ρ).toNat : ℝ)) ≤
      (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B := by
  obtain ⟨g, hg⟩ := mrt_disk_factorization f hf h0
  have h := Erdos970.lem_sum_m_rho_bound (Real.exp B) (15 / 16) (7 / 8)
    (Real.one_lt_exp_iff.mpr hB) (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [h0]; exact one_ne_zero) h0 (mrtDiskZeros_finite f hf h0) g (fun z hz => hbound z (by simpa using hz)) hg
  simpa only [mrtDiskZeros, Real.log_exp] using h
theorem mrt_disk_logderiv_norm [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros f, η ≤ ‖z - ρ‖) :
    ‖deriv f z / f z‖ ≤
      (mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B := by
  let S := (mrtDiskZeros_finite f hf h0).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt f ρ).toNat
  have hs : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hc := div_le_div_of_nonneg_right (mrt_disk_zero_count f hf h0 hB hbound) hη.le
  have he := mrt_disk_logderiv f hf h0 hB hbound hz hn
  have ht := norm_add_le
    (deriv f z / f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at ht
  calc
    _ ≤ mrtCharacterLogDerivativeConstant * B +
        ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B) / η :=
      ht.trans (add_le_add he (hs.trans hc))
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtMovingPoint (r t : ℝ) (z : ℂ) : ℂ :=
  ((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ) + ((3 * r : ℝ) : ℂ) * z
noncomputable def mrtMovingLFunction (χ : DirichletCharacter ℂ q) (r t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ (mrtMovingPoint r t z) /
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0)
lemma mrt_moving_point_ne_one {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : mrtMovingPoint r t z ≠ 1 := by
  intro he
  have him := congrArg Complex.im he
  have him' : t + 3 * r * z.im = 0 := by
    simpa [mrtMovingPoint, Complex.mul_im] using him
  have hzi := (Complex.abs_im_le_norm z).trans hz
  have heq : t = -(3 * r * z.im) := by linarith
  rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)] at ht
  nlinarith
lemma mrt_moving_point_center_ne_zero (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) ≠ 0 := by
  apply χ.LFunction_ne_zero_of_one_le_re
  · right
    intro h
    have hh := congrArg Complex.re h
    simp [mrtMovingPoint] at hh
    linarith
  · simp [mrtMovingPoint]
    linarith
lemma mrt_moving_LFunction_zero (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : mrtMovingLFunction χ r t 0 = 1 :=
  div_self (mrt_moving_point_center_ne_zero χ hr t)
lemma mrt_moving_LFunction_analytic (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ (mrtMovingLFunction χ r t) z := by
  intro z hz
  have hn := mrt_moving_point_ne_one hr ht (by simpa using hz)
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro w hw
    exact (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  have ha := hd.analyticAt (isOpen_compl_singleton.mem_nhds hn)
  have hp : AnalyticAt ℂ (mrtMovingPoint r t) z := by
    apply Differentiable.analyticAt
    unfold mrtMovingPoint
    fun_prop
  exact (ha.comp hp).div_const
lemma mrt_moving_LFunction_growth (χ : DirichletCharacter ℂ q)
    {r t A V B : ℝ}
    (hA : 0 ≤ A)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤ A)
    (hi : ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ V)
    (hB : A * V ≤ Real.exp B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B := by
  intro z hz
  unfold mrtMovingLFunction
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hg z hz) hi (norm_nonneg _) hA).trans hB
lemma mrt_moving_LFunction_deriv (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (mrtMovingLFunction χ r t) z =
      (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) *
        ((3 * r : ℝ) : ℂ)) /
        DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) := by
  have hp : HasDerivAt (mrtMovingPoint r t) ((3 * r : ℝ) : ℂ) z := by
    exact (hasDerivAt_const_mul ((3 * r : ℝ) : ℂ)).const_add
      (((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ))
  have hn := mrt_moving_point_ne_one hr ht hz
  exact (((χ.differentiableAt_LFunction _ (Or.inl hn)).hasDerivAt.comp z hp).div_const
    (DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))).deriv
lemma mrt_moving_logderiv_eq (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0) :
    deriv (mrtMovingLFunction χ r t) z / mrtMovingLFunction χ r t z =
      ((3 * r : ℝ) : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
          DirichletCharacter.LFunction χ (mrtMovingPoint r t z)) := by
  rw [mrt_moving_LFunction_deriv χ hr ht hz]
  unfold mrtMovingLFunction
  field_simp [hn, mrt_moving_point_center_ne_zero χ hr t]
theorem mrt_moving_logderiv_norm [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B η : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0)
    (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t), η ≤ ‖z - ρ‖) :
    ‖deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
      DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤
      ((mrtCharacterLogDerivativeConstant +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B) / (3 * r) := by
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hfn : mrtMovingLFunction χ r t z ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have hh := mrt_disk_logderiv_norm _ hf h0 hB hg hz hfn hη hd
  rw [mrt_moving_logderiv_eq χ hr ht (hz.trans (by norm_num)) hn, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * r)] at hh
  exact (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr (by nlinarith only [hh])
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction Filter
open scoped BigOperators Classical Topology ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
lemma mrt_character_inverse_real_majorant (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hb : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := by
    have hh := (LSeriesSummable_one_iff.mpr
      (show 1 < (s.re : ℂ).re by simpa using hs)).norm
    convert! hh using 1
    funext n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (show s.re ≠ 0 by linarith)]
    · simp [hn]
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hne := χ.LSeries_ne_zero_of_one_lt_re hs
  have hi : (LSeries (fun n => χ (n : ZMod q)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s := by
    apply mul_left_cancel₀ hne
    simpa only [mul_inv_cancel₀ hne, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, hi]
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term
        (fun n => χ (n : ZMod q) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hb
      rw [LSeries.norm_term_eq]
      split_ifs with hn
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      · exact div_le_div_of_nonneg_right (mrtCharacter_twisted_moebius_norm χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
theorem mrt_moving_center_inverse : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ 1 / r := by
  have he := tendsto_sub_mul_tsum_nat_rpow.eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨min (ε / 4) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro r hr hrr q _ χ t
  have hrε : r ≤ ε / 4 := hrr.trans (min_le_left _ _)
  have hnear : (1 + 2 * r : ℝ) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + 2 * r - 1 = 2 * r by ring,
      abs_of_pos (by positivity : 0 < 2 * r)]
    linarith
  have hright : 1 + 2 * r ∈ Set.Ioi (1 : ℝ) := by simp; linarith
  have ht := hlocal ⟨hnear, hright⟩
  have hs : 1 < (mrtMovingPoint r t 0).re := by simp [mrtMovingPoint]; linarith
  have hb := mrt_character_inverse_real_majorant χ hs
  have hre : (mrtMovingPoint r t 0).re = 1 + 2 * r := by simp [mrtMovingPoint]
  rw [hre] at hb
  apply hb.trans
  apply (le_div_iff₀ hr).mpr
  change (1 + 2 * r - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 at ht
  have ht' : 2 * r * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 := by
    simpa only [show 1 + 2 * r - 1 = 2 * r by ring] using ht
  nlinarith only [ht']
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset HurwitzZeta
open scoped Classical
noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)
noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))
noncomputable def mrtHurwitzFirstTerm (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)
def MRTWeakHurwitzGrowthInput : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ (mrtVKLog t) ^ C
lemma mrt_hurwitz_first_term_bound {q : ℕ} [NeZero q] (j : ZMod q)
    {s : ℂ} (hs : s.re ≤ 2) :
    ‖mrtHurwitzFirstTerm ((j.val : ℝ) / q) s‖ ≤ (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha : (j.val : ℝ) / q ≤ 1 := by
    exact (div_le_one hq).mpr (by exact_mod_cast (ZMod.val_lt j).le)
  by_cases hj : j.val = 0
  · simp [mrtHurwitzFirstTerm, hj]
  have hjp : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj
  have ha0 : 0 < (j.val : ℝ) / q := div_pos hjp hq
  have hlo : 1 / (q : ℝ) ≤ (j.val : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) hq.le
  rw [mrtHurwitzFirstTerm, if_neg ha0.ne', Complex.norm_cpow_eq_rpow_re_of_pos ha0,
    Complex.neg_re]
  calc
    _ ≤ ((j.val : ℝ) / q) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha (by linarith)
    _ ≤ (1 / (q : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = (q : ℝ) ^ 2 := by norm_num [Real.rpow_neg (by positivity : 0 ≤ 1 / (q : ℝ)),
      Real.rpow_two, one_div]
theorem mrt_character_of_hurwitz_growth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} {A : ℝ}
    (hσ : 0 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hh : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ‖hurwitzZeta (a : UnitAddCircle) s - mrtHurwitzFirstTerm a s‖ ≤ A) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ((q : ℝ) ^ 2 + A) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hb (j : ZMod q) :
      ‖hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) ^ 2 + A := by
    have ha : (j.val : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < q)).mpr
        (by exact_mod_cast (ZMod.val_lt j).le)⟩
    have he := norm_add_le
      (hurwitzZeta (((j.val : ℝ) / (q : ℝ)) : UnitAddCircle) s -
        mrtHurwitzFirstTerm ((j.val : ℝ) / q) s)
      (mrtHurwitzFirstTerm ((j.val : ℝ) / q) s)
    rw [sub_add_cancel] at he
    rw [ZMod.toAddCircle_apply]
    exact he.trans (by linarith [hh _ ha, mrt_hurwitz_first_term_bound j hσ2])
  have hpow : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0 : ℝ) < q), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  unfold DirichletCharacter.LFunction ZMod.LFunction
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ ∑ j : ZMod q, ‖χ j * hurwitzZeta (ZMod.toAddCircle j) s‖ := by
      simpa only [one_mul] using norm_sum_le (Finset.univ) _
    _ ≤ ∑ _j : ZMod q, ((q : ℝ) ^ 2 + A) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      calc
        _ ≤ 1 * ((q : ℝ) ^ 2 + A) := mul_le_mul (χ.norm_le_one _) (hb j)
          (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = (q : ℝ) * ((q : ℝ) ^ 2 + A) := by simp [mul_add]
lemma mrt_moving_point_region {r t : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - r ≤ (mrtMovingPoint r t z).re ∧
      (mrtMovingPoint r t z).re ≤ 1 + 5 * r ∧
      |(mrtMovingPoint r t z).im - t| ≤ 3 * r := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have him := (Complex.abs_im_le_norm z).trans hz
  simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [add_sub_cancel_left, add_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * r)]
  nlinarith
theorem MRTWeakHurwitzGrowthInput.character_disk (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
      mrtVKRadius t ≤ 1 / 5 → ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q), ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖DirichletCharacter.LFunction χ (mrtMovingPoint (mrtVKRadius t) t z)‖ ≤
          (q : ℝ) * ((q : ℝ) ^ 2 + (mrtVKLog t) ^ C) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  refine ⟨C, T, hC, hT, ?_⟩
  intro t ht hr q _ χ z hz
  have hrr : 0 ≤ mrtVKRadius t := Real.rpow_nonneg
    (le_of_lt (Real.log_pos (by linarith [abs_nonneg t] : 1 < |t| + 3))) _
  have hreg := mrt_moving_point_region (t := t) hrr hz
  apply mrt_character_of_hurwitz_growth χ (by linarith [hreg.1])
    (by linarith [hreg.2.1])
  intro a ha
  exact hg t ht a ha _ hreg.1 hreg.2.1 hreg.2.2
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex HurwitzZeta Filter
open scoped Topology
lemma halasz_hurwitz_first_term_differentiable (a : ℝ) :
    Differentiable ℂ (mrtHurwitzFirstTerm a) := by
  intro s
  change DifferentiableAt ℂ (fun z => if a=0 then 0 else (a:ℂ)^(-z)) s
  by_cases ha : a=0
  · simp only [if_pos ha]
    exact differentiableAt_const (c := (0:ℂ))
  · simp only [if_neg ha]
    exact differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha))
lemma halasz_hurwitz_difference_series_convergent {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 1< s.re) :
    (∑' n,halaszHurwitzDifference a n s)=
      hurwitzZeta (a:UnitAddCircle) s-riemannZeta s-mrtHurwitzFirstTerm a s := by
  let f : ℕ → ℂ := fun n => 1/((n:ℝ)+a:ℂ)^s
  have hf := hasSum_hurwitzZeta_of_one_lt_re ha hs
  have hf' : Summable f := hf.summable
  have hshift : Summable (fun n => f (n+1)) := hf'.comp_injective Nat.succ_injective
  have hzero : f 0=mrtHurwitzFirstTerm a s := by
    by_cases ha0 : a=0
    · simp [f,mrtHurwitzFirstTerm,ha0,zero_cpow (ne_zero_of_one_lt_re hs)]
    · simp [f,mrtHurwitzFirstTerm,ha0,cpow_neg]
  have htail : (∑' n,f (n+1))=hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s := by
    have hEq := hf'.tsum_eq_zero_add
    have ht := hf.tsum_eq
    change (∑' n,f n)=_ at ht
    rw [ht,hzero] at hEq
    linear_combination -hEq
  have hg : Summable (fun n : ℕ => 1/((n+1:ℕ):ℂ)^s) :=
    (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
  have hzt : (∑' n : ℕ,1/((n+1:ℕ):ℂ)^s)=riemannZeta s := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  calc
    _ = (∑' n,f (n+1))-(∑' n : ℕ,1/((n+1:ℕ):ℂ)^s) := by
      rw [← Summable.tsum_sub hshift hg]
      apply tsum_congr
      intro n
      simp only [halaszHurwitzDifference,f,one_div,cpow_neg]
    _ = _ := by rw [htail,hzt]; ring
theorem halasz_hurwitz_difference_series {a : ℝ}
    (ha : a∈Set.Icc (0:ℝ) 1) {s : ℂ} (hs : 0< s.re) :
    (∑' n,halaszHurwitzDifference a n s)=
      hurwitzZeta (a:UnitAddCircle) s-riemannZeta s-mrtHurwitzFirstTerm a s := by
  let U : Set ℂ := {z | 0< z.re}
  let F : ℂ → ℂ := fun z =>
    hurwitzZeta (a:UnitAddCircle) z-riemannZeta z-mrtHurwitzFirstTerm a z
  let G : ℂ → ℂ := fun z => ∑' n,halaszHurwitzDifference a n z
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm
  have hd : Differentiable ℂ F := by
    intro z
    dsimp only [F]
    rw [← hurwitzZeta_zero]
    exact ((differentiable_hurwitzZeta_sub_hurwitzZeta (a:UnitAddCircle) 0) z).sub
      (halasz_hurwitz_first_term_differentiable a z)
  have hF : AnalyticOnNhd ℂ F U := hd.differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (halasz_hurwitz_difference_tsum_differentiableAt ha hz).differentiableWithinAt
  have heq : F=ᶠ[𝓝 (2:ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1<(2:ℂ).re by norm_num)] with z hz
    exact (halasz_hurwitz_difference_series_convergent ha hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re; norm_num) heq hs).symm
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex HurwitzZeta Filter MeasureTheory Finset
open scoped Topology
lemma halasz_hurwitz_difference_tail {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) {N : ℕ} (hN : 1≤ N) :
    ‖∑' n,halaszHurwitzDifference a (n+N) s‖≤
      ‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
  have he : -(s.re+1)< -1 := by linarith
  have hp : Summable (fun n : ℕ => ((n+N+1:ℕ):ℝ)^(-(s.re+1))) :=
    (Real.summable_nat_rpow.mpr he).comp_injective (fun _ _ h => by omega)
  have hanti : AntitoneOn (fun x : ℝ => x^(-(s.re+1))) (Set.Ici (N:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hN0 hx) hxy (by linarith)
  have ht := hanti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt he hN0)
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans hN0 hx)) _)
  have hi : (∫ x in Set.Ioi (N:ℝ),x^(-(s.re+1)))=(N:ℝ)^(-s.re)/s.re := by
    rw [integral_Ioi_rpow_of_lt he hN0]
    rw [show -(s.re+1)+1= -s.re by ring]
    exact neg_div_neg_eq _ _
  calc
    _ ≤ ∑' n : ℕ,‖s‖*((n+N+1:ℕ):ℝ)^(-(s.re+1)) :=
      tsum_of_norm_bounded (hp.mul_left ‖s‖).hasSum
        (fun n => halasz_hurwitz_difference_norm ha (n+N) hs)
    _ = ‖s‖*(∑' n : ℕ,((n+N+1:ℕ):ℝ)^(-(s.re+1))) := tsum_mul_left
    _ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re) :=
      mul_le_mul_of_nonneg_left (ht.trans_eq hi) (norm_nonneg s)
    _ = _ := by ring
theorem halasz_hurwitz_cutoff_transfer {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) {N : ℕ} (hN : 1≤ N) {E : ℝ}
    (hE : ‖riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s))‖≤ E) :
    ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))‖≤
      E+‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hd := halasz_hurwitz_difference_series ha hs
  have hsplit := (halasz_hurwitz_difference_summable ha hs).sum_add_tsum_nat_add N
  have heq : hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)) =
      (riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s)))+
        ∑' n,halaszHurwitzDifference a (n+N) s := by
    rw [hd] at hsplit
    simp only [halaszHurwitzDifference,sum_sub_distrib,Complex.ofReal_natCast] at hsplit ⊢
    linear_combination -hsplit
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hE (halasz_hurwitz_difference_tail ha hs hN))
end TwoPointCorrelations
end OAI
namespace Erdos970
namespace Complex
open _root_.Complex
end Complex
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv
lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ DifferentiableAt.comp_ofReal h.differentiableAt
end Erdos970
namespace Erdos970
open _root_.Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
namespace Rectangle
end Rectangle
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)
theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)
lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]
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
theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
end Erdos970
namespace Erdos970
open _root_.Complex BigOperators Nat Classical _root_.Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * Real.pi * I)) • RectangleIntegral f z w
noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * Real.pi * I)) • VerticalIntegral f σ
lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]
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
  ContinuousOn.rectangleBorderNoPIntegrable hf.continuousOn
    (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)
theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := ContinuousOn.rectangleBorderIntegrable hf.continuousOn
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
    simp_rw [Complex.inv_re_add_im]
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
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]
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
theorem riemannZetaResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert! ResidueOfTendsTo univ_mem zeta_holc riemannZeta_residue_one using 6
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
  have aux: ∀ a, ‖-((deriv riemannZeta) a / riemannZeta a) - (a - 1)⁻¹‖ = ‖((deriv riemannZeta) a / riemannZeta a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-((deriv riemannZeta) a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-(((deriv riemannZeta) a / riemannZeta a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖((deriv riemannZeta) a / riemannZeta a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW
theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := riemannZetaLogDerivResidue
  convert! BddAbove_to_IsBigO hU bdd using 2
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
  convert! sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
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
  convert! integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ _root_.Erdos970.Complex.one_div_cpow_eq ?_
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
  convert! sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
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
  convert! finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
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
    convert! hc; simp only [← Complex.norm_real]; simp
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
      apply _root_.Erdos970.Complex.cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| _root_.Erdos970.Complex.cpow_inv_tendsto (by positivity)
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
    convert! hc with _ x; simp only [← Complex.norm_real]; simp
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
noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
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
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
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
  convert! (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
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
lemma ZetaCont : ContinuousOn riemannZeta (univ \ {1}) := by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  convert! differentiableAt_riemannZeta ?_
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
    convert! hζ (subseq n) using 3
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
        (( squeeze_zero_norm fun and=> le_of_lt (A _ (s.2.1 _) ) )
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
open ArithmeticFunction (vonMangoldt)
end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Complex HurwitzZeta MeasureTheory Finset Erdos970
lemma halasz_zeta_cutoff {s : ℂ} (hs : 0< s.re) (hs1 : s≠1)
    {N : ℕ} (hN : 1≤ N) :
    ‖riemannZeta s-(∑ n∈range N,((n+1:ℕ):ℂ)^(-s))‖≤
      (N:ℝ)^(1-s.re)/‖1-s‖+(N:ℝ)^(-s.re)/2+
        ‖s‖*(N:ℝ)^(-s.re)/s.re := by
  have hN0 : 0< N := by omega
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN0
  have hs0 : s≠0 := fun h => by subst s; simp at hs
  have hsum : (∑ n∈range (N+1),1/(n:ℂ)^s)=
      ∑ n∈range N,((n+1:ℕ):ℂ)^(-s) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_cpow hs0,div_zero,add_zero,one_div,cpow_neg]
  have hint : ‖s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖≤
      ‖s‖*(N:ℝ)^(-s.re)/s.re := by
    have hi := ZetaBnd_aux1b N hN hs (t := s.im)
    rw [s.re_add_im] at hi
    rw [norm_mul]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hi (norm_nonneg s)
  have hpower : ‖(-(N:ℂ)^(1-s))/(1-s)‖=(N:ℝ)^(1-s.re)/‖1-s‖ := by
    rw [norm_div,norm_neg]
    congr 1
    simpa only [Complex.sub_re,Complex.one_re,Complex.ofReal_natCast] using
      Complex.norm_cpow_eq_rpow_re_of_pos hNR (1-s)
  have hhalf : ‖(-(N:ℂ)^(-s))/2‖=(N:ℝ)^(-s.re)/2 := by
    rw [norm_div,norm_neg]
    simp only [Complex.norm_ofNat]
    congr 1
    simpa only [Complex.neg_re,Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hNR (-s)
  rw [← Zeta0EqZeta hN0 hs hs1,riemannZeta0,hsum]
  have heq : ((∑ n∈range N,((n+1:ℕ):ℂ)^(-s))+
      (-(N:ℂ)^(1-s))/(1-s)+(-(N:ℂ)^(-s))/2+
      s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1))-
      (∑ n∈range N,((n+1:ℕ):ℂ)^(-s)) =
      ((-(N:ℂ)^(1-s))/(1-s)+(-(N:ℂ)^(-s))/2)+
        s*∫ x in Set.Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [hpower,hhalf])) hint)
theorem halasz_hurwitz_cutoff {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1)
    {s : ℂ} (hs : 0< s.re) (hs1 : s≠1) {N : ℕ} (hN : 1≤ N) :
    ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
      (∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))‖≤
      (N:ℝ)^(1-s.re)/‖1-s‖+(N:ℝ)^(-s.re)/2+
        2*‖s‖*(N:ℝ)^(-s.re)/s.re := by
  apply (halasz_hurwitz_cutoff_transfer ha hs hN (halasz_zeta_cutoff hs hs1 hN)).trans_eq
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
lemma halasz_cutoff_remainder {N E : ℝ} (hE : 1≤ E)
    (hNlo : E^2≤ N) (hNhi : N≤4*E^2) {s : ℂ}
    (hσ : 2/3≤ s.re) (hσhi : s.re≤2) (ht : |s.im|=E) :
    N^(1-s.re)/‖1-s‖+N^(-s.re)/2+2*‖s‖*N^(-s.re)/s.re≤15 := by
  have hE0 : 0< E := by linarith
  have hN : 1≤ N := by nlinarith
  have hN0 : 0< N := by linarith
  have hσ0 : 0< s.re := by linarith
  have hden : E≤‖1-s‖ := by
    have hh := Complex.abs_im_le_norm (1-s)
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,abs_neg,ht] using hh
  have hden0 : 0<‖1-s‖ := hE0.trans_le hden
  have hnorm : ‖s‖≤3*E := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hσ0.le,ht] at hh
    linarith
  have hrootlo : E≤ Real.sqrt N := (Real.le_sqrt hE0.le hN0.le).mpr hNlo
  have hroothi : Real.sqrt N≤2*E := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hneg : N^(-s.re)≤1/E := by
    calc
      _ ≤ N^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = 1/Real.sqrt N := by rw [Real.rpow_neg hN0.le,← Real.sqrt_eq_rpow]; simp only [one_div]
      _ ≤ _ := one_div_le_one_div_of_le hE0 hrootlo
  have hpos : N^(1-s.re)≤2*E := by
    calc
      _ ≤ N^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
      _ ≤ _ := hroothi
  have hfirst : N^(1-s.re)/‖1-s‖≤2 := by
    apply (div_le_iff₀ hden0).mpr
    linarith
  have hsecond : N^(-s.re)/2≤1/2 := by
    have hh : 1/E≤1 := (div_le_one hE0).mpr hE
    linarith
  have hthird : 2*‖s‖*N^(-s.re)/s.re≤12 := by
    apply (div_le_iff₀ hσ0).mpr
    have hmul := mul_le_mul hnorm hneg (Real.rpow_nonneg hN0.le _) (by positivity : 0≤3*E)
    have heq : (3*E)*(1/E)=3 := by field_simp
    rw [heq] at hmul
    linarith
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex HurwitzZeta Finset
theorem halasz_hurwitz_growth : ∃ A : ℝ, 1≤ A ∧ ∀ L : ℝ, 100≤ L →
    ∀ a∈Set.Icc (0:ℝ) 1, ∀ s : ℂ, 2/3≤ s.re → s.re≤2 →
    |s.im|=Real.exp L → max (1-s.re) 0≤4*L^(-(2/3:ℝ)) →
      ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s‖≤ A*(L+1)^7 := by
  obtain ⟨C,hC,hpoly⟩ := halasz_dyadic_dirichlet
  refine ⟨7*C+15,by linarith,?_⟩
  intro L hL a ha s hσ hσhi ht hδ
  let K := halaszDyadicCutoffDegree L
  let N := 2^K-1
  obtain ⟨hN,hKL,hKhi,hNlo,hNhi⟩ := halasz_dyadic_cutoff_bounds hL
  have hσ0 : 0< s.re := by linarith
  have hs1 : s≠1 := by
    intro hs1
    rw [hs1] at ht
    norm_num at ht
    exact (Real.exp_pos L).ne' ht.symm
  have hcut := halasz_hurwitz_cutoff ha hσ0 hs1 hN
  have hrem := halasz_cutoff_remainder
    (Real.one_le_exp_iff.mpr (by linarith : 0≤ L)) hNlo hNhi hσ hσhi ht
  have hp := hpoly K L (by linarith) hKL a ha s hσ ht hδ
  have hn : ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s‖≤
      15+((K:ℝ)+1)*C*(L+1)^6 := by
    calc
      _ = ‖(hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s))+
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖ := by congr 1; ring
      _ ≤ ‖hurwitzZeta (a:UnitAddCircle) s-mrtHurwitzFirstTerm a s-
          ∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖+
          ‖∑ n∈range N,(((n+1:ℕ):ℝ)+a:ℂ)^(-s)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hcut.trans hrem) hp
  have hK : (K:ℝ)+1≤7*(L+1) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0≤ C*(L+1)^6)
  have hone : 1≤(L+1)^7 := one_le_pow₀ (by linarith)
  apply hn.trans
  have heq : (L+1)^7=(L+1)^6*(L+1) := by ring
  rw [heq] at hone ⊢
  nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter Complex HurwitzZeta
theorem mrt_weak_hurwitz_growth : MRTWeakHurwitzGrowthInput := by
  obtain ⟨A,hA,hgrowth⟩ := halasz_hurwitz_growth
  have hrsmall : ∀ᶠ x : ℝ in atTop, x^(-(2/3:ℝ))≤ 1/5 := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).eventually
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/5))
    exact hh.mono (fun _ hx => hx.le)
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 hrsmall
  let B := max M₀ (max 100 (128*A))
  have hB100 : 100≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBA : 128*A≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBM : M₀≤ B := le_max_left _ _
  refine ⟨8,Real.exp B+3,by norm_num,by positivity,?_⟩
  intro t ht a ha s hσ hσhi hsim
  let M := mrtVKLog t
  have hM : B≤ M := by
    have hh : Real.exp B≤|t|+3 := by linarith
    have hl := Real.log_le_log (Real.exp_pos B) hh
    simpa only [Real.log_exp,M,mrtVKLog] using hl
  have hM100 : 100≤ M := hB100.trans hM
  have hM0 : 0 < M := by linarith
  have hR : mrtVKRadius t≤ 1/5 := by
    change M^(-(2/3:ℝ))≤ 1/5
    exact hM₀ M (hBM.trans hM)
  have hR0 : 0 < mrtVKRadius t := by
    change 0 < M^(-(2/3:ℝ))
    exact Real.rpow_pos_of_pos hM0 _
  have hupper : |s.im|≤|t|+3 := by
    have hh : |s.im|≤|t|+|s.im-t| := by
      calc
        _ = |t+(s.im-t)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  have hlower : Real.exp B≤|s.im| := by
    have hh : |t|≤|s.im|+|s.im-t| := by
      calc
        _ = |s.im+(t-s.im)| := by congr 1; ring
        _ ≤ |s.im|+|t-s.im| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    linarith
  have him0 : 0 < |s.im| := (Real.exp_pos B).trans_le hlower
  let L := Real.log |s.im|
  have hL : B≤ L := by
    have hh := Real.log_le_log (Real.exp_pos B) hlower
    simpa only [Real.log_exp,L] using hh
  have hL100 : 100≤ L := hB100.trans hL
  have hL0 : 0 < L := by linarith
  have hLM : L≤ M := Real.log_le_log him0 hupper
  have hδ : max (1-s.re) 0≤4*L^(-(2/3:ℝ)) := by
    have hδR : max (1-s.re) 0≤ mrtVKRadius t := max_le_iff.mpr ⟨by linarith,hR0.le⟩
    have hRL : mrtVKRadius t≤ L^(-(2/3:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hLM (by norm_num)
    have hn : 0≤ L^(-(2/3:ℝ)) := Real.rpow_nonneg hL0.le _
    linarith
  have hg := hgrowth L hL100 a ha s (by linarith) (by linarith)
    (Real.exp_log him0).symm hδ
  apply hg.trans
  have hsize : L+1≤2*M := by linarith
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0≤ L+1) hsize 7) (by linarith : 0≤ A)
  have hcoef : 128*A≤ M := hBA.trans hM
  have hm7 : 0≤ M^7 := pow_nonneg hM0.le _
  have hh := mul_le_mul_of_nonneg_right hcoef hm7
  change A*(L+1)^7≤ M^(8:ℝ)
  rw [Real.rpow_ofNat,show M^8=M^7*M from pow_succ M 7]
  norm_num only [mul_pow] at hp
  nlinarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
noncomputable def mrtVKWeight (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (q : ℝ) + Real.log (mrtVKLog t)
lemma mrt_moving_growth_budget {x H C : ℝ} (hx : 1 ≤ x) (hH : 1 ≤ H) (hC : 0 < C) :
    x * (x ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ) ≤
      Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHC : 1 ≤ H ^ C := Real.one_le_rpow hH hC.le
  have hx3 : x ≤ x ^ 3 := by
    have hm := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x * (x + 1) by positivity)
    nlinarith only [hm]
  have hx30 : 0 ≤ x ^ 3 := pow_nonneg hx0.le _
  have ha : x * (x ^ 2 + H ^ C) ≤ 2 * x ^ 3 * H ^ C := by
    have ha1 := mul_le_mul_of_nonneg_left hHC hx30
    have ha2 := mul_le_mul_of_nonneg_right hx3 (Real.rpow_nonneg hH0.le C)
    nlinarith only [ha1, ha2]
  have hxpow : x ^ 3 ≤ x ^ (C + 4) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith
  have hHpow : H ^ (C + 2 / 3) ≤ H ^ (C + 4) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hE : 2 ≤ Real.exp (C + 4) := by linarith [Real.add_one_le_exp (C + 4)]
  have he : Real.exp ((C + 4) * (1 + Real.log x + Real.log H)) =
      Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hH0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (2 * x ^ 3 * H ^ C) * H ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hH0.le _)
    _ = 2 * x ^ 3 * H ^ (C + 2 / 3) := by rw [Real.rpow_add hH0]; ring
    _ ≤ Real.exp (C + 4) * x ^ (C + 4) * H ^ (C + 4) := by
      exact mul_le_mul (mul_le_mul hE hxpow hx30 (Real.exp_nonneg _)) hHpow
        (Real.rpow_nonneg hH0.le _) (by positivity)
    _ = _ := he.symm
lemma mrt_VKWeight_ge_one {q : ℕ} [NeZero q] {t : ℝ} (hH : 1 ≤ mrtVKLog t) :
    1 ≤ mrtVKWeight q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold mrtVKWeight
  linarith [Real.log_nonneg hq, Real.log_nonneg hH]
theorem MRTWeakHurwitzGrowthInput.normalized_disk (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T r₀ : ℝ, 0 < C ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog t → mrtVKRadius t ≤ r₀ →
      ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
      ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction χ (mrtVKRadius t) t z‖ ≤
          Real.exp (C * mrtVKWeight q t) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h.character_disk
  obtain ⟨r₀, hr₀, _, hi⟩ := mrt_moving_center_inverse
  refine ⟨C + 4, T, min r₀ (1 / 5), by linarith, hT,
    lt_min hr₀ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht hH hr q _ χ
  have hH0 : 0 < mrtVKLog t := zero_lt_one.trans_le hH
  have hrpos : 0 < mrtVKRadius t := Real.rpow_pos_of_pos hH0 _
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hpoint := hg t ht (hr.trans (min_le_right _ _)) q χ
  have hinv := hi (mrtVKRadius t) hrpos (hr.trans (min_le_left _ _)) q χ t
  have hbudget := mrt_moving_growth_budget hq hH hC
  have hrinv : (mrtVKRadius t)⁻¹ = (mrtVKLog t) ^ (2 / 3 : ℝ) := by
    rw [mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  have hprod : ((q : ℝ) * ((q : ℝ) ^ 2 + (mrtVKLog t) ^ C)) /
      mrtVKRadius t ≤ Real.exp ((C + 4) * mrtVKWeight q t) := by
    rw [div_eq_mul_inv, hrinv]
    exact hbudget
  apply mrt_moving_LFunction_growth χ (by positivity)
    (fun z hz => hpoint z (by
      have hh : ‖z‖ ≤ 15 / 16 := by simpa using hz
      linarith))
    hinv
  simpa only [← div_eq_mul_inv, one_div] using hprod
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
lemma mrt_VKLog_pos (t : ℝ) : 0 < mrtVKLog t :=
  Real.log_pos (by linarith [abs_nonneg t])
lemma mrt_VKLog_double (t : ℝ) : mrtVKLog t ≤ mrtVKLog (2 * t) := by
  apply Real.log_le_log (by positivity : 0 < |t| + 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg t]
lemma mrt_VKRadius_double (t : ℝ) : mrtVKRadius (2 * t) ≤ mrtVKRadius t := by
  exact Real.rpow_le_rpow_of_nonpos (mrt_VKLog_pos t) (mrt_VKLog_double t) (by norm_num)
lemma mrt_moving_shifted_region {r R v t : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hshift : 3 * r + |v - t| ≤ 3 * R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - R ≤ (mrtMovingPoint r v z).re ∧
      (mrtMovingPoint r v z).re ≤ 1 + 5 * R ∧
      |(mrtMovingPoint r v z).im - t| ≤ 3 * R := by
  have hreg := mrt_moving_point_region (t := v) hr hz
  refine ⟨by linarith [hreg.1], by linarith [hreg.2.1], ?_⟩
  calc
    _ = |((mrtMovingPoint r v z).im - v) + (v - t)| := by congr 1; ring
    _ ≤ |(mrtMovingPoint r v z).im - v| + |v - t| := abs_add_le _ _
    _ ≤ 3 * r + |v - t| := add_le_add_left hreg.2.2 _
    _ ≤ _ := hshift
theorem MRTWeakHurwitzGrowthInput.local_disks (h : MRTWeakHurwitzGrowthInput) :
    ∃ D T r₀ : ℝ, 1 ≤ D ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog (2 * t) →
        mrtVKRadius (2 * t) / 16 ≤ r₀ →
        ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
        ∀ v : ℝ, |v - t| ≤ 3 * (mrtVKRadius (2 * t) / 16) →
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖mrtMovingLFunction χ (mrtVKRadius (2 * t) / 16) v z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖mrtMovingLFunction (χ ^ 2) (mrtVKRadius (2 * t) / 16) (2 * v) z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  obtain ⟨r₀, hr₀, _, hi⟩ := mrt_moving_center_inverse
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨C + 4 + Real.log 16, T, min r₀ (1 / 5), by linarith, hT,
    lt_min hr₀ (by norm_num), min_le_right _ _, ?_⟩
  intro t ht hH hr q _ χ v hv
  let H := mrtVKLog (2 * t)
  let r := mrtVKRadius (2 * t) / 16
  let A := (q : ℝ) * ((q : ℝ) ^ 2 + H ^ C)
  have hH0 : 0 < H := mrt_VKLog_pos (2 * t)
  have hrp : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrsmall : r ≤ 1 / 5 := hr.trans (min_le_right _ _)
  have hrR2 : r ≤ mrtVKRadius (2 * t) := by
    have hR : 0 < mrtVKRadius (2 * t) := Real.rpow_pos_of_pos hH0 _
    dsimp [r]
    linarith
  have hrR : r ≤ mrtVKRadius t := hrR2.trans (mrt_VKRadius_double t)
  have ht2 : T ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hraw (ψ : DirichletCharacter ℂ q) (w u : ℝ)
      (hu : T ≤ |u|) (hru : r ≤ mrtVKRadius u)
      (hshift : 3 * r + |w - u| ≤ 3 * mrtVKRadius u)
      (hHu : mrtVKLog u ≤ H) :
      ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖DirichletCharacter.LFunction ψ (mrtMovingPoint r w z)‖ ≤ A := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by
      have hh : ‖z‖ ≤ 15 / 16 := by simpa using hz
      linarith
    have hreg := mrt_moving_shifted_region hrp.le hru hshift hzn
    have hown := mrt_moving_point_region (t := w) hrp.le hzn
    apply mrt_character_of_hurwitz_growth ψ (by linarith [hown.1])
      (by linarith [hown.2.1])
    intro a ha
    exact (hg u hu a ha _ hreg.1 hreg.2.1 hreg.2.2).trans
      (Real.rpow_le_rpow (mrt_VKLog_pos u).le hHu hC.le)
  have hraw1 := hraw χ v t ht hrR (by
    change |v - t| ≤ 3 * r at hv
    have hRR := mrt_VKRadius_double t
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith) (mrt_VKLog_double t)
  have hshift2 : 3 * r + |2 * v - 2 * t| ≤ 3 * mrtVKRadius (2 * t) := by
    have he : 2 * v - 2 * t = 2 * (v - t) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |v - t| ≤ 3 * r at hv
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith
  have hraw2 := hraw (χ ^ 2) (2 * v) (2 * t) ht2 hrR2 hshift2 le_rfl
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget := mrt_moving_growth_budget hq hH hC
  have hrinv : r⁻¹ = 16 * H ^ (2 / 3 : ℝ) := by
    change (mrtVKRadius (2 * t) / 16)⁻¹ = _
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  have hprod : A * (1 / r) ≤
      Real.exp ((C + 4 + Real.log 16) * mrtVKWeight q (2 * t)) := by
    rw [one_div, hrinv]
    calc
      _ = 16 * ((q : ℝ) * ((q : ℝ) ^ 2 + H ^ C) * H ^ (2 / 3 : ℝ)) := by dsimp [A]; ring
      _ ≤ 16 * Real.exp ((C + 4) * mrtVKWeight q (2 * t)) := by
        exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = Real.exp (Real.log 16 + (C + 4) * mrtVKWeight q (2 * t)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hl16 (sub_nonneg.mpr hw)])
  constructor
  · exact mrt_moving_LFunction_growth χ (by dsimp [A]; positivity) hraw1
      (hi r hrp (hr.trans (min_le_left _ _)) q χ v) hprod
  · exact mrt_moving_LFunction_growth (χ ^ 2) (by dsimp [A]; positivity) hraw2
      (hi r hrp (hr.trans (min_le_left _ _)) q (χ ^ 2) (2 * v)) hprod
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators Classical
variable {q : ℕ} [NeZero q]
noncomputable def mrtMovingRealPoint (r σ : ℝ) : ℂ :=
  (((σ - 1 - 2 * r) / (3 * r) : ℝ) : ℂ)
lemma mrt_moving_real_point {r : ℝ} (hr : 0 < r) (t σ : ℝ) :
    mrtMovingPoint r t (mrtMovingRealPoint r σ) = (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold mrtMovingPoint mrtMovingRealPoint
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrC]
  ring
lemma mrt_moving_real_point_norm {r σ : ℝ} (hr : 0 < r)
    (hσ : 1 - r / 4 ≤ σ) (hσ2 : σ ≤ 1 + r) :
    ‖mrtMovingRealPoint r σ‖ ≤ 3 / 4 := by
  rw [mrtMovingRealPoint, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
lemma mrt_moving_zero_physical (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t ρ) = 0 := by
  exact (div_eq_zero_iff.mp hρ.2).resolve_right (mrt_moving_point_center_ne_zero χ hr t)
lemma mrt_moving_zero_re (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) : ρ.re < -(2 / 3 : ℝ) := by
  have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hn := mrt_moving_point_ne_one hr ht (hρn.trans (by norm_num))
  have hzero := mrt_moving_zero_physical χ hr hρ
  by_contra! hh
  have hσ : 1 ≤ (mrtMovingPoint r t ρ).re := by
    simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    nlinarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hσ hzero
lemma mrt_moving_zero_term_nonneg (χ : DirichletCharacter ℂ q)
    {r t σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t)) :
    0 ≤ (((analyticOrderAt (mrtMovingLFunction χ r t) ρ).toNat : ℂ) /
      (mrtMovingRealPoint r σ - ρ)).re := by
  have hh := mrt_moving_zero_re χ hr ht hρ
  have hd : 0 ≤ (mrtMovingRealPoint r σ - ρ).re := by
    simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re]
    have hfrac : -(2 / 3 : ℝ) ≤ (σ - 1 - 2 * r) / (3 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
      nlinarith
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem mrt_moving_neg_logderiv [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        mrtCharacterLogDerivativeConstant * B / (3 * r) := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (mrtMovingRealPoint r σ) ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have he := mrt_disk_logderiv f hf h0 hB hg hz hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs : 0 ≤ ∑ ρ ∈ (mrtDiskZeros_finite f hf h0).toFinset,
      (((analyticOrderAt f ρ).toNat : ℂ) / (mrtMovingRealPoint r σ - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact mrt_moving_zero_term_nonneg χ hr ht hσ
      ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [mrt_moving_logderiv_eq χ hr ht (hz.trans (by norm_num)) hn,
    mrt_moving_real_point hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
  nlinarith only [hlow, hs]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators Classical
lemma mrt_disk_zero_multiplicity (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros f) :
    1 ≤ (analyticOrderAt f ρ).toNat := by
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
variable {q : ℕ} [NeZero q]
lemma mrt_moving_real_zero_mem (χ : DirichletCharacter ℂ q)
    {r t β : ℝ} (hr : 0 < r) (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    mrtMovingRealPoint r β ∈ mrtDiskZeros (mrtMovingLFunction χ r t) := by
  refine ⟨?_, ?_⟩
  · have hn := mrt_moving_real_point_norm hr hβ (show β ≤ 1 + r by linarith)
    simpa using hn.trans (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)
  · change DirichletCharacter.LFunction χ
      (mrtMovingPoint r t (mrtMovingRealPoint r β)) / _ = 0
    rw [mrt_moving_real_point hr, hz, zero_div]
lemma mrt_moving_selected_zero_sum (χ : DirichletCharacter ℂ q)
    {r t σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 * r) / (σ - β) ≤
      ∑ ρ ∈ (mrtDiskZeros_finite (mrtMovingLFunction χ r t)
        (mrt_moving_LFunction_analytic χ hr ht) (mrt_moving_LFunction_zero χ hr t)).toFinset,
        (((analyticOrderAt (mrtMovingLFunction χ r t) ρ).toNat : ℂ) /
          (mrtMovingRealPoint r σ - ρ)).re := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  let w := mrtMovingRealPoint r β
  have hw : w ∈ mrtDiskZeros f := mrt_moving_real_zero_mem χ hr hβ hβ1 hz
  have hm := mrt_disk_zero_multiplicity f hf h0 hw
  have hd : 0 < σ - β := by linarith
  have h3 : 0 < 3 * r := by positivity
  have hdiff : mrtMovingRealPoint r σ - w = (((σ - β) / (3 * r) : ℝ) : ℂ) := by
    dsimp [w, mrtMovingRealPoint]
    push_cast
    ring
  have hterm : (3 * r) / (σ - β) ≤
      (((analyticOrderAt f w).toNat : ℂ) / (mrtMovingRealPoint r σ - w)).re := by
    rw [hdiff]
    change (3 * r) / (σ - β) ≤
      ((((analyticOrderAt f w).toNat : ℝ) : ℂ) / (((σ - β) / (3 * r) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((σ - β) / (3 * r)) := by field_simp [hr.ne', hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) (div_pos hd h3).le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => mrt_moving_zero_term_nonneg χ hr ht hσ
      ((mrtDiskZeros_finite f hf h0).mem_toFinset.mp hρ))
    ((mrtDiskZeros_finite f hf h0).mem_toFinset.mpr hw))
theorem mrt_moving_neg_logderiv_of_zero [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (σ - β) := by
  let f := mrtMovingLFunction χ r t
  have hf := mrt_moving_LFunction_analytic χ hr ht
  have h0 := mrt_moving_LFunction_zero χ hr t
  have hzn := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (mrtMovingRealPoint r σ) ≠ 0 :=
    div_ne_zero hn (mrt_moving_point_center_ne_zero χ hr t)
  have he := mrt_disk_logderiv f hf h0 hB hg hzn hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs := mrt_moving_selected_zero_sum χ hr ht hσ hβ hβ1 hz
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [mrt_moving_logderiv_eq χ hr ht (hzn.trans (by norm_num)) hn,
    mrt_moving_real_point hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  have h3 : 0 < 3 * r := by positivity
  have hdist : σ - β ≠ 0 := ne_of_gt (by linarith)
  have heq : mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (σ - β) =
      (mrtCharacterLogDerivativeConstant * B - (3 * r) / (σ - β)) / (3 * r) := by
    field_simp [hr.ne', hdist]
  rw [heq]
  apply (le_div_iff₀ h3).mpr
  nlinarith only [hlow, hs]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Finset Filter
open scoped Classical Topology
noncomputable def mrtPrincipalEulerFactor (p : ℕ) (s : ℂ) : ℂ :=
  1-(p:ℂ)^(-s)
lemma mrt_principal_factor_cpow_norm {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : ‖(p:ℂ)^(-s)‖≤1/(p:ℝ) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
  calc
    _ ≤ (p:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp.one_le) (by linarith)
    _ = _ := by rw [Real.rpow_neg_one,one_div]
lemma mrt_principal_factor_norm_ge {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : (1/2:ℝ)≤‖mrtPrincipalEulerFactor p s‖ := by
  have hh := norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-s))
  have hb := mrt_principal_factor_cpow_norm hp hs
  have hi : 1/(p:ℝ)≤1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
  simp only [norm_one] at hh
  change _≤‖1-(p:ℂ)^(-s)‖
  linarith
lemma mrt_principal_factor_ne_zero {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : mrtPrincipalEulerFactor p s≠0 := by
  have hh := mrt_principal_factor_norm_ge hp hs
  intro he
  rw [he,norm_zero] at hh
  norm_num at hh
lemma mrt_principal_factor_hasDeriv {p : ℕ} (hp : p≠0) (s : ℂ) :
    HasDerivAt (mrtPrincipalEulerFactor p) ((p:ℂ)^(-s)*Complex.log p) s := by
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp
  have hh := (hasDerivAt_id s).neg.const_cpow (c := (p:ℂ)) (Or.inl hpC)
  change HasDerivAt (fun z => 1-(p:ℂ)^(-z)) _ s
  convert! hh.const_sub (1:ℂ) using 1 <;> simp
lemma mrt_principal_factor_logderiv_norm {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) :
    ‖logDeriv (mrtPrincipalEulerFactor p) s‖≤ Real.log (p:ℝ) := by
  have hl : 0≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hlog : ‖Complex.log (p:ℂ)‖=Real.log (p:ℝ) := by
    rw [← Complex.ofReal_natCast,←Complex.ofReal_log (Nat.cast_nonneg p),
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  have hd := mrt_principal_factor_norm_ge hp hs
  have hn := mrt_principal_factor_cpow_norm hp hs
  have hi : 1/(p:ℝ)≤‖mrtPrincipalEulerFactor p s‖ :=
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)).trans hd
  rw [logDeriv_apply,(mrt_principal_factor_hasDeriv hp.ne_zero s).deriv,
    norm_div,norm_mul,hlog]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hd)).mpr
  calc
    _ ≤ (1/(p:ℝ))*Real.log (p:ℝ) := mul_le_mul_of_nonneg_right hn hl
    _ ≤ ‖mrtPrincipalEulerFactor p s‖*Real.log (p:ℝ) :=
      mul_le_mul_of_nonneg_right hi hl
    _ = _ := by ring
lemma mrt_prime_factor_log_sum {q : ℕ} (hq : q≠0) :
    (∑ p∈q.primeFactors,Real.log (p:ℝ))≤ Real.log (q:ℝ) := by
  have hp (p : ℕ) (hp : p∈q.primeFactors) : (0:ℝ)< p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hprod : (0:ℝ)<∏ p∈q.primeFactors,(p:ℝ) := prod_pos hp
  have hle : (∏ p∈q.primeFactors,(p:ℝ))≤(q:ℝ) := by
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) q.prod_primeFactors_dvd
    simpa only [Nat.cast_prod] using
      (Nat.cast_le.mpr hh : ((∏ p∈q.primeFactors,p : ℕ):ℝ)≤(q:ℝ))
  rw [← Real.log_prod (fun p hp' => (hp p hp').ne')]
  exact Real.log_le_log hprod hle
theorem mrt_principal_logderiv {q : ℕ} [NeZero q] {s : ℂ} (hs : 1< s.re) :
    logDeriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s =
      (∑ p∈q.primeFactors,logDeriv (mrtPrincipalEulerFactor p) s)+
        logDeriv riemannZeta s := by
  let e : ℂ→ℂ := fun z => ∏ p∈q.primeFactors,mrtPrincipalEulerFactor p z
  have he (p : ℕ) (hp : p∈q.primeFactors) : mrtPrincipalEulerFactor p s≠0 :=
    mrt_principal_factor_ne_zero (Nat.prime_of_mem_primeFactors hp) hs.le
  have hd (p : ℕ) (hp : p∈q.primeFactors) :
      DifferentiableAt ℂ (mrtPrincipalEulerFactor p) s :=
    (mrt_principal_factor_hasDeriv (Nat.prime_of_mem_primeFactors hp).ne_zero s).differentiableAt
  have hene : e s≠0 := prod_ne_zero_iff.mpr he
  have hed : DifferentiableAt ℂ e s := DifferentiableAt.fun_finsetProd hd
  have hs1 : s≠1 := by intro h; rw [h] at hs; norm_num at hs
  have heq : DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) =ᶠ[𝓝 s]
      fun z => e z*riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hh := (logDeriv_congr_nhds heq).self_of_nhds
  rw [logDeriv_mul s hene (riemannZeta_ne_zero_of_one_le_re hs.le)
    hed (differentiableAt_riemannZeta hs1)] at hh
  have hprod : logDeriv e s=∑ p∈q.primeFactors,logDeriv (mrtPrincipalEulerFactor p) s :=
    logDeriv_prod he hd
  rw [hprod] at hh
  exact hh
theorem mrt_principal_logderiv_error {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1< s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s-
      logDeriv riemannZeta s‖≤ Real.log (q:ℝ) := by
  rw [mrt_principal_logderiv hs,add_sub_cancel_right]
  calc
    _ ≤ ∑ p∈q.primeFactors,‖logDeriv (mrtPrincipalEulerFactor p) s‖ := norm_sum_le _ _
    _ ≤ ∑ p∈q.primeFactors,Real.log (p:ℝ) :=
      sum_le_sum (fun p hp => mrt_principal_factor_logderiv_norm
        (Nat.prime_of_mem_primeFactors hp) hs.le)
    _ ≤ _ := mrt_prime_factor_log_sum (NeZero.ne q)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction
open scoped BigOperators Classical
variable {q : ℕ}
noncomputable def mrtCharacterMangoldtTwist (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
lemma mrtCharacter_three_four_one_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith
lemma mrtCharacter_phase_norm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma mrtCharacter_twisted_phase_norm (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, mrtCharacter_phase_norm n hn t, mul_one]
  exact χ.norm_le_one _
lemma mrtCharacter_real_mangoldt_term (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]
lemma mrtCharacter_twisted_mangoldt_term (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (mrtCharacterMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [mrtCharacterMangoldtTwist, Complex.ofReal_mul]
  ring
lemma mrtCharacter_double_phase (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]
lemma mrtCharacter_mangoldt_term_positivity (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (mrtCharacterMangoldtTwist χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (mrtCharacterMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [mrtCharacter_real_mangoldt_term σ n hn,
    mrtCharacter_twisted_mangoldt_term χ σ t n hn,
    mrtCharacter_twisted_mangoldt_term (χ ^ 2) σ (2 * t) n hn,
    mrtCharacter_double_phase]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := mrtCharacter_three_four_one_nonneg (mrtCharacter_twisted_phase_norm χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]
theorem mrtCharacter_mangoldt_series_positivity (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (mrtCharacterMangoldtTwist χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (mrtCharacterMangoldtTwist (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (mrtCharacter_mangoldt_term_positivity χ σ t)
lemma mrtCharacter_twisted_series_logderiv [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (mrtCharacterMangoldtTwist χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
theorem mrtCharacter_logderiv_positivity [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv riemannZeta) (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := mrtCharacter_mangoldt_series_positivity χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    mrtCharacter_twisted_series_logderiv χ (by simpa using hσ),
    mrtCharacter_twisted_series_logderiv (χ ^ 2) (by simpa using hσ)] at h
  exact h
end TwoPointCorrelations
end OAI
namespace Erdos970
open scoped BigOperators Topology
open Real _root_.Set Filter Topology MeasureTheory
open scoped BigOperators Topology
open Metric _root_.Set Filter Asymptotics BigOperators
noncomputable def logDerivZeta (s : ℂ) : ℂ := (deriv riemannZeta) s / riemannZeta s
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
lemma Z0bound_aux :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -((deriv riemannZeta) / riemannZeta) ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := by
  let F := fun s : ℂ => -((deriv riemannZeta) / riemannZeta) s - (s - 1)⁻¹
  have h_F_bigO : F =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
    have h_fun_eq : F = (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) := by
      ext s
      simp only [F, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, neg_div]
    rw [h_fun_eq]
    exact riemannZetaLogDerivResidueBigO
  let u := fun (delta : ℝ) => (1 : ℂ) + delta
  have h_tendsto : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝[≠] 1) := by
    apply tendsto_inf.mpr
    constructor
    ·                                     
      have h_cont : Continuous u := continuous_const.add continuous_ofReal
      have h_tendsto_nhds : Tendsto u (𝓝 0) (𝓝 (u 0)) := h_cont.continuousAt.tendsto
      simp only [u, Complex.ofReal_zero, add_zero] at h_tendsto_nhds
      exact h_tendsto_nhds.mono_left nhdsWithin_le_nhds
    ·                                                  
      simp
      filter_upwards [self_mem_nhdsWithin] with delta h_delta_pos
      simp only [u]
      refine add_ne_left.mpr ?_
      rw [Complex.ofReal_ne_zero]
      exact ne_of_gt h_delta_pos
  have h_comp := h_F_bigO.comp_tendsto h_tendsto
  convert! h_comp using 1
  ext delta
  simp only [F, u, Function.comp_apply, Pi.div_apply]
  rw [inv_eq_one_div]
  aesop
  all_goals rfl
lemma Z0bound :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := Z0bound_aux
end Erdos970
namespace Erdos970
lemma lem_Z2bound [Fact ZetaDouble] :
  ∃ C > 1,
     ∀ t : ℝ, 2 < |t| →
      ∀ δ, 0 < δ ∧ δ < 1 →
        (-(logDerivZeta ((1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I))).re
          ≤ C * Real.log (abs t + 2) := Fact.out (p := ZetaDouble)
lemma Z0boundRe :
Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) (fun _ => (1 : ℝ)) := by
  have h := Z0bound
  have h_eq : (fun (delta : ℝ) => (- (logDerivZeta ((1 : ℂ) + delta))).re - (1 / delta)) =
              (fun (delta : ℝ) => (-logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))).re) := by
    ext delta
    rw [Complex.sub_re, Complex.neg_re]
    have : (1 / (delta : ℂ)).re = 1 / delta := by
      rw [Complex.div_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [Complex.normSq_ofReal]
    rw [this]
  rw [h_eq]
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc] with delta h_delta
  have : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  rw [this] at h_delta
  have : ‖(1 : ℝ)‖ = (1 : ℝ) := by simp
  rw [this]
  exact le_trans (Complex.abs_re_le_norm _) h_delta
lemma uniform_bound_Z0 : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → (- (logDerivZeta ((1 : ℂ) + δ))).re ≤ 1 / δ + C0 := by
  let f : ℝ → ℝ := fun δ => (- (logDerivZeta ((1 : ℂ) + δ))).re - (1 / δ)
  have hO := Z0boundRe
  rcases (Asymptotics.isBigO_iff).1 hO with ⟨c, hc⟩
  have h1norm : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c := by
    have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ‖f δ‖ ≤ c * ‖(1 : ℝ)‖ := hc
    refine this.mono ?_
    intro δ hδ
    simpa using (by simpa using hδ)
  rcases (Filter.eventually_iff_exists_mem).1 h1norm with ⟨S, hS_in, hS_bound⟩
  rcases (mem_nhdsGT_iff_exists_Ioc_subset).1 hS_in with ⟨δ0, hδ0pos, hIoc_sub_S⟩
  refine ⟨δ0, hδ0pos, max c 0, le_max_right _ _, ?_⟩
  intro δ hδpos hδlt
  have hδ_in_S : δ ∈ S := hIoc_sub_S ⟨hδpos, le_of_lt hδlt⟩
  have hnorm_le_c : ‖f δ‖ ≤ c := hS_bound δ hδ_in_S
  have hnorm_le_C0 : ‖f δ‖ ≤ max c 0 := le_trans hnorm_le_c (le_max_left _ _)
  have h_upper : f δ ≤ max c 0 := by
    have : |f δ| ≤ max c 0 := by simpa [Real.norm_eq_abs] using hnorm_le_C0
    exact (abs_le.mp this).2
  have := (sub_le_iff_le_add).1 h_upper
  simpa [f, add_comm] using this
lemma Z0bound_const [Fact ZetaOrigin] :
  ∃ C > 1, ∀ (δ : ℝ) (_hδ : δ > 0),
    ‖ -logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))‖ ≤ C := Fact.out (p := ZetaOrigin)
lemma lem_term_real_nonneg (n : ℕ) (σ : ℝ) (_hσ : 1 < σ) : ∃ r ≥ (0:ℝ), ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r : ℂ) := by
  let r : ℝ := (ArithmeticFunction.vonMangoldt n) / ((n : ℝ) ^ σ)
  refine ⟨r, ?_, ?_⟩
  ·                                                                                      
    have hbase_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hden_nonneg : 0 ≤ (n : ℝ) ^ σ := by
      simpa using (Real.rpow_nonneg hbase_nonneg σ)
    have hv_nonneg : 0 ≤ (ArithmeticFunction.vonMangoldt n) := by
      simp
    have : 0 ≤ (ArithmeticFunction.vonMangoldt n) * ((n : ℝ) ^ σ)⁻¹ :=
      mul_nonneg hv_nonneg (inv_nonneg.mpr hden_nonneg)
    simpa [r, div_eq_mul_inv] using this
  ·                                            
    have hbase_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hden_eq : (((n : ℝ) ^ σ : ℝ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
      simpa using (Complex.ofReal_cpow (x := (n : ℝ)) (hx := hbase_nonneg) (y := σ))
    calc
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ)))
          = ((ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) := by
              simp [hden_eq.symm]
      _ = (((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) : ℝ) := by
              simp
      _ = (r : ℂ) := by rfl
lemma helper_norm_neg_logDeriv_eq_tsum_norm (σ : ℝ) (hσ : 1 < σ) :
  ‖- (deriv riemannZeta) (σ : ℂ) / riemannZeta (σ : ℂ)‖ =
    (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  classical
  let s : ℂ := (σ : ℂ)
  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  let u : ℕ → ℂ := fun n => LSeries.term f s n
  have hs_re : 1 < s.re := by simpa using! hσ
  have hsum_term : Summable (fun n : ℕ => LSeries.term f s n) := by
    simpa [f] using! (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs_re)
  have hsum_u : Summable u := hsum_term
  have hL_eq : (∑' n : ℕ, LSeries.term f s n) = - (deriv riemannZeta) s / riemannZeta s :=
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs_re)
  have hsum_eq : (∑' n, u n) = - (deriv riemannZeta) s / riemannZeta s := by
    simpa [u] using hL_eq
  have hterm_as_div : ∀ n,
      u n = ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) := by
    intro n; by_cases h0 : n = 0
    ·         
      subst h0; simp [u, LSeries.term, f, s]
    ·         
      simp [u, LSeries.term, f, s, h0]
  let r : ℕ → ℝ := fun n => Classical.choose (lem_term_real_nonneg n σ hσ)
  have hr_nonneg : ∀ n, 0 ≤ r n := by
    intro n; exact (Classical.choose_spec (lem_term_real_nonneg n σ hσ)).1
  have hr_cast : ∀ n,
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r n : ℂ) := by
    intro n; exact (Classical.choose_spec (lem_term_real_nonneg n σ hσ)).2
  have hr_eq' : ∀ n, u n = (r n : ℂ) := by
    intro n; simpa [hterm_as_div n] using (hr_cast n)
  have hsum_rc : Summable (fun n => (r n : ℂ)) := by
    simpa [u, hr_eq'] using hsum_u
  have hsum_r : Summable r := (Complex.summable_ofReal).1 hsum_rc
  have hsum_u_as_real : (∑' n, u n) = ((∑' n, r n) : ℝ) := by
    have hru : (fun n => (r n : ℂ)) = u := by
      funext n; symm; exact hr_eq' n
    have := (Complex.ofReal_tsum (L := SummationFilter.unconditional ℕ) (f := r))
    simpa [hru] using this.symm
  have hpoint_norm : (fun n : ℕ => ‖u n‖)
        = (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
    funext n; by_cases h0 : n = 0
    · subst h0; simp [u, LSeries.term, f, s]
    · simp [u, LSeries.term, f, s, h0]
  have hnorm_fun : (fun n : ℕ => ‖u n‖) = r := by
    funext n; simp [hr_eq' n, Complex.norm_real, abs_of_nonneg (hr_nonneg n)]
  have hsum_norm : Summable (fun n : ℕ => ‖u n‖) := by
    simpa [hnorm_fun] using hsum_r
  have hineq : ‖∑' n, u n‖ ≤ ∑' n, ‖u n‖ :=
    norm_tsum_le_tsum_norm (f := u) hsum_norm
  set S : ℝ := ∑' n, r n
  have hS_le : ‖((S : ℝ) : ℂ)‖ ≤ S := by
    simpa [S, hsum_u_as_real, hnorm_fun] using hineq
  have hS_nonneg : 0 ≤ S := by
    have habs_le : |S| ≤ S := by simpa [Complex.norm_real] using hS_le
    exact (abs_nonneg S).trans habs_le
  have h_left : ‖- (deriv riemannZeta) (σ : ℂ) / riemannZeta (σ : ℂ)‖
      = ‖∑' n, u n‖ := by
    have : - (deriv riemannZeta) s / riemannZeta s = ∑' n, u n := by simpa [hsum_u_as_real] using hsum_eq.symm
    simp [s, this]
  have h_mid : ‖∑' n, u n‖ = S := by
    have : ‖((S : ℝ) : ℂ)‖ = S := by simp [Complex.norm_real, abs_of_nonneg hS_nonneg]
    simpa [S, hsum_u_as_real] using this
  have h_right : (∑' n : ℕ, ‖u n‖) = S := by simp [S, hnorm_fun]
  calc
    ‖- (deriv riemannZeta) (σ : ℂ) / riemannZeta (σ : ℂ)‖
        = ‖∑' n, u n‖ := h_left
    _ = S := h_mid
    _ = (∑' n : ℕ, ‖u n‖) := h_right.symm
    _ = (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
          simp [hpoint_norm]
open _root_.Set Function Filter _root_.Complex _root_.Real
end Erdos970
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
lemma mrt_character_principal_neg_logderiv_re {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s).re ≤
        (-(deriv riemannZeta) s / riemannZeta s).re + Real.log (q : ℝ) := by
  have h := (Complex.abs_re_le_norm _).trans (mrt_principal_logderiv_error (q := q) hs)
  rw [Complex.sub_re] at h
  have := (abs_le.mp h).1
  simp only [logDeriv_apply] at this
  simp only [neg_div, Complex.neg_re]
  linarith
lemma mrt_character_square_logderiv_bound [Fact ZetaDouble] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (t delta : ℝ),
      2 < |t| → 0 < delta → delta < 1 →
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
          ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
            C * mrtCharacterHeight q t := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨Z, hZ, hzeta⟩ := Erdos970.lem_Z2bound
  have hZ0 : 0 < Z := zero_lt_one.trans hZ
  refine ⟨2 * C + Z + 1, by linarith, ?_⟩
  intro q _ χ t delta ht hd hd1
  have hH : 0 < mrtCharacterHeight q t := mrt_character_height_pos q t
  by_cases hχ : χ ^ 2 = 1
  · rw [hχ]
    let s : ℂ := ((1 + delta : ℝ) : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have hp := mrt_character_principal_neg_logderiv_re (q := q) hs
    have hz := hzeta t ht delta ⟨hd, hd1⟩
    have hpoint : s = (1 : ℂ) + (delta : ℂ) + 2 * (t : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    simp only [Erdos970.logDerivZeta, ← neg_div] at hz
    rw [← hpoint] at hz
    have hz' := mul_le_mul_of_nonneg_left (mrt_character_height_ge q t) hZ0.le
    have hq := mrt_character_log_modulus_le_height q t
    change _ ≤ (2 * C + Z + 1) * mrtCharacterHeight q t
    linarith [mul_pos hC hH]
  · have hc := (hchar q (χ ^ 2) hχ (2 * t) (1 + delta)
      (by linarith) (by linarith)).1
    have hm := mul_le_mul_of_nonneg_left (mrt_character_height_double q t) hC.le
    linarith [mul_pos hZ0 hH]
lemma mrt_character_zero_free_arithmetic {D H delta eps : ℝ}
    (hD : 0 < D) (hH : 0 < H) (hd : delta = 1 / (10 * D * H))
    (he : 0 ≤ eps) (heu : eps ≤ delta / 4) :
    3 / delta + D * H - 4 / (delta + eps) < 0 := by
  have hdp : 0 < delta := by rw [hd]; positivity
  have hde : 0 < delta + eps := by linarith
  have hinv : 16 / (5 * delta) ≤ 4 / (delta + eps) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * delta) hde).mpr
    nlinarith
  have heq : 3 / delta + D * H - 16 / (5 * delta) = -(D * H) := by
    rw [hd]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / delta + D * H - 4 / (delta + eps) ≤
      3 / delta + D * H - 16 / (5 * delta) := by linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))
theorem mrt_character_nonprincipal_high_zero_free [Fact ZetaDouble] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∃ T : ℝ, 2 < T ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (t beta : ℝ), T ≤ |t| →
      1 - c / mrtCharacterHeight q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨S, hS, hsquare⟩ := mrt_character_square_logderiv_bound
  obtain ⟨delta0, hd0, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + 4 * C + S + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  let T := Real.exp (1 + b / delta0) + 3
  have hT : 2 < T := by dsimp [T]; linarith [Real.exp_pos (1 + b / delta0)]
  refine ⟨b / 4, by positivity, T, hT, ?_⟩
  intro q _ χ hχ t beta ht hbeta hzero
  have ht2 : 2 < |t| := hT.trans_le ht
  let H := mrtCharacterHeight q t
  have hHlarge : 1 + b / delta0 < H := by
    apply lt_of_lt_of_le _ (mrt_character_height_ge q t)
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < |t| + 2)).mpr
    dsimp [T] at ht
    linarith
  have hH1 : 1 < H := by have := div_pos hb hd0; linarith
  have hH : 0 < H := zero_lt_one.trans hH1
  let delta := b / H
  have hd : 0 < delta := div_pos hb hH
  have hdsmall : delta ≤ b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : delta < 1 := by linarith
  have hdelta0 : delta < delta0 := by
    apply (div_lt_iff₀ hH).mpr
    have hm := (div_lt_iff₀ hd0).mp (show b / delta0 < H by linarith)
    simpa only [mul_comm] using hm
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / H ≤ beta at hbeta
    have heq : (b / 4) / H = (b / H) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hs := hsquare q χ t delta ht2 hd hd1
  have hz := hzeta delta hd hdelta0
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + delta) (by linarith) t
  have hpoint : ((1 + delta : ℝ) : ℂ) = (1 : ℂ) + (delta : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + (4 * C + S) * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpos : 0 ≤ 3 / delta + D * H - 4 / (delta + eps) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / delta + Z) +
        4 * (C * mrtCharacterHeight q t - 1 / (delta + eps)) +
        S * mrtCharacterHeight q t =
        3 / delta + (3 * Z + (4 * C + S) * H) - 4 / (delta + eps) := by
      dsimp only [H]
      ring
    rw [hexp] at hm
    have hh := hp.trans hm
    linarith only [hh, hcost]
  have hdeq : delta = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (mrt_character_zero_free_arithmetic hD hH hdeq he heu)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_moving_zero_free [Fact DiskBounds] : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B β : ℝ), 0 < r → r ≤ r₀ → 3 * r < |t| → 1 ≤ B →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction χ r t z‖ ≤ Real.exp B) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖mrtMovingLFunction (χ ^ 2) r (2 * t) z‖ ≤ Real.exp B) →
      1 - c * r / B ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨δ₀, hδ₀, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + (5 / 3 : ℝ) * mrtCharacterLogDerivativeConstant + 2
  have hC := mrtCharacterLogDerivativeConstant_pos
  have hD1 : 1 < D := by dsimp [D]; nlinarith
  have hD : 0 < D := zero_lt_one.trans hD1
  refine ⟨1 / (40 * D), min δ₀ 1, by positivity, lt_min hδ₀ zero_lt_one, ?_⟩
  intro q _ χ r t B β hr hrr ht hB hg hg2 hβ hz
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hrδ : r ≤ δ₀ := hrr.trans (min_le_left _ _)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let δ := r / (10 * D * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r / 10 := by
    dsimp [δ]
    apply (div_le_div_iff₀ (by positivity : 0 < 10 * D * B) (by norm_num : (0 : ℝ) < 10)).mpr
    have hDB : 1 ≤ D * B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hD1.le) (sub_nonneg.mpr hB)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hDB)]
  have hδsmall : δ < δ₀ := by linarith
  have hδ1 : δ < 1 := by linarith
  have ht2 : 3 * r < |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hβ1 : β < 1 := by
    by_contra! h
    have hn : (β : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro he
      have him := congrArg Complex.im he
      simp at him
      have htp : 0 < |t| := by linarith
      simp [him] at htp
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) (by simpa using h) hz
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have heq : (1 / (40 * D)) * r / B = δ / 4 := by dsimp [δ]; field_simp; ring
  rw [heq] at hβ
  have hεu : ε ≤ δ / 4 := by dsimp [ε]; linarith
  have hβr : 1 - r / 4 ≤ β := by linarith
  have hc := mrt_moving_neg_logderiv_of_zero χ hr ht hBp hg
    (σ := 1 + δ) (by linarith) (by linarith) hβr hβ1.le hz
  have hs := mrt_moving_neg_logderiv (χ ^ 2) hr ht2 hBp hg2
    (σ := 1 + δ) (by linarith) (by linarith)
  have hz0 := hzeta δ hδ hδsmall
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz0
  rw [← hpoint] at hz0
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hBr : 1 ≤ B / r := (le_div_iff₀ hr).mpr (by linarith)
  have hcost : 3 * Z + 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r)) ≤
      D * (B / r) := by
    have hZbr := mul_le_mul_of_nonneg_left hBr (show 0 ≤ 3 * Z by positivity)
    have hid : 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r)) =
        ((5 / 3 : ℝ) * mrtCharacterLogDerivativeConstant) * (B / r) := by ring
    rw [hid]
    dsimp [D]
    nlinarith [div_nonneg hBp.le hr.le]
  have hpos : 0 ≤ 3 / δ + D * (B / r) - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz0 (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have he : 3 * (1 / δ + Z) +
        4 * (mrtCharacterLogDerivativeConstant * B / (3 * r) - 1 / (δ + ε)) +
        mrtCharacterLogDerivativeConstant * B / (3 * r) =
        3 / δ + (3 * Z + 5 * (mrtCharacterLogDerivativeConstant * B / (3 * r))) -
          4 / (δ + ε) := by ring
    rw [he] at hm
    linarith only [hp.trans hm, hcost]
  have hδeq : δ = 1 / (10 * D * (B / r)) := by dsimp [δ]; field_simp
  exact (not_lt_of_ge hpos)
    (mrt_character_zero_free_arithmetic hD (div_pos hBp hr) hδeq hε hεu)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped BigOperators Classical
theorem mrt_moving_local_logderiv [Fact DiskBounds] : ∃ K r₀ : ℝ, 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 < σ → σ ≤ 1 + r →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c, r₀, hc, hr₀, hstrip⟩ := mrt_moving_zero_free
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let K := mrtCharacterLogDerivativeConstant / 3 + P / c
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos mrtCharacterLogDerivativeConstant_pos (by norm_num)) (div_pos hP hc)
  refine ⟨K, r₀, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rw [mrt_moving_real_point hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hsep : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t),
      c / (3 * B) ≤ ‖mrtMovingRealPoint r σ - ρ‖ := by
    intro ρ hρ
    have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
    let v := (mrtMovingPoint r t ρ).im
    have hv : |v - t| ≤ 3 * r := by
      have hi := (Complex.abs_im_le_norm ρ).trans (hρn.trans (by norm_num : (7 / 8 : ℝ) ≤ 1))
      have he : v - t = 3 * r * ρ.im := by
        dsimp [v, mrtMovingPoint]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, mul_zero, zero_add, add_zero]
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      nlinarith
    have hvt : 3 * r < |v| := by
      have hh := abs_add_le (t - v) v
      rw [sub_add_cancel, abs_sub_comm] at hh
      linarith
    have hβ : (mrtMovingPoint r t ρ).re < 1 - c * r / B := by
      by_contra! hh
      have he : (((mrtMovingPoint r t ρ).re : ℝ) : ℂ) + Complex.I * (v : ℂ) =
          mrtMovingPoint r t ρ := by dsimp [v]; apply Complex.ext <;> simp
      apply hstrip q χ r v B (mrtMovingPoint r t ρ).re hr hrr hvt hB
        (hg v hv).1 (hg v hv).2 hh
      rw [he]
      exact mrt_moving_zero_physical χ hr hρ
    have hgap : c * r / B ≤ σ - (mrtMovingPoint r t ρ).re := by linarith
    have hre : (mrtMovingRealPoint r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = (c * r / B) / (3 * r) := by field_simp
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (mrtMovingRealPoint r σ - ρ).re := hre.symm
      _ ≤ |(mrtMovingRealPoint r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := mrt_moving_logderiv_norm χ hr ht3 hBp hlocal.1 hz hn
    (show 0 < c / (3 * B) by positivity) hsep
  rw [mrt_moving_real_point hr] at hh
  apply hh.trans
  change ((mrtCharacterLogDerivativeConstant + P / (c / (3 * B))) * B) / (3 * r) ≤ _
  have hmul : mrtCharacterLogDerivativeConstant * B ≤ mrtCharacterLogDerivativeConstant * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) mrtCharacterLogDerivativeConstant_pos.le
  have heq : P / (c / (3 * B)) = 3 * P * B / c := by field_simp
  rw [heq]
  have halg : (mrtCharacterLogDerivativeConstant + 3 * P * B / c) * B / (3 * r) =
      (mrtCharacterLogDerivativeConstant * B / 3 + (P / c) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped Classical Topology
theorem MRTWeakHurwitzGrowthInput.logderiv [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 < σ → σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨K, r₂, hK, hr₂, hb⟩ := mrt_moving_local_logderiv
  have hrzero : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ)) / 16) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).div_const 16
  have hrsmall := hrzero.eventually (gt_mem_nhds (lt_min hr₁ hr₂))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hrsmall
  let T₀ := max T (max 7 (Real.exp (max H₀ 1)))
  have hT₀ : 0 < T₀ := hT.trans_le (le_max_left _ _)
  refine ⟨16 * K * D ^ 2, T₀, by positivity, hT₀, ?_⟩
  intro q _ χ t σ ht hσ hσr
  have htT : T ≤ |t| := (le_max_left _ _).trans ht
  have ht7 : 7 ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htE : Real.exp (max H₀ 1) ≤ |t| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hHmax : max H₀ 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hH : 1 ≤ mrtVKLog (2 * t) := (le_max_right _ _).trans hHmax
  have hsmall := hH₀ _ ((le_max_left _ _).trans hHmax)
  have hr1 : mrtVKRadius (2 * t) / 16 ≤ r₁ := (le_of_lt hsmall).trans (min_le_left _ _)
  have hr2 : mrtVKRadius (2 * t) / 16 ≤ r₂ := (le_of_lt hsmall).trans (min_le_right _ _)
  let r := mrtVKRadius (2 * t) / 16
  have hH0 : 0 < mrtVKLog (2 * t) := mrt_VKLog_pos (2 * t)
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrle : r ≤ 1 / 16 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    exact Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have hheight : 6 * r < |t| := by linarith
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget : 1 ≤ D * mrtVKWeight q (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw)]
  have hgrowth := hg t htT hH hr1 q χ
  have hh := hb q χ r t (D * mrtVKWeight q (2 * t)) σ hr hr2 hheight hbudget
    hgrowth hσ hσr
  have hrinv : r⁻¹ = 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  calc
    _ ≤ K * (D * mrtVKWeight q (2 * t)) ^ 2 / r := hh
    _ = _ := by rw [div_eq_mul_inv, hrinv]; ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Set
open scoped Classical
theorem MRTWeakHurwitzGrowthInput.prime_tail [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (t : ℝ) (Y X : ℕ), 1 ≤ Real.log (Y : ℝ) → Y ≤ X → T ≤ |t| →
      1 / Real.log (Y : ℝ) ≤ mrtVKRadius (2 * t) / 16 →
      (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ Real.log (Y : ℝ) →
      |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, T, hC, hT, hbound⟩ := h.logderiv
  refine ⟨24 + 20 * halaszMertensConstant + C, T,
    by linarith [halaszMertensConstant_nonneg], hT, ?_⟩
  intro q _ χ t Y X hY hYX ht hwidth hcost
  have hYpos : (0 : ℝ) < Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hX : 1 ≤ Real.log (X : ℝ) := hY.trans hlog
  have hLX : 0 < Real.log (X : ℝ) := by linarith
  have hHneg : mrtVKLog (2 * -t) = mrtVKLog (2 * t) := by
    unfold mrtVKLog
    rw [mul_neg, abs_neg]
  have hRneg : mrtVKRadius (2 * -t) = mrtVKRadius (2 * t) := by
    unfold mrtVKRadius
    rw [hHneg]
  have hWneg : mrtVKWeight q (2 * -t) = mrtVKWeight q (2 * t) := by
    unfold mrtVKWeight
    rw [hHneg]
  have hb : ∀ sigma ∈ Ico (1 + 1 / Real.log (X : ℝ)) (1 + 1 / Real.log (Y : ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ ↦ (χ n : ℂ))) ((sigma : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * Real.log (Y : ℝ) := by
    intro sigma hsigma
    have hσ : 1 < sigma := by linarith [one_div_pos.mpr hLX, hsigma.1]
    have hσr : sigma ≤ 1 + mrtVKRadius (2 * -t) / 16 := by
      rw [hRneg]
      linarith [hsigma.2]
    have hh := hbound q χ (-t) sigma (by simpa using ht) hσ hσr
    rw [hHneg, hWneg] at hh
    have hpoint : (sigma : ℂ) + Complex.I * ((-t : ℝ) : ℂ) =
        (sigma : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    rw [hpoint] at hh
    have hs : 1 < ((sigma : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hσ
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs] at hh
    apply hh.trans
    calc
      _ = C * ((mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hC.le
  have hr := mrt_character_LSeries_sigma_ratio χ (NeZero.pos q) t hY hYX hC.le hb
  have he := mrt_character_prime_tail_LSeries_ratio χ t hY hX hYX
  have ht := abs_add_le
    ((∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re -
      (Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
        Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖))
    (Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
      Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖)
  rw [sub_add_cancel] at ht
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset ArithmeticFunction
open scoped Classical ComplexOrder
lemma mrt_character_zeta_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.zetaMul n = ∑ d ∈ n.divisors, χ (d : ZMod q) := by
  rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply]
  apply sum_congr rfl
  intro d hd
  simp only [toArithmeticFunction, coe_mk,
    (Nat.pos_of_mem_divisors hd).ne', ↓reduceIte]
lemma mrt_quadratic_prime_square_coefficient {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (1 : ℂ) ≤ χ.zetaMul (p ^ (2 * k)) := by
  rw [mrt_character_zeta_coefficient, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · simp [h]
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  · simp [h, neg_one_geom_sum]
theorem mrt_quadratic_square_coefficient {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    (1 : ℂ) ≤ χ.zetaMul (n ^ 2) := by
  have hall : ∀ n : ℕ, n ≠ 0 → (1 : ℂ) ≤ χ.zetaMul (n ^ 2) := by
    apply Nat.recOnPrimeCoprime
    · simp
    · intro p k hp _
      rw [← pow_mul, Nat.mul_comm k 2]
      exact mrt_quadratic_prime_square_coefficient χ hχ hp k
    · intro a b _ _ hab ha hb hne
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
      rw [mul_pow, χ.isMultiplicative_zetaMul.map_mul_of_coprime (hab.pow 2 2)]
      exact one_le_mul_of_one_le_of_one_le (ha ha0) (hb hb0)
  exact hall n hn
lemma mrt_quadratic_coefficient_re_nonneg {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) :
    0 ≤ (χ.zetaMul n).re :=
  (Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hχ n)).1
lemma mrt_quadratic_square_coefficient_re {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    1 ≤ (χ.zetaMul (n ^ 2)).re :=
  (Complex.le_def.mp (mrt_quadratic_square_coefficient χ hχ n hn)).1
lemma mrt_character_zeta_coefficient_norm {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ.zetaMul n‖ ≤ n := by
  rw [mrt_character_zeta_coefficient]
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖χ (d : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum (fun d _ => χ.norm_le_one _)
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical Topology
lemma mrt_character_lambert_pair_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ+ × ℕ+ => χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2 : ℕ)) := by
  have hr : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs : Summable (fun p : ℕ+ × ℕ+ => r ^ (p.1 * p.2 : ℕ)) := by
    simpa only [pow_zero, one_mul] using summable_prod_mul_pow (𝕜 := ℝ) 0 hr
  apply hs.of_norm_bounded
  intro p
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact mul_le_of_le_one_left (pow_nonneg hr0 _) (χ.norm_le_one _)
lemma mrt_character_lambert_inner {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ+) :
    (∑' m : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d * m : ℕ)) =
      χ (d : ZMod q) * (r : ℂ) ^ (d : ℕ) / (1 - (r : ℂ) ^ (d : ℕ)) := by
  have hr : ‖(r : ℂ) ^ (d : ℕ)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 d.pos.ne'
  have hi : (∑' m : ℕ+, (r : ℂ) ^ (d * m : ℕ)) =
      (r : ℂ) ^ (d : ℕ) / (1 - (r : ℂ) ^ (d : ℕ)) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun m => (r : ℂ) ^ ((d : ℕ) * m))]
    simp_rw [Nat.mul_succ, pow_add, pow_mul]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hr]
    ring
  rw [tsum_mul_left, hi]
  ring
lemma mrt_character_lambert_fiber {q : ℕ} (χ : DirichletCharacter ℂ q)
    (r : ℝ) (n : ℕ+) :
    (∑ p : Nat.divisorsAntidiagonal (n : ℕ),
      χ (p.val.1 : ZMod q) * (r : ℂ) ^ (p.val.1 * p.val.2)) =
      χ.zetaMul n * (r : ℂ) ^ (n : ℕ) := by
  rw [mrt_character_zeta_coefficient, sum_mul]
  simp only [Finset.univ_eq_attach]
  rw [(n : ℕ).divisorsAntidiagonal.sum_attach
    (fun p => χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2))]
  rw [Nat.sum_divisorsAntidiagonal
    (fun d m => χ (d : ZMod q) * (r : ℂ) ^ (d * m))]
  apply sum_congr rfl
  intro d hd
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
theorem mrt_character_lambert {q : ℕ} (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ+, χ.zetaMul n * (r : ℂ) ^ (n : ℕ)) =
      ∑' d : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d : ℕ) /
        (1 - (r : ℂ) ^ (d : ℕ)) := by
  let g : ℕ+ × ℕ+ → ℂ := fun p =>
    χ (p.1 : ZMod q) * (r : ℂ) ^ (p.1 * p.2 : ℕ)
  have hg : Summable g := mrt_character_lambert_pair_summable χ hr0 hr1
  have hsig := (sigmaAntidiagonalEquivProd.summable_iff).mpr hg
  calc
    _ = ∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal (n : ℕ),
        χ (p.val.1 : ZMod q) * (r : ℂ) ^ (p.val.1 * p.val.2) := by
      apply tsum_congr
      intro n
      rw [tsum_fintype, mrt_character_lambert_fiber]
    _ = ∑' p : ℕ+ × ℕ+, g p := by
      change (∑' n : ℕ+, ∑' p : Nat.divisorsAntidiagonal (n : ℕ),
        (g ∘ sigmaAntidiagonalEquivProd) ⟨n, p⟩) = _
      rw [← hsig.tsum_sigma]
      exact sigmaAntidiagonalEquivProd.tsum_eq g
    _ = ∑' d : ℕ+, ∑' m : ℕ+, χ (d : ZMod q) * (r : ℂ) ^ (d * m : ℕ) :=
      hg.tsum_prod
    _ = _ := tsum_congr (mrt_character_lambert_inner χ hr0 hr1)
theorem mrt_character_thermal_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => χ.zetaMul n * (Real.exp (-t * n) : ℂ)) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 ht
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _), pow_one]
  exact mul_le_mul_of_nonneg_right (mrt_character_zeta_coefficient_norm χ n)
    (Real.exp_nonneg _)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter MeasureTheory Asymptotics
open scoped Classical Topology
variable {q : ℕ} [NeZero q]
lemma mrt_character_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ (0 : ZMod q) = 0 := by
  have hq : q ≠ 1 := by
    intro hq
    subst q
    apply hχ
    ext n
    have hn : n = (1 : ZMod 1) := Subsingleton.elim _ _
    simp [hn]
  let : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  exact MulChar.map_zero χ
lemma mrt_character_Icc_zero_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) :
    (∑ n ∈ Icc 0 N, χ (n : ZMod q)) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp),
    Nat.cast_zero, mrt_character_zero χ hχ, zero_add, zero_add]
theorem mrt_character_harmonic_tendsto (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod q) / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  let c : ℕ → ℂ := fun n => χ (n : ZMod q)
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-1 : ℂ)
  have hc : c 0 = 0 := by simpa only [c, Nat.cast_zero] using mrt_character_zero χ hχ
  have hsum (N : ℕ) : (∑ n ∈ Icc 0 N, c n) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) :=
    mrt_character_Icc_zero_eq χ hχ N
  have hdiff (t : ℝ) (ht : t ∈ Set.Ici (1 : ℝ)) : DifferentiableAt ℝ f t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (by norm_num)
  have hint : LocallyIntegrableOn (deriv f) (Set.Ici (1 : ℝ)) :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by norm_num : (-1 : ℂ).re < 0))).locallyIntegrableOn
  have hlim : Tendsto (fun N : ℕ => f N * ∑ n ∈ Icc 0 N, c n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun N : ℕ => (q : ℝ) * (N : ℝ)⁻¹)
    · intro N
      dsimp only [f]
      rw [norm_mul, hsum, Complex.cpow_neg_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
      calc
        _ ≤ (N : ℝ)⁻¹ * q := mul_le_mul_of_nonneg_left
          (mrt_character_Icc_norm χ hχ N) (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = _ := mul_comm _ _
    · simpa using Tendsto.const_mul (q : ℝ)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hO : (fun N : ℕ => ∑ n ∈ Icc 0 N, c n) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
    simpa only [hsum] using mrt_character_sum_bigO χ hχ
  have hderiv : (fun t : ℝ => deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) =O[atTop]
      (fun t : ℝ => t ^ (-2 : ℝ)) := by
    refine IsBigO.mul_atTop_rpow_of_isBigO_rpow (-2) 0 (-2) ?_ ?_ (by norm_num)
    · have hh := isBigO_deriv_ofReal_cpow_const_atTop (-1 : ℂ)
      norm_num only [Complex.neg_re, Complex.one_re] at hh
      simpa only [f] using! hh
    · simpa only [Real.rpow_zero, Function.comp_apply] using!
        hO.comp_tendsto tendsto_nat_floor_atTop
  have ht := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc hdiff hint hlim hderiv
    (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num : (-2 : ℝ) < -1))
  have he : (0 : ℂ) - ∫ t in Set.Ioi (1 : ℝ), deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n =
      DirichletCharacter.LFunction χ 1 := by
    rw [zero_sub, ← integral_neg,
      ← mrtCharacterAbelIntegral_eq_LFunction_of_pos χ hχ (by norm_num : 0 < (1 : ℂ).re)]
    simp only [mrtCharacterAbelIntegral, one_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change -(deriv f t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) = mrtCharacterAbelKernel χ 1 t
    rw [show deriv f t = (-1 : ℂ) * (t : ℂ) ^ (-2 : ℂ) by
      have hh := Complex.deriv_ofReal_cpow_const
        (zero_lt_one.trans ht).ne' (by norm_num : (-1 : ℂ) ≠ 0)
      norm_num only at hh
      exact hh, hsum]
    simp only [mrtCharacterAbelKernel, mrtCharacterSummatory]
    norm_num
    ring
  rw [he] at ht
  convert! ht using 1
  funext N
  have hz : (f 0) * c 0 = 0 := by rw [hc, mul_zero]
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp), Nat.cast_zero, hz, zero_add,
    zero_add]
  apply sum_congr rfl
  intro n _
  simp [f, c, Complex.cpow_neg_one, div_eq_mul_inv, mul_comm]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter Set
open scoped Classical Topology
noncomputable def mrtQuadraticRemainder (u : ℝ) : ℝ :=
  u⁻¹ - (Real.exp u - 1)⁻¹
lemma mrt_quadratic_remainder_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ mrtQuadraticRemainder u := by
  have he : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  exact sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le hu he)
lemma mrt_quadratic_remainder_le_one {u : ℝ} (hu : 0 < u) :
    mrtQuadraticRemainder u ≤ 1 := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  have hprod : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  rw [hprod] at hm
  unfold mrtQuadraticRemainder
  rw [inv_eq_one_div, inv_eq_one_div]
  apply (sub_le_iff_le_add).mpr
  have hh : 1 + 1 / (Real.exp u - 1) = Real.exp u / (Real.exp u - 1) := by
    field_simp
    ring
  rw [hh]
  apply (div_le_div_iff₀ hu he).mpr
  nlinarith
lemma mrt_quadratic_exponential_square {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 * Real.exp u ≤ (Real.exp u - 1) ^ 2 := by
  let E := Real.exp (u / 2)
  have hE : 0 < E := Real.exp_pos _
  have hs := mul_le_mul_of_nonneg_right
    (Real.self_le_sinh_iff.mpr (show 0 ≤ u / 2 by positivity)) hE.le
  have he2 : E ^ 2 = Real.exp u := by
    dsimp only [E]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hei : Real.exp (-(u / 2)) * E = 1 := by
    dsimp only [E]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.sinh_eq] at hs
  have hlin : u * E ≤ Real.exp u - 1 := by
    dsimp only [E] at hs
    change Real.exp (u / 2) ^ 2 = _ at he2
    change Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 at hei
    dsimp only [E]
    nlinarith only [hs, he2, hei]
  have hsq := (sq_le_sq₀ (mul_nonneg hu hE.le)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))).mpr hlin
  rwa [mul_pow, he2] at hsq
lemma mrt_quadratic_remainder_hasDeriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt mrtQuadraticRemainder
      (Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2) u := by
  have he : Real.exp u - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
  have hh : HasDerivAt mrtQuadraticRemainder
      (-1 / u ^ 2 - -Real.exp u / (Real.exp u - 1) ^ 2) u :=
    ((hasDerivAt_id u).inv hu.ne').sub
    (((Real.hasDerivAt_exp u).sub_const 1).inv he)
  convert! hh using 1
  ring
lemma mrt_quadratic_remainder_deriv_nonpos {u : ℝ} (hu : 0 < u) :
    Real.exp u / (Real.exp u - 1) ^ 2 - 1 / u ^ 2 ≤ 0 := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  apply sub_nonpos.mpr
  apply (div_le_div_iff₀ (sq_pos_of_pos he) (sq_pos_of_pos hu)).mpr
  simpa only [mul_one, one_mul, mul_comm] using mrt_quadratic_exponential_square hu.le
lemma mrt_quadratic_remainder_antitone : AntitoneOn mrtQuadraticRemainder (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
  · exact fun u hu => (mrt_quadratic_remainder_hasDeriv hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (mrt_quadratic_remainder_hasDeriv (by simpa using hu)).hasDerivWithinAt
  · intro u hu
    exact mrt_quadratic_remainder_deriv_nonpos (by simpa using hu)
lemma mrt_antitone_weighted_prefix (a : ℕ → ℂ) (b : ℕ → ℝ) {Q : ℝ}
    (hQ : 0 ≤ Q) (hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ Q)
    (hb : ∀ n, 0 ≤ b n) (hanti : Antitone b) (N : ℕ) :
    ‖∑ i ∈ range N, (b i : ℂ) * a i‖ ≤ Q * b 0 := by
  cases N with
  | zero => simpa using mul_nonneg hQ (hb 0)
  | succ N =>
    have he : (∑ i ∈ range (N + 1), (b i : ℂ) * a i) =
        (b N : ℂ) * (∑ i ∈ range (N + 1), a i) -
          ∑ i ∈ range N, ((b (i + 1) - b i : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j) := by
      simpa only [Nat.add_sub_cancel, Complex.real_smul] using
        (sum_range_by_parts b a (N + 1))
    rw [he]
    calc
      _ ≤ ‖(b N : ℂ) * (∑ i ∈ range (N + 1), a i)‖ +
          ‖∑ i ∈ range N, ((b (i + 1) - b i : ℝ) : ℂ) * (∑ j ∈ range (i + 1), a j)‖ :=
        norm_sub_le _ _
      _ ≤ b N * Q + ∑ i ∈ range N, (b i - b (i + 1)) * Q := by
        apply add_le_add
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb N)]
          exact mul_le_mul_of_nonneg_left (hA (N + 1)) (hb N)
        · apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro i _
          have hi : b (i + 1) ≤ b i := hanti (Nat.le_succ i)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi)]
          have hh := mul_le_mul_of_nonneg_left (hA (i + 1)) (sub_nonneg.mpr hi)
          simpa only [neg_sub] using hh
      _ = Q * b 0 := by rw [← sum_mul, sum_range_sub']; ring
lemma mrt_quadratic_remainder_weighted_prefix (a : ℕ → ℂ) {Q t : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 < t) (hA : ∀ n, ‖∑ i ∈ range n, a i‖ ≤ Q) (N : ℕ) :
    ‖∑ i ∈ range N, (mrtQuadraticRemainder (t * (i + 1 : ℕ)) : ℂ) * a i‖ ≤ Q := by
  let b : ℕ → ℝ := fun i => mrtQuadraticRemainder (t * (i + 1 : ℕ))
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    exact mrt_quadratic_remainder_nonneg (mul_pos ht (by positivity))
  have hanti : Antitone b := by
    intro i j hij
    apply mrt_quadratic_remainder_antitone (mul_pos ht (by positivity))
      (mul_pos ht (by positivity))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hij 1) ht.le
  exact (mrt_antitone_weighted_prefix a b hQ hA hb hanti N).trans
    (mul_le_of_le_one_right hQ (by simpa only [b, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, zero_add, mul_one] using
      mrt_quadratic_remainder_le_one ht))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical Topology
noncomputable def mrtCharacterThermal {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑' n : ℕ+, χ.zetaMul n * (Real.exp (-t * n) : ℂ)
lemma mrt_exp_geometric_power (t : ℝ) (n : ℕ) :
    (Real.exp (-t) : ℂ) ^ n = (Real.exp (-t * n) : ℂ) := by
  norm_cast
  rw [← Real.exp_nat_mul]
  congr 1
  ring
lemma mrt_exp_geometric_quotient (u : ℝ) (hu : 0 < u) :
    (Real.exp (-u) : ℂ) / (1 - (Real.exp (-u) : ℂ)) =
      1 / ((Real.exp u : ℂ) - 1) := by
  have he : (Real.exp u : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero u)
  have he1 : (Real.exp u : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)))
  rw [Real.exp_neg, Complex.ofReal_inv]
  field_simp
lemma mrt_character_thermal_lambert {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    mrtCharacterThermal χ t =
      ∑' d : ℕ+, χ (d : ZMod q) / ((Real.exp (t * d) : ℂ) - 1) := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  calc
    _ = ∑' n : ℕ+, χ.zetaMul n * (Real.exp (-t) : ℂ) ^ (n : ℕ) := by
      exact tsum_congr (fun n => by rw [mrt_exp_geometric_power])
    _ = ∑' d : ℕ+, χ (d : ZMod q) * (Real.exp (-t) : ℂ) ^ (d : ℕ) /
        (1 - (Real.exp (-t) : ℂ) ^ (d : ℕ)) :=
      mrt_character_lambert χ (Real.exp_nonneg _) he
    _ = _ := by
      apply tsum_congr
      intro d
      rw [mrt_exp_geometric_power]
      have hu : 0 < t * (d : ℕ) := mul_pos ht (by exact_mod_cast d.pos)
      have hh := mrt_exp_geometric_quotient (t * (d : ℕ)) hu
      have hn : -t * (d : ℕ) = -(t * (d : ℕ)) := by ring
      rw [hn]
      calc
        _ = χ (d : ZMod q) * ((Real.exp (-(t * (d : ℕ))) : ℂ) /
            (1 - (Real.exp (-(t * (d : ℕ))) : ℂ))) := by ring
        _ = _ := by rw [hh]; ring
lemma mrt_character_thermal_lambert_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun d : ℕ+ => χ (d : ZMod q) / ((Real.exp (t * d) : ℂ) - 1)) := by
  have hs := (mrt_character_lambert_pair_summable χ (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).prod
  apply hs.congr
  intro d
  rw [mrt_character_lambert_inner χ (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))]
  rw [mrt_exp_geometric_power]
  have hu : 0 < t * (d : ℕ) := mul_pos ht (by exact_mod_cast d.pos)
  have hh := mrt_exp_geometric_quotient (t * (d : ℕ)) hu
  have hn : -t * (d : ℕ) = -(t * (d : ℕ)) := by ring
  rw [hn]
  calc
    _ = χ (d : ZMod q) * ((Real.exp (-(t * (d : ℕ))) : ℂ) /
        (1 - (Real.exp (-(t * (d : ℕ))) : ℂ))) := by ring
    _ = _ := by rw [hh]; ring
lemma mrt_sum_positive_range (f : ℕ → ℂ) (N : ℕ) :
    (∑ i ∈ range N, f (i + 1)) = ∑ n ∈ Icc 1 N, f n := by
  rw [range_eq_Ico, sum_Ico_add' f 0 N 1]
  simp only [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]
theorem mrt_character_thermal_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {t : ℝ} (ht : 0 < t) :
    ‖DirichletCharacter.LFunction χ 1 / (t : ℂ) - mrtCharacterThermal χ t‖ ≤ q := by
  let a : ℕ → ℂ := fun i => χ ((i + 1 : ℕ) : ZMod q)
  have hA (N : ℕ) : ‖∑ i ∈ range N, a i‖ ≤ q := by
    change ‖∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q)‖ ≤ q
    rw [mrt_sum_positive_range (fun n => χ (n : ZMod q)) N]
    exact mrt_character_Icc_norm χ hχ N
  have hfinite (N : ℕ) :
      ‖(∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q) / (i + 1 : ℕ)) / (t : ℂ) -
        ∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q) /
          ((Real.exp (t * (i + 1 : ℕ)) : ℂ) - 1)‖ ≤ q := by
    have hh := mrt_quadratic_remainder_weighted_prefix a (Nat.cast_nonneg q) ht hA N
    convert! hh using 1
    congr 1
    rw [sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [mrtQuadraticRemainder, a, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one]
    simp only [mul_inv_rev]
    ring
  have hharm : Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod q) / (i + 1 : ℕ)) / (t : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1 / (t : ℂ))) := by
    have he (N : ℕ) : (∑ i ∈ range N,
        χ ((i + 1 : ℕ) : ZMod q) / (i + 1 : ℕ)) =
        ∑ n ∈ Icc 1 N, χ (n : ZMod q) / (n : ℂ) :=
      mrt_sum_positive_range (fun n => χ (n : ZMod q) / (n : ℂ)) N
    simpa only [he] using (mrt_character_harmonic_tendsto χ hχ).div_const (t : ℂ)
  have hs := (summable_pnat_iff_summable_succ (f := fun d : ℕ =>
    χ (d : ZMod q) / ((Real.exp (t * d) : ℂ) - 1))).mp
      (mrt_character_thermal_lambert_summable χ ht)
  have hlam : Tendsto (fun N : ℕ => ∑ i ∈ range N,
      χ ((i + 1 : ℕ) : ZMod q) / ((Real.exp (t * (i + 1 : ℕ)) : ℂ) - 1))
      atTop (𝓝 (mrtCharacterThermal χ t)) := by
    rw [mrt_character_thermal_lambert χ ht,
      tsum_pnat_eq_tsum_succ (f := fun d => χ (d : ZMod q) /
        ((Real.exp (t * d) : ℂ) - 1))]
    exact hs.hasSum.tendsto_sum_nat
  exact le_of_tendsto' ((hharm.sub hlam).norm) hfinite
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical Topology
lemma mrt_character_thermal_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 0 < t) :
    mrtCharacterThermal χ t = ∑' n : ℕ, χ.zetaMul n * (Real.exp (-t * n) : ℂ) := by
  have hh := tsum_zero_pnat_eq_tsum_nat (mrt_character_thermal_summable χ ht)
  simpa only [ArithmeticFunction.map_zero, zero_mul, zero_add, mrtCharacterThermal] using hh
lemma mrt_exp_neg_one_ge_quarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
theorem mrt_quadratic_thermal_lower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (K : ℕ)
    (hK : t * (K : ℝ) ^ 2 ≤ 1) :
    (K : ℝ) / 4 ≤ (mrtCharacterThermal χ t).re := by
  let F : ℕ → ℝ := fun n => (χ.zetaMul n).re * Real.exp (-t * n)
  have hF (n : ℕ) : 0 ≤ F n := mul_nonneg
    (mrt_quadratic_coefficient_re_nonneg χ hχ n) (Real.exp_nonneg _)
  have hs : Summable F := by
    simpa only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using (Complex.hasSum_re
        (mrt_character_thermal_summable χ ht).hasSum).summable
  have heq : (mrtCharacterThermal χ t).re = ∑' n, F n := by
    rw [mrt_character_thermal_nat χ ht,
      Complex.re_tsum (mrt_character_thermal_summable χ ht)]
    simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [heq]
  calc
    _ = ∑ _n ∈ Icc 1 K, (1 / 4 : ℝ) := by simp; ring
    _ ≤ ∑ n ∈ Icc 1 K, F (n ^ 2) := by
      apply sum_le_sum
      intro n hn
      have hnK : (n : ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hsquare : t * (n : ℝ) ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnK 2) ht.le).trans hK
      have hexp : 1 / 4 ≤ Real.exp (-t * (n ^ 2 : ℕ)) := by
        apply mrt_exp_neg_one_ge_quarter.trans
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      exact hexp.trans (le_mul_of_one_le_left (Real.exp_nonneg _)
        (mrt_quadratic_square_coefficient_re χ hχ n hn0))
    _ = ∑ n ∈ (Icc 1 K).image (fun n : ℕ => n ^ 2), F n := by
      apply (sum_image ?_).symm
      intro a _ b _ hab
      nlinarith
    _ ≤ ∑' n, F n := hs.sum_le_tsum _ (fun n _ => hF n)
theorem mrt_quadratic_LFunction_one_lower {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    1 / (64 * (q : ℝ)) ≤ ‖DirichletCharacter.LFunction χ 1‖ := by
  let t : ℝ := 1 / (64 * (q : ℝ) ^ 2)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht : 0 < t := by dsimp only [t]; positivity
  have hscale : t * ((8 * q : ℕ) : ℝ) ^ 2 ≤ 1 := by
    dsimp only [t]
    push_cast
    field_simp
    norm_num
  have hlower := mrt_quadratic_thermal_lower χ hsq ht (8 * q) hscale
  have herr := mrt_character_thermal_error χ hχ ht
  have hnorm : (2 * q : ℝ) ≤ ‖mrtCharacterThermal χ t‖ := by
    have hre := (Complex.abs_re_le_norm (mrtCharacterThermal χ t))
    push_cast at hlower
    have hle := (le_abs_self (mrtCharacterThermal χ t).re).trans hre
    linarith
  have htri := norm_sub_le (DirichletCharacter.LFunction χ 1 / (t : ℂ))
    (DirichletCharacter.LFunction χ 1 / (t : ℂ) - mrtCharacterThermal χ t)
  have hid : DirichletCharacter.LFunction χ 1 / (t : ℂ) -
      (DirichletCharacter.LFunction χ 1 / (t : ℂ) - mrtCharacterThermal χ t) =
      mrtCharacterThermal χ t := by ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at htri
  have hdiv : (q : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖ / t := by linarith
  have hh := (le_div_iff₀ ht).mp hdiv
  have heq : (q : ℝ) * t = 1 / (64 * (q : ℝ)) := by
    dsimp only [t]
    field_simp
  rwa [heq] at hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Metric
open scoped Classical
lemma mrt_character_LFunction_deriv_local {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ ≤ (1 / 4 : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ 12 * q := by
  have hd := (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
    (s := ball s (1 / 4))
  have hb : ∀ z ∈ sphere s (1 / 4 : ℝ), ‖DirichletCharacter.LFunction χ z‖ ≤ 3 * q := by
    intro z hz
    have hzdist : ‖z - s‖ = (1 / 4 : ℝ) := by simpa only [mem_sphere_iff_norm] using hz
    have hz1 : ‖z - 1‖ ≤ (1 / 2 : ℝ) := by
      have hh := norm_sub_le_norm_sub_add_norm_sub z s (1 : ℂ)
      linarith
    have hr : (1 / 2 : ℝ) ≤ z.re := by
      have hh := (Complex.abs_re_le_norm (z - 1)).trans hz1
      rw [Complex.sub_re, Complex.one_re] at hh
      linarith [(abs_le.mp hh).1]
    have hn : ‖z‖ ≤ (3 / 2 : ℝ) := by
      have hh := norm_sub_le_norm_sub_add_norm_sub z (1 : ℂ) 0
      simp only [sub_zero, norm_one] at hh
      linarith
    exact (mrt_character_LFunction_norm_halfPlane χ hχ hr).trans (by
      have hh := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2 * q : ℝ))
      nlinarith)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 4) hd hb
  norm_num at hh ⊢
  linarith
lemma mrt_character_LFunction_local_difference {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : ‖s - 1‖ ≤ (1 / 4 : ℝ)) :
    ‖DirichletCharacter.LFunction χ s - DirichletCharacter.LFunction χ 1‖ ≤
      (12 * q : ℝ) * ‖s - 1‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := closedBall (1 : ℂ) (1 / 4))
    (fun z _ => DirichletCharacter.differentiable_LFunction hχ z)
    (fun z hz => mrt_character_LFunction_deriv_local χ hχ
      (by simpa only [mem_closedBall_iff_norm] using hz))
    (convex_closedBall (1 : ℂ) (1 / 4))
  · exact mem_closedBall_self (by norm_num)
  · simpa only [mem_closedBall_iff_norm] using hs
theorem mrt_quadratic_near_one_nonzero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {s : ℂ}
    (hs : ‖s - 1‖ ≤ 1 / (1536 * (q : ℝ) ^ 2)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq
  have hr : 1 / (1536 * (q : ℝ) ^ 2) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 1536 * (q : ℝ) ^ 2)).mpr
    nlinarith
  have hh := mrt_character_LFunction_local_difference χ hχ (hs.trans hr)
  have hl := mrt_quadratic_LFunction_one_lower χ hχ hsq
  intro hz
  rw [hz, zero_sub, norm_neg] at hh
  have hu := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (12 * q : ℝ))
  have he : (12 * q : ℝ) * (1 / (1536 * (q : ℝ) ^ 2)) = 1 / (128 * q) := by
    field_simp
    ring
  rw [he] at hu
  have hlt : 1 / (128 * (q : ℝ)) < 1 / (64 * (q : ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  exact (not_lt_of_ge (hl.trans (hh.trans hu))) hlt
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Metric Set Filter
open scoped Topology
noncomputable def mrtZetaPoleCorrection (s : ℂ) : ℂ :=
  -(deriv riemannZeta) s / riemannZeta s - (s - 1)⁻¹
lemma mrt_zeta_pole_correction_continuousAt {s : ℂ}
    (hs : s ≠ 1) (hr : 1 ≤ s.re) :
    ContinuousAt mrtZetaPoleCorrection s := by
  have hd := (analyticOn_riemannZeta s hs).deriv.continuousAt
  have hz := (differentiableAt_riemannZeta hs).continuousAt
  exact (hd.neg.div hz (riemannZeta_ne_zero_of_one_le_re hr)).sub
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs))
theorem mrt_zeta_pole_correction_bounded (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
      ‖mrtZetaPoleCorrection s‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := Erdos970.riemannZetaLogDerivResidueBigO.bound
  have he : ∀ᶠ s : ℂ in 𝓝[({1}ᶜ)] 1, ‖mrtZetaPoleCorrection s‖ ≤ C₀ := by
    filter_upwards [hC₀] with s hs
    simpa only [mrtZetaPoleCorrection, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  let K : Set ℂ := closedBall 0 B ∩ {s : ℂ | 1 ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) B).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hA : IsCompact (K \ ball (1 : ℂ) r) := hK.diff isOpen_ball
  have hcont : ContinuousOn mrtZetaPoleCorrection (K \ ball (1 : ℂ) r) := by
    intro s hs
    have hn : s ≠ 1 := by
      intro heq
      apply hs.2
      rw [heq]
      exact mem_ball_self hr
    exact (mrt_zeta_pole_correction_continuousAt hn hs.1.2).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hA.exists_bound_of_continuousOn hcont
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, ?_⟩
  intro s hs hn hs1
  by_cases hsr : s ∈ ball (1 : ℂ) r
  · exact (hlocal ⟨hsr, hs1⟩).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  · have hm : s ∈ K \ ball (1 : ℂ) r := by
      exact ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hn, hs⟩, hsr⟩
    exact (hC₁ s hm).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))
lemma mrt_zeta_neg_logderiv_bounded (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
      (-(deriv riemannZeta) s / riemannZeta s).re ≤ C + ‖(s - 1)⁻¹‖ := by
  obtain ⟨C, hC, hb⟩ := mrt_zeta_pole_correction_bounded B
  refine ⟨C, hC, ?_⟩
  intro s hs hn hs1
  have h := (Complex.abs_re_le_norm _).trans (hb s hs hn hs1)
  have hi := (le_abs_self ((s - 1)⁻¹).re).trans (Complex.abs_re_le_norm _)
  have hc := (le_abs_self (mrtZetaPoleCorrection s).re).trans h
  dsimp only [mrtZetaPoleCorrection] at hc
  rw [Complex.sub_re] at hc
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
lemma mrt_character_height_half (q : ℕ) [NeZero q] (t : ℝ) :
    (1 / 2 : ℝ) ≤ mrtCharacterHeight q t := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog2.trans ((Real.log_le_log (by norm_num)
    (by linarith [abs_nonneg t])).trans (mrt_character_height_ge q t))
lemma mrt_real_shift_norm {delta t : ℝ} (hd : 0 ≤ delta) :
    ‖((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + delta + |t| := by
  calc
    _ ≤ |(((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)).re| +
        |(((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by simp [abs_of_nonneg (show 0 ≤ 1 + delta by linarith)]
lemma mrt_real_shift_inv_norm {delta t : ℝ} (ht : t ≠ 0) :
    ‖((((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)) - 1)⁻¹‖ ≤ 1 / |t| := by
  rw [norm_inv, one_div]
  apply inv_anti₀ (abs_pos.mpr ht)
  have hh := Complex.abs_im_le_norm
    ((((1 + delta : ℝ) : ℂ) + Complex.I * (t : ℂ)) - 1)
  simpa using hh
lemma mrt_quadratic_zero_cost {C Z Q H : ℝ}
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) (hH : 1 / 2 ≤ H) :
    4 * Z + 4 * C * H + 3072 * Q + H ≤ (8 * Z + 4 * C + 6200) * (Q * H) := by
  have hH0 : 0 ≤ H := le_trans (by norm_num) hH
  have hQH : H ≤ Q * H := by nlinarith only [hQ, hH0]
  have hQHhalf : 1 / 2 ≤ Q * H := hH.trans hQH
  have hCH := mul_le_mul_of_nonneg_left hQH hC
  have hZH := mul_le_mul_of_nonneg_left hQHhalf hZ
  have hQH' : Q ≤ 2 * (Q * H) := by nlinarith only [hH, hQ]
  nlinarith only [hQH, hQHhalf, hCH, hZH, hQH']
lemma mrt_quadratic_zero_combine {a b d Z C Q H delta eps D : ℝ}
    (hpos : 0 ≤ 3 * a + 4 * b + d)
    (ha : a ≤ Z + 1 / delta) (hb : b ≤ C * H - 1 / (delta + eps))
    (hd : d ≤ Z + 3072 * Q + H)
    (hcost : 4 * Z + 4 * C * H + 3072 * Q + H ≤ D * (Q * H)) :
    0 ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) := by
  calc
    0 ≤ 3 * a + 4 * b + d := hpos
    _ ≤ 3 * (Z + 1 / delta) + 4 * (C * H - 1 / (delta + eps)) +
        (Z + 3072 * Q + H) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left hb (by norm_num))) hd
    _ = 3 / delta + (4 * Z + 4 * C * H + 3072 * Q + H) -
        4 / (delta + eps) := by ring
    _ ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) :=
      sub_le_sub_right (add_le_add_right hcost _) _
theorem mrt_quadratic_bounded_height_zero_free [Fact DiskBounds] (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ t beta : ℝ, |t| ≤ T →
        1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ beta →
        DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨Z, hZ, hzeta⟩ := mrt_zeta_neg_logderiv_bounded (2 * |T| + 3)
  let D := 8 * Z + 4 * C + 6200
  have hDlarge : 6200 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := by linarith
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b / 4, by positivity, ?_⟩
  intro q _ χ hχ hχsq t beta ht hbeta hzero
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq
  let Q : ℝ := (q : ℝ) ^ 2
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith only [hq]
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let H := mrtCharacterHeight q t
  have hHhalf : (1 / 2 : ℝ) ≤ H := mrt_character_height_half q t
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) hHhalf
  let delta := b / (Q * H)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hdeq : delta = 1 / (10 * D * (Q * H)) := by dsimp [delta, b]; field_simp
  have hdsmall : delta ≤ 1 / (3072 * Q) := by
    rw [hdeq]
    apply one_div_le_one_div_of_le (by positivity)
    have hDH : 3072 ≤ 10 * D * H := by
      nlinarith only [hDlarge, hHhalf,
        mul_nonneg (show 0 ≤ D - 6200 by linarith only [hDlarge])
          (show 0 ≤ H - 1 / 2 by linarith only [hHhalf])]
    have hm := mul_le_mul_of_nonneg_right hDH hQ0.le
    nlinarith only [hm]
  have hd1 : delta < 1 := by
    have hh : 1 / (3072 * Q) ≤ (1 / 3072 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 3072 * Q)).mpr
      nlinarith
    linarith
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / (Q * H) ≤ beta at hbeta
    have heq : (b / 4) / (Q * H) = (b / (Q * H)) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  by_cases htiny : |t| ≤ 1 / (3072 * Q)
  · apply mrt_quadratic_near_one_nonzero χ hχ hχsq (s := (beta : ℂ) + I * (t : ℂ)) _ hzero
    have hn := Complex.norm_le_abs_re_add_abs_im ((beta : ℂ) + I * (t : ℂ) - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, zero_add, one_mul, Complex.one_im] at hn
    rw [abs_of_nonpos (by linarith : beta - 1 ≤ 0)] at hn
    have htwice : 2 * (1 / (3072 * Q)) = 1 / (1536 * Q) := by
      field_simp
      norm_num
    change ‖(beta : ℂ) + I * (t : ℂ) - 1‖ ≤ 1 / (1536 * Q)
    dsimp only [eps] at heu
    have hrpos : 0 ≤ 1 / (3072 * Q) := by positivity
    linarith only [hn, heu, htiny, hdsmall, htwice, hrpos]
  have ht0 : t ≠ 0 := by
    intro heq
    apply htiny
    rw [heq, abs_zero]
    positivity
  have hlarge : 1 / |2 * t| ≤ 3072 * Q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * |t|)).mpr
    have hu := (div_lt_iff₀ (by positivity : 0 < 3072 * Q)).mp (lt_of_not_ge htiny)
    nlinarith only [hu]
  have hnorm0 : ‖((1 + delta : ℝ) : ℂ)‖ ≤ 2 * |T| + 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + delta)]
    linarith [abs_nonneg T]
  have hz := hzeta ((1 + delta : ℝ) : ℂ) (by simp; linarith) hnorm0 (by
    intro heq; have := congrArg Complex.re heq; simp at this; linarith)
  have hinv : ‖(((1 + delta : ℝ) : ℂ) - 1)⁻¹‖ = 1 / delta := by
    rw [show ((1 + delta : ℝ) : ℂ) - 1 = (delta : ℂ) by push_cast; ring]
    simp [norm_inv, abs_of_pos hd, one_div]
  rw [hinv] at hz
  let s₂ : ℂ := ((1 + delta : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ)
  have hs₂ : 1 < s₂.re := by dsimp [s₂]; simp; linarith
  have hnorm₂ : ‖s₂‖ ≤ 2 * |T| + 3 := by
    have hh := mrt_real_shift_norm (t := 2 * t) hd.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    have htt := ht.trans (le_abs_self T)
    dsimp only [s₂]
    linarith
  have hz₂ := hzeta s₂ hs₂.le hnorm₂ (by intro h; rw [h] at hs₂; norm_num at hs₂)
  have hi₂ := mrt_real_shift_inv_norm (delta := delta)
    (show (2 * t : ℝ) ≠ 0 from mul_ne_zero (by norm_num) ht0)
  have hp₂ := mrt_character_principal_neg_logderiv_re (q := q) hs₂
  have hsquare : (-deriv (DirichletCharacter.LFunction (χ ^ 2)) s₂ /
      DirichletCharacter.LFunction (χ ^ 2) s₂).re ≤ Z + 3072 * Q + H := by
    rw [hχsq]
    have hlogq := mrt_character_log_modulus_le_height q t
    change _ ≤ Z + 3072 * Q + mrtCharacterHeight q t
    dsimp only [s₂] at hz₂ hp₂ ⊢
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + delta) (by linarith) t
  have hcost : 4 * Z + 4 * C * H + 3072 * Q + H ≤ D * (Q * H) :=
    mrt_quadratic_zero_cost hC.le hZ hQ hHhalf
  have hpos : 0 ≤ 3 / delta + D * (Q * H) - 4 / (delta + eps) := by
    exact mrt_quadratic_zero_combine hp hz hc hsquare hcost
  exact (not_lt_of_ge hpos)
    (mrt_character_zero_free_arithmetic hD (mul_pos hQ0 hH) hdeq he heu)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_character_nonreal_zero_free [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
    ∀ t beta : ℝ, 1 - c / mrtCharacterHeight q t ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := mrt_character_logderiv_growth_constant
  obtain ⟨delta0, hd0, Z, hZ, hzeta⟩ := Erdos970.uniform_bound_Z0
  let D := 6 * Z + 6 * C + 1 + 2 / delta0
  have hD1 : 1 ≤ D := by
    have hdiv : 0 ≤ 2 / delta0 := by positivity
    dsimp only [D]
    linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hDdelta : 2 ≤ delta0 * D := by
    have he : delta0 * (2 / delta0) = 2 := by field_simp
    have hm : 0 ≤ delta0 * (6 * Z + 6 * C + 1) := by positivity
    dsimp only [D]
    nlinarith only [he, hm]
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  have hbdelta : b < delta0 / 4 := by
    dsimp [b]
    apply (div_lt_iff₀ (by positivity : 0 < 10 * D)).mpr
    nlinarith [hDdelta]
  refine ⟨b / 4, by positivity, ?_⟩
  intro q _ χ hχ2 t beta hbeta hzero
  have hχ : χ ≠ 1 := by intro he; simp [he] at hχ2
  let H := mrtCharacterHeight q t
  have hHhalf : 1 / 2 ≤ H := by
    have hlog2 : 1 / 2 ≤ Real.log 2 := by
      have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    exact hlog2.trans ((Real.log_le_log (by norm_num)
      (by linarith [abs_nonneg t])).trans (mrt_character_height_ge q t))
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) hHhalf
  let delta := b / H
  have hd : 0 < delta := div_pos hb hH
  have hdsmall : delta ≤ 2 * b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : delta < 1 := by linarith
  have hdelta0 : delta < delta0 := by linarith
  have hbeta1 : beta < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let eps := 1 - beta
  have he : 0 ≤ eps := by dsimp [eps]; linarith
  have heu : eps ≤ delta / 4 := by
    change 1 - (b / 4) / H ≤ beta at hbeta
    have heq : (b / 4) / H = (b / H) / 4 := by ring
    rw [heq] at hbeta
    dsimp only [eps, delta]
    linarith
  have hbetalow : 3 / 4 ≤ beta := by dsimp [eps] at heu; linarith
  have hc := (hchar q χ hχ t (1 + delta) (by linarith) (by linarith)).2
    beta hbetalow hbeta1.le hzero
  have hs0 := (hchar q (χ ^ 2) hχ2 (2 * t) (1 + delta)
    (by linarith) (by linarith)).1
  have hh := mul_le_mul_of_nonneg_left (mrt_character_height_double q t) hC.le
  have hs : (-deriv (DirichletCharacter.LFunction (χ ^ 2))
      ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
      DirichletCharacter.LFunction (χ ^ 2)
        ((1 + delta : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤ 2 * C * H := by
    calc
      _ ≤ C * (2 * H) := hs0.trans hh
      _ = _ := by ring
  have hz := hzeta delta hd hdelta0
  have hp := mrtCharacter_logderiv_positivity χ (σ := 1 + delta) (by linarith) t
  have hpoint : ((1 + delta : ℝ) : ℂ) = (1 : ℂ) + (delta : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + delta - beta = delta + eps := by dsimp [eps]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + 6 * C * H ≤ D * H := by
    have hZm := mul_nonneg hZ (show 0 ≤ 2 * H - 1 by linarith)
    have hdm : 0 ≤ (2 / delta0) * H := by positivity
    dsimp only [D]
    nlinarith
  have hpos : 0 ≤ 3 / delta + D * H - 4 / (delta + eps) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / delta + Z) +
        4 * (C * mrtCharacterHeight q t - 1 / (delta + eps)) + 2 * C * H =
        3 / delta + (3 * Z + 6 * C * H) - 4 / (delta + eps) := by
      dsimp only [H]
      ring
    rw [hexp] at hm
    have hbound := hp.trans hm
    linarith only [hbound, hcost]
  have hdeq : delta = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (mrt_character_zero_free_arithmetic hD hH hdeq he heu)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_character_nonprincipal_global_zero_free [Fact ZetaDouble] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t beta : ℝ, 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨cH, hcH, T, hT, hhigh⟩ := mrt_character_nonprincipal_high_zero_free
  obtain ⟨cL, hcL, hlow⟩ := mrt_quadratic_bounded_height_zero_free T
  obtain ⟨cN, hcN, hnonreal⟩ := mrt_character_nonreal_zero_free
  let c := min cH (min cL cN)
  have hc : 0 < c := lt_min hcH (lt_min hcL hcN)
  refine ⟨c, hc, ?_⟩
  intro q _ χ hχ t beta hbeta
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hH := mrt_character_height_pos q t
  have hden : mrtCharacterHeight q t ≤ (q : ℝ) ^ 2 * mrtCharacterHeight q t := by
    nlinarith
  by_cases ht : T ≤ |t|
  · apply hhigh q χ hχ t beta ht
    have hd : c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ cH / mrtCharacterHeight q t :=
      (div_le_div_of_nonneg_right (min_le_left cH (min cL cN)) (by positivity)).trans
        (div_le_div_of_nonneg_left hcH.le hH hden)
    linarith
  by_cases hs : χ ^ 2 = 1
  · apply hlow q χ hχ hs t beta (le_of_not_ge ht)
    have hd := div_le_div_of_nonneg_right
      ((min_le_right cH (min cL cN)).trans (min_le_left cL cN))
      (by positivity : 0 ≤ (q : ℝ) ^ 2 * mrtCharacterHeight q t)
    linarith
  · apply hnonreal q χ hs t beta
    have hd : c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ cN / mrtCharacterHeight q t :=
      (div_le_div_of_nonneg_right
        ((min_le_right cH (min cL cN)).trans (min_le_right cL cN))
        (by positivity)).trans (div_le_div_of_nonneg_left hcN.le hH hden)
    linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
variable {q : ℕ} [NeZero q]
lemma mrt_character_physical_zero_height (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    |(mrtCharacterPhysicalPoint t rho).im| ≤ |t| + 2 := by
  have hn : ‖rho‖ ≤ 7 / 8 := by simpa using hrho.1
  have hi := (Complex.abs_im_le_norm rho).trans hn
  have he : (mrtCharacterPhysicalPoint t rho).im = t + (3 / 2 : ℝ) * rho.im := by
    simp [mrtCharacterPhysicalPoint, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |t| + |(3 / 2 : ℝ) * rho.im| := abs_add_le _ _
    _ = |t| + (3 / 2 : ℝ) * |rho.im| := by rw [abs_mul]; norm_num
    _ ≤ _ := by linarith
lemma mrt_character_physical_zero_height_lower (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    |t| ≤ |(mrtCharacterPhysicalPoint t rho).im| + 2 := by
  have hn : ‖rho‖ ≤ 7 / 8 := by simpa using hrho.1
  have hi := (Complex.abs_im_le_norm rho).trans hn
  have he : t = (mrtCharacterPhysicalPoint t rho).im - (3 / 2 : ℝ) * rho.im := by
    simp [mrtCharacterPhysicalPoint, Complex.mul_im]
  calc
    _ = |(mrtCharacterPhysicalPoint t rho).im - (3 / 2 : ℝ) * rho.im| := congrArg abs he
    _ ≤ |(mrtCharacterPhysicalPoint t rho).im| + |(3 / 2 : ℝ) * rho.im| := abs_sub _ _
    _ = |(mrtCharacterPhysicalPoint t rho).im| + (3 / 2 : ℝ) * |rho.im| := by
      rw [abs_mul]; norm_num
    _ ≤ _ := by linarith
lemma mrt_character_physical_zero_log_height (χ : DirichletCharacter ℂ q) (t : ℝ)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    mrtCharacterHeight q (mrtCharacterPhysicalPoint t rho).im ≤
      2 * mrtCharacterHeight q t := by
  have hh : Real.log (|(mrtCharacterPhysicalPoint t rho).im| + 2) ≤
      2 * Real.log (|t| + 2) := by
    calc
      _ ≤ Real.log ((|t| + 2) ^ 2) := by
        apply Real.log_le_log (by positivity)
        have h := mrt_character_physical_zero_height χ t hrho
        nlinarith [abs_nonneg t, sq_nonneg (|t|)]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  rw [mrt_character_height_split, mrt_character_height_split]
  linarith
lemma mrt_character_zero_distance_of_strip {c T : ℝ} (hc : 0 < c)
    (χ : DirichletCharacter ℂ q)
    (hfree : ∀ t beta : ℝ, T ≤ |t| →
      1 - c / mrtCharacterHeight q t ≤ beta →
        DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0)
    (t sigma : ℝ) (ht : T + 2 ≤ |t|)
    (hsigma : 1 - c / (4 * mrtCharacterHeight q t) ≤ sigma)
    {rho : ℂ} (hrho : rho ∈ mrtCharacterNormalizedZeros χ t) :
    c / (6 * mrtCharacterHeight q t) ≤ ‖mrtCharacterRealDiskPoint sigma - rho‖ := by
  let v := mrtCharacterPhysicalPoint t rho
  have hzero : DirichletCharacter.LFunction χ ((v.re : ℂ) + Complex.I * (v.im : ℂ)) = 0 := by
    have he : (v.re : ℂ) + Complex.I * (v.im : ℂ) = v := by
      apply Complex.ext <;> simp
    rw [he]
    exact mrtCharacterNormalizedZeros_physical_zero χ t hrho
  have hvt : T ≤ |v.im| := by
    have hh := mrt_character_physical_zero_height_lower χ t hrho
    change |t| ≤ |v.im| + 2 at hh
    linarith
  have hv : v.re < 1 - c / mrtCharacterHeight q v.im := by
    by_contra! h
    exact hfree v.im v.re hvt h hzero
  have hH := mrt_character_height_pos q t
  have hvH := mrt_character_height_pos q v.im
  have hlog := mrt_character_physical_zero_log_height χ t hrho
  have hinv : c / (2 * mrtCharacterHeight q t) ≤ c / mrtCharacterHeight q v.im :=
    div_le_div_of_nonneg_left hc.le hvH hlog
  have hgap : c / (4 * mrtCharacterHeight q t) ≤ sigma - v.re := by
    have he : c / (2 * mrtCharacterHeight q t) =
        2 * (c / (4 * mrtCharacterHeight q t)) := by ring
    rw [he] at hinv
    linarith
  have hre : (mrtCharacterRealDiskPoint sigma - rho).re =
      (2 / 3 : ℝ) * (sigma - v.re) := by
    dsimp [mrtCharacterRealDiskPoint, v, mrtCharacterPhysicalPoint]
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
    ring
  calc
    _ = (2 / 3 : ℝ) * (c / (4 * mrtCharacterHeight q t)) := by ring
    _ ≤ (2 / 3 : ℝ) * (sigma - v.re) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = (mrtCharacterRealDiskPoint sigma - rho).re := hre.symm
    _ ≤ |(mrtCharacterRealDiskPoint sigma - rho).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
lemma mrt_character_log_height_ge_half (q : ℕ) [NeZero q] (t : ℝ) :
    1 / 2 ≤ mrtCharacterHeight q t := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog.trans ((Real.log_le_log (by norm_num)
    (by linarith [abs_nonneg t])).trans (mrt_character_height_ge q t))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_character_logderiv_global_bound [Fact ZetaDouble] [Fact DiskBounds] : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ t sigma : ℝ, 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ sigma →
      sigma ≤ 2 →
      DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((sigma : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((sigma : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 := by
  obtain ⟨c0, hc0, hfree0⟩ := mrt_character_nonprincipal_global_zero_free
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t beta : ℝ, 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q t) ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro q _ χ hχ t beta hb
    apply hfree0 q χ hχ t beta
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (mul_nonneg (sq_nonneg (q : ℝ)) (mrt_character_height_pos q t).le)
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (4 * mrtCharacterInverseConstant) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ mrtCharacterInverseConstant := by
      unfold mrtCharacterInverseConstant
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (4 * mrtCharacterInverseConstant) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * mrtCharacterLogDerivativeConstant + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) mrtCharacterLogDerivativeConstant_pos)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro q _ χ hχ t sigma hsigma hsigma2
  let Q : ℝ := (q : ℝ) ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let H := mrtCharacterHeight q t
  have hH : 0 < H := mrt_character_height_pos q t
  have hHhalf : 1 / 2 ≤ H := mrt_character_log_height_ge_half q t
  have hsigma' : 1 - c / (4 * Q * H) ≤ sigma := by
    change 1 - (c / 4) / (Q * H) ≤ sigma at hsigma
    convert! hsigma using 1; ring
  have hsmall : c / (4 * Q * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Q * H)).mpr
    nlinarith
  have hsigmalow : 7 / 8 ≤ sigma := by linarith
  have hne : DirichletCharacter.LFunction χ ((sigma : ℂ) + I * (t : ℂ)) ≠ 0 := by
    apply hfree q χ hχ t sigma
    have hi : c / (4 * Q * H) ≤ c / (Q * H) :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
    change 1 - c / (Q * H) ≤ sigma
    linarith
  refine ⟨hne, ?_⟩
  let z := mrtCharacterRealDiskPoint sigma
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = mrtCharacterRealDiskPoint sigma from rfl, mrtCharacterRealDiskPoint,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (mrtCharacterPhysicalPoint t z) ≠ 0 := by
    rwa [mrtCharacterPhysicalPoint_real]
  have hn : mrtCharacterNormalizedLFunction χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hf : ∀ v beta : ℝ, (-2 : ℝ) ≤ |v| →
      1 - (c / Q) / mrtCharacterHeight q v ≤ beta →
      DirichletCharacter.LFunction χ ((beta : ℂ) + I * (v : ℂ)) ≠ 0 := by
    intro v beta _ hb
    apply hfree q χ hχ v beta
    change 1 - c / (Q * mrtCharacterHeight q v) ≤ beta
    convert! hb using 1; ring
  have hd : ∀ rho ∈ mrtCharacterNormalizedZeros χ t,
      c / (6 * Q * H) ≤ ‖z - rho‖ := by
    intro rho hrho
    have hh := mrt_character_zero_distance_of_strip (div_pos hc hQ0) χ hf t sigma
      (by linarith [abs_nonneg t]) (by
        change 1 - (c / Q) / (4 * H) ≤ sigma
        convert! hsigma' using 1; ring) hrho
    convert! hh using 1; ring
  have he := mrt_character_normalized_logderiv_norm χ hχ t hz hn
    (show 0 < c / (6 * Q * H) by positivity) hd
  have hcoef : 0 ≤ mrtCharacterLogDerivativeConstant + P / (c / (6 * Q * H)) := by
    exact add_nonneg mrtCharacterLogDerivativeConstant_pos.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (mrt_character_log_disk_growth q t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * Q * H)) = (6 * P / c) * (Q * H) := by field_simp
  change _ ≤ (mrtCharacterLogDerivativeConstant + P / (c / (6 * Q * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * Q * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le mrtCharacterLogDerivativeConstant_pos.le)
  have htotal' : ‖deriv (mrtCharacterNormalizedLFunction χ t) z /
      mrtCharacterNormalizedLFunction χ t z‖ ≤ C * Q * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [mrtCharacterNormalized_logderiv_eq χ hχ t z hp, norm_mul,
    mrtCharacterPhysicalPoint_real] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Set
open scoped Classical
theorem mrt_character_global_prime_tail [Fact ZetaDouble] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (t : ℝ) (Y X : ℕ), 1 ≤ Real.log (Y : ℝ) → Y ≤ X →
      (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 ≤ Real.log (Y : ℝ) →
      |(∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨c, C, hc, hC, hstrip⟩ := mrt_character_logderiv_global_bound
  refine ⟨24 + 20 * halaszMertensConstant + C,
    by linarith [halaszMertensConstant_nonneg], ?_⟩
  intro q _ χ hχ t Y X hY hYX hheight
  have hYpos : (0 : ℝ) < Y :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have hlog : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hX : 1 ≤ Real.log (X : ℝ) := hY.trans hlog
  have hLX : 0 < Real.log (X : ℝ) := by linarith
  have hLY : 0 < Real.log (Y : ℝ) := by linarith
  have hh : mrtCharacterHeight q (-t) = mrtCharacterHeight q t := by
    simp [mrtCharacterHeight]
  have hbound : ∀ sigma ∈ Ico (1 + 1 / Real.log (X : ℝ)) (1 + 1 / Real.log (Y : ℝ)),
      ‖logDeriv (LSeries (fun n : ℕ ↦ (χ n : ℂ))) ((sigma : ℂ) - (t : ℂ) * Complex.I)‖ ≤ C * Real.log (Y : ℝ) := by
    intro sigma hsigma
    have hsigma1 : 1 < sigma := by linarith [one_div_pos.mpr hLX, hsigma.1]
    have hsigma2 : sigma ≤ 2 := by
      have hi : 1 / Real.log (Y : ℝ) ≤ 1 := (div_le_iff₀ hLY).mpr (by linarith)
      linarith [hsigma.2]
    have hleft : 1 - c / ((q : ℝ) ^ 2 * mrtCharacterHeight q (-t)) ≤ sigma := by
      have hd : 0 ≤ c / ((q : ℝ) ^ 2 * mrtCharacterHeight q (-t)) :=
        div_nonneg hc.le (mul_nonneg (sq_nonneg (q : ℝ))
          (mrt_character_height_pos q (-t)).le)
      linarith
    have hnorm := (hstrip q χ hχ (-t) sigma hleft hsigma2).2
    rw [hh] at hnorm
    have hpoint : (sigma : ℂ) + Complex.I * ((-t : ℝ) : ℂ) =
        (sigma : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
    rw [hpoint] at hnorm
    have hs : 1 < ((sigma : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hsigma1
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs] at hnorm
    have hscale : C * (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 ≤ C * Real.log (Y : ℝ) := by
      calc
        _ = C * ((q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hheight hC.le
    exact hnorm.trans hscale
  have hr := mrt_character_LSeries_sigma_ratio χ (NeZero.pos q) t hY hYX hC.le hbound
  have he := mrt_character_prime_tail_LSeries_ratio χ t hY hX hYX
  have ht := abs_add_le
    ((∑ p ∈ primesUpTo X \ primesUpTo Y, characterTwist χ t p / (p : ℂ)).re -
      (Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
        Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖))
    (Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (X : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖ -
      Real.log ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) (1 + (1 / Real.log (Y : ℝ) : ℝ) - (t : ℂ) * Complex.I)‖)
  rw [sub_add_cancel] at ht
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def modFiveLogWeight (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, modFiveLogWeight one p
def OrdinaryThetaInput : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ x:ℝ,2≤ x→|(∑ n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*Real.sqrt (L x))

end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex HurwitzZeta
open scoped BigOperators Classical
noncomputable def modFiveMangoldtTwist (χ : DirichletCharacter ℂ 5) (n : ℕ) : ℂ :=
  χ (n : ZMod 5) * (ArithmeticFunction.vonMangoldt n : ℂ)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
noncomputable def modFivePerronKernel (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))
lemma modFive_perron_denominator_vertical {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    (1 + t ^ 2) / 4 ≤
      ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
        ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hnorm : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, z, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hnorm (norm_nonneg z)
  rw [← sq, Complex.sq_norm] at hm
  have hz : Complex.normSq z = σ ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply, z]
    ring
  rw [hz] at hm
  rw [norm_mul]
  change (1 + t ^ 2) / 4 ≤ ‖z‖ * ‖z + 1‖
  nlinarith [sq_nonneg t, sq_nonneg (σ - 1 / 2)]
lemma modFive_perron_denominator_horizontal (σ t : ℝ) :
    t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h1 : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have h2 : |t| ≤ ‖z + 1‖ := by simpa [z] using Complex.abs_im_le_norm (z + 1)
  have hm := mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
  simpa only [← sq, sq_abs, norm_mul] using hm
lemma modFive_perron_kernel_vertical {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  have hd := modFive_perron_denominator_vertical hσ t
  rw [modFivePerronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp hd).trans_eq (by
    field_simp)
lemma modFive_perron_kernel_horizontal {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖modFivePerronKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ x ^ σ / t ^ 2 := by
  rw [modFivePerronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (sq_pos_of_ne_zero ht)
    (modFive_perron_denominator_horizontal σ t)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction
open scoped BigOperators Classical
lemma modFive_twisted_series_logderiv (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (modFiveMangoldtTwist χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Set Erdos970 MeasureTheory intervalIntegral
lemma modFive_vertical_quadratic_bound {f : ℂ → ℂ} {σ T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Icc (-T) T, ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / (1 + t ^ 2)) :
    ‖VIntegral f σ (-T) T‖ ≤ D * Real.pi := by
  rw [VIntegral, norm_smul, Complex.norm_I, one_mul]
  have hgi : IntervalIntegrable (fun t : ℝ => D / (1 + t ^ 2)) volume (-T) T := by
    simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul D).intervalIntegrable
  have hb := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (Filter.Eventually.of_forall fun t ht => hf t ⟨ht.1.le, ht.2⟩) hgi
  refine hb.trans ?_
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
  apply mul_le_mul_of_nonneg_left _ hD
  linarith [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan (-T)]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex ArithmeticFunction Erdos970
open scoped BigOperators
lemma modFive_mangoldt_norm (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖modFiveMangoldtTwist χ n‖ ≤ ‖(vonMangoldt n : ℂ)‖ := by
  unfold modFiveMangoldtTwist
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq
    (one_mul _)
lemma modFive_logderiv_right_domination (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖-(deriv riemannZeta) (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simpa [s] using hσ
  have hsum := χ.LSeriesSummable_twist_vonMangoldt hs
  have hsum0 := LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have hterm (n : ℕ) : ‖LSeries.term (modFiveMangoldtTwist χ) s n‖ ≤
      ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖ := by
    have he : ‖LSeries.term (modFiveMangoldtTwist χ) s n‖ =
        ‖LSeries.term (modFiveMangoldtTwist χ) (σ : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, s, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    rw [he]
    exact LSeries.norm_term_le _ (modFive_mangoldt_norm χ n)
  have heq : (∑' n, ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖) =
      ‖-(deriv riemannZeta) (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
    rw [helper_norm_neg_logDeriv_eq_tsum_norm σ hσ]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero hn]
  rw [← modFive_twisted_series_logderiv χ hs]
  change ‖∑' n, LSeries.term (modFiveMangoldtTwist χ) s n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hsum0.norm).trans_eq heq)
theorem modFive_logderiv_right_bound [Fact ZetaOrigin] : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (δ t : ℝ), 0 < δ →
      ‖-deriv (DirichletCharacter.LFunction χ) (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1 / δ + C := by
  obtain ⟨C, hC, hbound⟩ := Z0bound_const
  refine ⟨C, lt_trans zero_lt_one hC, ?_⟩
  intro χ δ t hδ
  have hmain := modFive_logderiv_right_domination χ (by linarith : 1 < 1 + δ) t
  have hz := hbound δ hδ
  have hz' : ‖-(deriv riemannZeta) (((1 + δ : ℝ) : ℂ)) /
      riemannZeta (((1 + δ : ℝ) : ℂ)) - 1 / (δ : ℂ)‖ ≤ C := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, logDerivZeta, neg_div] using hz
  have hn : ‖(1 : ℂ) / (δ : ℂ)‖ = 1 / δ := by
    simp [abs_of_pos hδ]
  have hb := norm_le_insert' (-(deriv riemannZeta) (((1 + δ : ℝ) : ℂ)) /
      riemannZeta (((1 + δ : ℝ) : ℂ))) (1 / (δ : ℂ))
  exact hmain.trans (hb.trans (by rw [hn]; linarith))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def partialCoefficientSum (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem centered_partial_summation (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (partialCoefficientSum c b - α * b) -
      f a * (partialCoefficientSum c a - α * a) -
      ∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * partialCoefficientSum c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * partialCoefficientSum c b - f a * partialCoefficientSum c a -
      ∫ t in a..b, deriv f t * partialCoefficientSum c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t)) =
      (∫ t in a..b, deriv f t * partialCoefficientSum c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma exp_neg_sqrt_log_le (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x ^ 2) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsq := Real.sq_sqrt hl.le
  have hpow : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    calc
      _ = c ^ 4 * ((Real.sqrt (Real.log x)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have he := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x))
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))) 4
  norm_num at he
  rw [hpow] at he
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.exp_pos (-c * Real.sqrt (Real.log x))).le
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) *
      Real.exp (-c * Real.sqrt (Real.log x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hmul
  apply (le_div_iff₀ (by positivity : 0 < c ^ 4 * Real.log x ^ 2)).mpr
  nlinarith [hmul]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def reciprocalLog (x : ℝ) : ℝ := x⁻¹ / Real.log x
lemma reciprocalLog_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem weighted_theta_error (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ x in a..b, f x)| ≤
      (2 * F + D) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb1 : 1 < b := ha1.trans_le hab
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hxp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hln (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log x ≠ 0 :=
    (zero_lt_one.trans_le (hlx x hx)).ne'
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (partialCoefficientSum c x - α * x)| ≤ F * K / Real.log a := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (F / x) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = F * K / Real.log x ^ 2 := by field_simp
      _ ≤ F * K / Real.log a := by
        apply div_le_div_of_nonneg_left (mul_nonneg hF hK) hlap
        have hm := Real.log_le_log ha0 hx.1
        nlinarith [sq_nonneg (Real.log x - 1), hlx x hx]
  have hderror (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |deriv f x * (partialCoefficientSum c x - α * x)| ≤
        (D * K) * (x⁻¹ / Real.log x ^ 2) := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (D / x ^ 2) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hdsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxp x hx).ne').continuousWithinAt
  have hg : IntervalIntegrable (fun x : ℝ => (D * K) * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')).div
      (hclog.pow 2) (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (D * K)
  have hi : |∫ x in a..b, deriv f x * (partialCoefficientSum c x - α * x)| ≤
      D * K / Real.log a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderror x ⟨hx.1.le, hx.2⟩)) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hh
    apply hh.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hD hK) hbnonneg]
  rw [centered_partial_summation c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (partialCoefficientSum c b - α * b)| +
        |f a * (partialCoefficientSum c a - α * a)| +
        |∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a :=
      add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def oscillatoryReciprocalLog (t x : ℝ) : ℝ :=
  (1 - Real.cos (t * Real.log x)) * reciprocalLog x
lemma reciprocalLog_size {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |reciprocalLog x| ≤ 1 / x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  unfold reciprocalLog
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hl0).mpr
  have hh := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx0.le)
  simpa only [mul_one, one_div] using hh
lemma reciprocalLog_deriv_size {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |deriv reciprocalLog x| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(reciprocalLog_hasDerivAt hx).deriv, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ (2 * Real.log x ^ 2) / (x ^ 2 * Real.log x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1)]
    _ = _ := by field_simp
lemma oscillatoryReciprocalLog_hasDerivAt (t x : ℝ) (hx : 1 < x) :
    HasDerivAt (oscillatoryReciprocalLog t)
      ((t * Real.sin (t * Real.log x) / x) * reciprocalLog x +
        (1 - Real.cos (t * Real.log x)) * deriv reciprocalLog x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hg := ((Real.hasDerivAt_cos (t * Real.log x)).comp x
    ((Real.hasDerivAt_log hx0).const_mul t)).const_sub 1
  have hh := hg.mul (reciprocalLog_hasDerivAt hx)
  convert! hh using 1
  · rw [(reciprocalLog_hasDerivAt hx).deriv]
    simp only [div_eq_mul_inv, Function.comp_def]
    ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma halasz_oscillatory_weight_bounds (t x : ℝ) (hx : 1 < x)
    (hl : 1 ≤ Real.log x) :
    |oscillatoryReciprocalLog t x| ≤ 2 / x ∧
      |deriv (oscillatoryReciprocalLog t) x| ≤ (|t| + 4) / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : |1 - Real.cos (t * Real.log x)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (t * Real.log x)]
  have hs : |t * Real.sin (t * Real.log x) / x| ≤ |t| / x := by
    rw [abs_div, abs_mul, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one (t * Real.log x)) (abs_nonneg t)
  have hrec := reciprocalLog_size hx hl
  have hdrec := reciprocalLog_deriv_size hx hl
  constructor
  · unfold oscillatoryReciprocalLog
    rw [abs_mul]
    calc
      _ ≤ 2 * (1 / x) := mul_le_mul hg hrec (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [(oscillatoryReciprocalLog_hasDerivAt t x hx).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (|t| / x) * (1 / x) + 2 * (2 / x ^ 2) :=
        add_le_add (mul_le_mul hs hrec (abs_nonneg _) (by positivity))
          (mul_le_mul hg hdrec (abs_nonneg _) (by norm_num))
      _ = _ := by ring
theorem halasz_oscillatory_theta_error (c : ℕ → ℝ) (α K a b t : ℝ)
    (hK : 0 ≤ K) (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |partialCoefficientSum c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t n * c n) -
      α * (∫ x in a..b, oscillatoryReciprocalLog t x)| ≤
        (8 + |t|) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (ha.trans hx.1)
  have hh := weighted_theta_error c α K 2 (|t| + 4) a b hK (by norm_num)
    (by positivity) ha hab (oscillatoryReciprocalLog t)
    (fun x hx => (oscillatoryReciprocalLog_hasDerivAt t x (hx1 x hx)).differentiableAt)
    (fun x hx => ?_)
    (fun x hx => (halasz_oscillatory_weight_bounds t x (hx1 x hx) (hl x hx)).1)
    (fun x hx => (halasz_oscillatory_weight_bounds t x (hx1 x hx) (hl x hx)).2) hE
  · convert! hh using 1
    ring
  · have hxn : x ≠ 0 := (zero_lt_one.trans (hx1 x hx)).ne'
    have hln : Real.log x ≠ 0 := (Real.log_pos (hx1 x hx)).ne'
    have hc : ContDiffAt ℝ 2 (oscillatoryReciprocalLog t) x := by
      unfold oscillatoryReciprocalLog reciprocalLog
      fun_prop (disch := assumption)
    exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
open scoped Classical ComplexConjugate
theorem mrt_sparse_weighted_polynomial_energy {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ t ∈ S, ∑ s ∈ S,
      ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s)‖ ≤ B) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      B * ∑ n ∈ K, w n*‖a n‖^2 := by
  let A := fun t n => (Real.sqrt (w n):ℂ)*Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I)
  let b := fun n => (Real.sqrt (w n):ℂ)*a n
  have hs (n : ι) (hn : n ∈ K) : (Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ) = w n := by
    exact_mod_cast Real.mul_self_sqrt (hw n hn)
  have hp (t s : ℝ) : (∑ n ∈ K, A t n * conj (A s n)) =
      mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s) := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, mrtExponentialPolynomial]
    rw [map_mul, conj_ofReal]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ)) *
          (Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) *
            conj (Complex.exp (((freq n*s:ℝ):ℂ)*Complex.I))) := by ring
      _ = _ := by
        rw [hs n hn, mrt_phase_pair]
        rw [show freq n*t-freq n*s = freq n*(t-s) by ring]
  have he (t : ℝ) : (∑ n ∈ K, A t n*b n) =
      mrtExponentialPolynomial K (fun n => (w n:ℂ)*a n) freq t := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, b, mrtExponentialPolynomial]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ))*a n*
          Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) := by ring
      _ = _ := by rw [hs n hn]
  have hm : (∑ n ∈ K, ‖b n‖^2) = ∑ n ∈ K, w n*‖a n‖^2 := by
    apply sum_congr rfl
    intro n hn
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n hn)]
  have hr : ∀ t ∈ S, ∑ s ∈ S, ‖∑ n ∈ K, A t n*conj (A s n)‖ ≤ B := by
    simpa only [hp] using hrow
  simpa only [he, hm] using mrt_finite_matrix_gram S K A b hB hr
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma minor_arc_interval_packing {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ x i ∧ x i < b + δ)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiS, hix⟩ := mem_filter.mp hi
  obtain ⟨hjS, hjx⟩ := mem_filter.mp hj
  by_contra hij
  have hh := hsep i hiS j hjS hij
  have habs : |x i - x j| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
lemma minor_arc_absolute_band_packing {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ)).card ≤ 2 := by
  let P := S.filter (fun i => b ≤ x i ∧ x i < b + δ)
  let Q := S.filter (fun i => b ≤ -x i ∧ -x i < b + δ)
  have hP : P.card ≤ 1 := minor_arc_interval_packing S x δ b hsep
  have hQ : Q.card ≤ 1 := by
    apply minor_arc_interval_packing S (fun i => -x i) δ b
    intro i hi j hj hij
    simpa only [neg_sub_neg, abs_sub_comm] using hsep i hi j hj hij
  have hsub : S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨hiS, hix⟩ := mem_filter.mp hi
    by_cases hx : 0 ≤ x i
    · apply mem_union_left
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_nonneg hx] using hix⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨hiS, by simpa only [abs_of_neg (lt_of_not_ge hx)] using hix⟩
  have hu := (card_le_card hsub).trans (card_union_le P Q)
  omega
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma mrt_separated_cauchy_sum {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i-x j|) :
    (∑ i ∈ S, 1/(1+(x i)^2)) ≤ 8 := by
  let b := fun i => ⌊|x i|⌋₊
  let L := S.sup b
  let F := fun j => S.filter (fun i => b i = j)
  have hindex (i : ι) (hi : i ∈ S) : b i ≤ L := le_sup hi
  have hband (j : ℕ) (i : ι) (hi : i ∈ F j) :
      (j:ℝ) ≤ |x i| ∧ |x i| < (j:ℝ)+1 := by
    have he := (mem_filter.mp hi).2
    have hl := Nat.floor_le (abs_nonneg (x i))
    have hu := Nat.lt_floor_add_one |x i|
    change (b i:ℝ) ≤ |x i| at hl
    change |x i| < (b i:ℝ)+1 at hu
    rw [he] at hl hu
    exact ⟨hl,hu⟩
  have hcard (j : ℕ) : (F j).card ≤ 2 := by
    apply (card_le_card (s := F j) (t := S.filter
      (fun i => (j:ℝ) ≤ |x i| ∧ |x i| < (j:ℝ)+1)) ?_).trans
      (minor_arc_absolute_band_packing S x 1 j hsep)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hband j i hi⟩
  have hpiece (j : ℕ) : (∑ i ∈ F j, 1/(1+(x i)^2)) ≤ 2/(1+(j:ℝ)^2) := by
    calc
      _ ≤ ∑ _i ∈ F j, 1/(1+(j:ℝ)^2) := by
        apply sum_le_sum
        intro i hi
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg j) (hband j i hi).1 2
        rw [sq_abs] at hs
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = ((F j).card:ℝ)/(1+(j:ℝ)^2) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard j) (by positivity)
  have hpartition : (∑ i ∈ S, 1/(1+(x i)^2)) =
      ∑ j ∈ Icc 0 L, ∑ i ∈ F j, 1/(1+(x i)^2) := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _, hindex i hi⟩) _
  have hI : Icc 0 L = insert 0 (Ioc 0 L) := by
    ext j
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  have htail := mrt_quadratic_gap_sum (by norm_num : (0:ℝ)<1) L
  simp only [div_one] at htail
  rw [hpartition]
  apply (sum_le_sum (fun j _ => hpiece j)).trans
  rw [hI, sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_pow (by omega : 2≠0), add_zero, div_one]
  have he : (∑ j ∈ Ioc 0 L, 2/(1+(j:ℝ)^2)) =
      2 * ∑ j ∈ Ioc 0 L, (1+(j:ℝ)^2)⁻¹ := by
    simp only [div_eq_mul_inv, mul_sum]
  rw [he]
  linarith
theorem mrt_sparse_weighted_row_energy {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ K, w n*‖a n‖^2 := by
  apply mrt_sparse_weighted_polynomial_energy K w freq a hw S (by positivity)
  intro t ht
  have hc : (∑ s ∈ S, 1/(1+(t-s)^2)) ≤ 8 := by
    apply mrt_separated_cauchy_sum S (fun s => t-s)
    intro s hs u hu hsu
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hsep s hs u hu hsu
  calc
    _ ≤ ∑ s ∈ S, (A/(1+(t-s)^2)+D) := sum_le_sum (fun s hs => hkernel t ht s hs)
    _ = A*(∑ s ∈ S, 1/(1+(t-s)^2))+(S.card:ℝ)*D := by
      simp only [sum_add_distrib, div_eq_mul_inv, mul_sum, sum_const, nsmul_eq_mul,
        one_mul]
    _ ≤ A*8+(S.card:ℝ)*D := add_le_add (mul_le_mul_of_nonneg_left hc hA) le_rfl
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszPrimeLogWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0
theorem OrdinaryThetaInput.halasz_prime_tail_error (hP : OrdinaryThetaInput) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a x : ℝ, 2 ≤ a → a ≤ x →
      |partialCoefficientSum halaszPrimeLogWeight x - x| ≤
        (K * Real.exp (-c * Real.sqrt (Real.log a))) * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, htheta⟩ := hP
  refine ⟨c / 2, 48 * C / (c / 2) ^ 4, by positivity, by positivity, ?_⟩
  intro a x ha hax
  have hx : 2 ≤ x := ha.trans hax
  have hxp : 0 < x := by linarith
  have hap : 0 < a := by linarith
  have hx1 : 1 < x := by linarith
  have hsum : |partialCoefficientSum halaszPrimeLogWeight x - x| ≤
      2 * C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have h := htheta x hx
    unfold partialCoefficientSum halaszPrimeLogWeight
    exact h.trans (by nlinarith [show 0 ≤ C*x*Real.exp (-c*Real.sqrt (Real.log x)) by positivity])
  have hhalf : 0 < c / 2 := by positivity
  have hpoly := exp_neg_sqrt_log_le (c / 2) x hhalf hx1
  have hmono : Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log a)) := by
    apply Real.exp_le_exp.mpr
    have hs := Real.sqrt_le_sqrt (Real.log_le_log hap hax)
    nlinarith
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) *
        Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply hsum.trans
  rw [hexp]
  have hb := mul_le_mul hpoly hmono (Real.exp_pos _).le (by positivity)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * C * x by positivity)
  convert! hh using 1
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Complex
open scoped Classical
theorem mrt_sparse_divided_weight_energy {ι : Type*}
    (K P : Finset ι) (hPK : P ⊆ K) (w freq : ι → ℝ) (a : ι → ℂ)
    (hw : ∀ n ∈ K, 0 ≤ w n) (hwP : ∀ n ∈ P, 0 < w n)
    (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖mrtExponentialPolynomial K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ P, ‖a n‖^2/w n := by
  let b := fun n => if n ∈ P then a n/(w n:ℂ) else 0
  have hb (n : ι) (hn : n ∈ P) : (w n:ℂ)*b n = a n := by
    have hnz : (w n:ℂ) ≠ 0 := by exact_mod_cast (hwP n hn).ne'
    dsimp only [b]
    rw [if_pos hn]
    field_simp
  have he (t : ℝ) : mrtExponentialPolynomial K (fun n => (w n:ℂ)*b n) freq t =
      mrtExponentialPolynomial P a freq t := by
    unfold mrtExponentialPolynomial
    calc
      _ = ∑ n ∈ P, (w n:ℂ)*b n*Complex.exp (((freq n*t:ℝ):ℂ)*I) := by
        symm
        apply sum_subset hPK
        intro n _ hn
        simp [b,hn]
      _ = _ := sum_congr rfl (fun n hn => by rw [hb n hn])
  have hmass : (∑ n ∈ K, w n*‖b n‖^2) = ∑ n ∈ P, ‖a n‖^2/w n := by
    calc
      _ = ∑ n ∈ P, w n*‖b n‖^2 := by
        symm
        apply sum_subset hPK
        intro n _ hn
        simp [b,hn]
      _ = _ := by
        apply sum_congr rfl
        intro n hn
        dsimp only [b]
        rw [if_pos hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hwP n hn)]
        field_simp
  have h := mrt_sparse_weighted_row_energy K w freq b hw S hsep hA hD hkernel
  simpa only [he, hmass] using h
theorem mrt_sparse_prime_gram (K P : Finset ℕ) (hPK : P ⊆ K)
    (hP : ∀ p ∈ P, p.Prime) (ψ : ℕ → ℝ)
    (hψ : ∀ n ∈ K, 0 ≤ ψ n) (hψP : ∀ p ∈ P, 1 ≤ ψ p)
    (a : ℕ → ℂ) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖mrtExponentialPolynomial K
        (fun n => (ψ n * ArithmeticFunction.vonMangoldt n:ℝ))
        (fun n => -Real.log (n:ℝ)) (t-s)‖ ≤ A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) := by
  let w := fun n => ψ n * ArithmeticFunction.vonMangoldt n
  have hlog (p : ℕ) (hp : p ∈ P) : 0 < Real.log (p:ℝ) := by
    apply Real.log_pos
    exact_mod_cast (hP p hp).one_lt
  have hlow (p : ℕ) (hp : p ∈ P) : Real.log (p:ℝ) ≤ w p := by
    dsimp only [w]
    rw [ArithmeticFunction.vonMangoldt_apply_prime (hP p hp)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hψP p hp) (hlog p hp).le
  have hwP (p : ℕ) (hp : p ∈ P) : 0 < w p := (hlog p hp).trans_le (hlow p hp)
  have hh := mrt_sparse_divided_weight_energy K P hPK w
    (fun n => -Real.log (n:ℝ)) a
    (fun n hn => mul_nonneg (hψ n hn) ArithmeticFunction.vonMangoldt_nonneg)
    hwP S hsep hA hD hkernel
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum (fun p hp =>
    div_le_div_of_nonneg_left (sq_nonneg _) (hlog p hp) (hlow p hp))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter Finset
def HalaszPrimeSparseInput : Prop :=
  ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
    ∀ (a : ℕ → ℂ) (S : Finset ℝ),
    (∀ t ∈ S, |t| ≤ Real.exp L) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      C*(Y+(S.card:ℝ)*Y*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2)*
        ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
open scoped Classical
lemma integral_inverse_square (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hy0 : y ≠ 0 := (ha.trans_le hy'.1).ne'
    convert! (hasDerivAt_inv hy0).neg using 1
    simp
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) := by
    intro y hy
    have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hy0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hab)
  linarith
lemma cosine_log_tail (T a b : ℝ) (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hTa : 1 ≤ T * a) :
    |∫ y in a..b, Real.cos (T * y) / y| ≤ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 0 < y := ha.trans_le hy.1
  have hu (y : ℝ) : HasDerivAt (fun y => Real.sin (T * y) / T) (Real.cos (T * y)) y := by
    have hh := ((Real.hasDerivAt_sin (T * y)).comp y ((hasDerivAt_id y).const_mul T)).div_const T
    convert! hh using 1
    · field_simp
  have hv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    apply hasDerivAt_inv
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    exact (ha.trans_le hy'.1).ne'
  have hcos : IntervalIntegrable (fun y => Real.cos (T * y) / y) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (by fun_prop (disch := exact (hpos y hy).ne') :
      ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
  have htail : IntervalIntegrable (fun y => Real.sin (T * y) / (T * y ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact (by fun_prop (disch := positivity) :
      ContinuousAt (fun y => Real.sin (T * y) / (T * y ^ 2)) y).continuousWithinAt
  have hvin : IntervalIntegrable (fun y : ℝ => -(y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).neg).continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun y (_ : y ∈ Set.uIcc a b) => hu y) hv
    ((by fun_prop : Continuous (fun y => Real.cos (T * y))).intervalIntegrable a b) hvin
  have heq : (∫ y in a..b, Real.cos (T * y) / y) -
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) =
      Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a) := by
    rw [← intervalIntegral.integral_sub hcos htail]
    convert! hparts using 1
    · apply intervalIntegral.integral_congr
      intro y _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp
  have hendpoint (y : ℝ) (hy : a ≤ y) : |Real.sin (T * y) / (T * y)| ≤ 1 := by
    have hy0 : 0 < y := ha.trans_le hy
    rw [abs_div, abs_of_pos (mul_pos hT hy0)]
    apply (div_le_one (mul_pos hT hy0)).mpr
    exact (Real.abs_sin_le_one _).trans (hTa.trans (mul_le_mul_of_nonneg_left hy hT.le))
  have hg : IntervalIntegrable (fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).const_mul _).continuousWithinAt
  have hi : |∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => Real.sin (T * y) / (T * y ^ 2))
      (g := fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) hab
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT (sq_pos_of_pos (hpos y ⟨hy.1.le, hy.2⟩)))]
        calc
          _ ≤ 1 / (T * y ^ 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg hT.le (sq_nonneg y))
          _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm])) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inverse_square a b ha hab] at hh
    have hsmall : T⁻¹ * a⁻¹ ≤ 1 := by
      rw [← mul_inv_rev]
      exact (inv_le_one₀ (mul_pos ha hT)).mpr (by nlinarith)
    have hnonneg : 0 ≤ T⁻¹ * b⁻¹ := by positivity
    nlinarith
  have htriangle := abs_sub (Real.sin (T * b) / (T * b)) (Real.sin (T * a) / (T * a))
  have htriangle' := abs_add_le
    (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a))
    (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2))
  have hformula : (∫ y in a..b, Real.cos (T * y) / y) =
      (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a)) +
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) := by linarith
  rw [hformula]
  linarith [hendpoint a le_rfl, hendpoint b hab]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma halasz_prime_band_filter (a b : ℝ) :
    mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  ext p
  simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
  by_cases hp : p.Prime <;> simp only [hp, and_true, and_false, not_false_eq_true]
  omega
lemma halasz_prime_phase_sum (a b t : ℝ) :
    (∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, oscillatoryReciprocalLog t n * halaszPrimeLogWeight n := by
  rw [halasz_prime_band_filter, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · rw [if_pos hp, halaszPrimeLogWeight, if_pos hp]
    have hl : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    unfold oscillatoryReciprocalLog reciprocalLog
    field_simp
  · simp [halaszPrimeLogWeight, hp]
theorem OrdinaryThetaInput.halasz_prime_phase_error (hP : OrdinaryThetaInput) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a b t : ℝ, Real.exp 1 ≤ a → a ≤ b →
      |(∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) -
        (∫ x in a..b, oscillatoryReciprocalLog t x)| ≤
          (8 + |t|) * K * Real.exp (-c * Real.sqrt (Real.log a)) / Real.log a := by
  obtain ⟨c, K, hc, hK, htail⟩ := hP.halasz_prime_tail_error
  refine ⟨c, K, hc, hK, ?_⟩
  intro a b t ha hab
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hh := halasz_oscillatory_theta_error halaszPrimeLogWeight 1
    (K * Real.exp (-c * Real.sqrt (Real.log a))) a b t (by positivity) ha hab
    (fun x hx => by simpa only [one_mul] using htail a x ha2 hx.1)
  rw [← halasz_prime_phase_sum, one_mul] at hh
  convert! hh using 1
  ring
lemma halasz_log_phase_substitution (a b t : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, oscillatoryReciprocalLog t x) =
      ∫ y in Real.log a..Real.log b, (1 - Real.cos (t * y)) / y := by
  have hxp (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx
    exact (zero_lt_one.trans ha).trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) := Real.hasDerivAt_log (hxp x hx).ne'
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')
  have hg : ContinuousOn (fun y : ℝ => (1 - Real.cos (t * y)) / y)
      (Real.log '' Set.uIcc a b) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : a ≤ x := by rw [Set.uIcc_of_le hab] at hx; exact hx.1
    have hn : Real.log x ≠ 0 := (Real.log_pos (ha.trans_le hx')).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => (1 - Real.cos (t * y)) / y) (Real.log x)).continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' hd hc hg]
  apply intervalIntegral.integral_congr
  intro x _
  unfold oscillatoryReciprocalLog reciprocalLog
  simp only [Function.comp_def, div_eq_mul_inv]
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter Finset
def HalaszHighPrimeInput : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
    (1/10:ℝ)*Real.log (Real.log X) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def mrtPrimePowerCutoff (a : ℝ) (X : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (X:ℝ))^a)⌋₊
lemma mrt_sievePrimesUpTo_floor (x : ℝ) :
    sievePrimesUpTo x=primesUpTo ⌊x⌋₊ := by
  ext p
  simp only [sievePrimesUpTo,primesUpTo,mem_filter,mem_Iic,mem_range,Nat.lt_succ_iff]
lemma mrt_prime_power_tail_cutoff (a : ℝ) (X : ℕ) :
    mrtPrimePowerTail a X=primesUpTo X \ primesUpTo (mrtPrimePowerCutoff a X) := by
  rw [mrtPrimePowerTail,mrtPrimeBand,mrt_sievePrimesUpTo_nat,mrt_sievePrimesUpTo_floor]
  rfl
theorem mrt_prime_power_cutoff_eventually {a : ℝ} (ha : 0< a) (ha1 : a≤1) :
    ∀ᶠ X : ℕ in atTop, 1≤ Real.log (mrtPrimePowerCutoff a X:ℝ) ∧
      mrtPrimePowerCutoff a X≤ X := by
  have hlog : Tendsto (fun X:ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun X:ℕ => Real.exp ((Real.log (X:ℝ))^a)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp hlog)
  filter_upwards [hlog.eventually (eventually_ge_atTop (1:ℝ)),
    hexp.eventually (eventually_ge_atTop (Real.exp 1+1))] with X hL hE
  have hX0 : (0:ℝ)< X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp (by linarith))
  have hf : Real.exp 1<(mrtPrimePowerCutoff a X:ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp ((Real.log (X:ℝ))^a))
    change _<(⌊Real.exp ((Real.log (X:ℝ))^a)⌋₊:ℝ)
    linarith
  have hf0 : (0:ℝ)< mrtPrimePowerCutoff a X := (Real.exp_pos 1).trans hf
  refine ⟨?_,?_⟩
  · have hh := Real.strictMonoOn_log (Real.exp_pos 1) hf0 hf
    rw [Real.log_exp] at hh
    exact hh.le
  · have hp : Real.exp ((Real.log (X:ℝ))^a)≤(X:ℝ) := by
      calc
        _ ≤ Real.exp (Real.log (X:ℝ)) :=
          Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL ha1)
        _ = _ := Real.exp_log hX0
    have hh := (Nat.floor_le ((Real.exp_pos ((Real.log (X:ℝ))^a)).le)).trans hp
    exact_mod_cast hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter Finset
open scoped Classical
lemma mrt_prime_power_cutoff_log_lower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop,
      (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ a ≤
        Real.log (mrtPrimePowerCutoff a X : ℝ) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := ((tendsto_rpow_atTop ha).comp hlog).eventually
    (eventually_ge_atTop (max 2 (2 * Real.log 2)))
  filter_upwards [hp] with X hX
  let A := (Real.log (X : ℝ)) ^ a
  have hA : 2 ≤ A := (le_max_left _ _).trans hX
  have hAl : 2 * Real.log 2 ≤ A := (le_max_right _ _).trans hX
  have hE : 2 ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hf : Real.exp A / 2 ≤ (mrtPrimePowerCutoff a X : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp A)
    change Real.exp A / 2 ≤ (⌊Real.exp A⌋₊ : ℝ)
    linarith
  have hf0 : 0 < (mrtPrimePowerCutoff a X : ℝ) :=
    (div_pos (Real.exp_pos A) (by norm_num)).trans_le hf
  have hh := Real.log_le_log (div_pos (Real.exp_pos A) (by norm_num)) hf
  rw [Real.log_div (Real.exp_pos A).ne' (by norm_num), Real.log_exp] at hh
  change (1 / 2 : ℝ) * A ≤ _
  linarith
lemma mrt_character_small_height_bound {q : ℕ} [NeZero q] {L t : ℝ}
    (hL : 1 ≤ L) (hq : (q : ℝ) ≤ L ^ (1 / 125 : ℝ))
    (ht : |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)))
    (hlog : Real.log L ≤ L ^ (1 / 3 : ℝ))
    (hthree : Real.log 3 ≤ L ^ (1 / 3 : ℝ)) :
    mrtCharacterHeight q t ≤ 3 * L ^ (1 / 3 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hqp : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hqp hq
  rw [Real.log_rpow hL0] at hlogq
  have hE : 1 ≤ Real.exp (L ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have he : |t| + 2 ≤ 3 * Real.exp (L ^ (1 / 3 : ℝ)) := by linarith
  have hl := Real.log_le_log (by positivity : 0 < |t| + 2) he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [mrt_character_height_split]
  have hpow : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0.le _
  linarith
lemma mrt_character_small_height_cost : ∀ᶠ L : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L ^ (1 / 125 : ℝ) →
    ∀ t : ℝ, |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)) →
      (q : ℝ) ^ 2 * mrtCharacterHeight q t ^ 2 ≤ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 101 / 1500 by norm_num)).eventually
    (eventually_ge_atTop (18 : ℝ))
  have hthree := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually
    (eventually_ge_atTop (Real.log 3))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl, hp, hthree] with L hL hl hp hthree
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _), one_mul] at hl
  intro q _ hq t ht
  have hh := mrt_character_small_height_bound hL hq ht hl hthree
  have hH := (mrt_character_height_pos q t).le
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hm := mul_le_mul (pow_le_pow_left₀ hq0 hq 2) (pow_le_pow_left₀ hH hh 2)
    (sq_nonneg _) (by positivity : 0 ≤ (L ^ (1 / 125 : ℝ)) ^ 2)
  have h₁ : (L ^ (1 / 125 : ℝ)) ^ 2 = L ^ (2 / 125 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have h₂ : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have he : (L ^ (1 / 125 : ℝ)) ^ 2 * (3 * L ^ (1 / 3 : ℝ)) ^ 2 =
      9 * L ^ (256 / 375 : ℝ) := by
    calc
      _ = 9 * (L ^ (2 / 125 : ℝ) * L ^ (2 / 3 : ℝ)) := by rw [mul_pow, h₁, h₂]; ring
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  rw [he] at hm
  have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le (256 / 375))
  have hsum : L ^ (101 / 1500 : ℝ) * L ^ (256 / 375 : ℝ) = L ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  rw [hsum] at hmul
  linarith
theorem mrt_liouville_nonprincipal_small_height [Fact ZetaDouble] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        |(∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, hC, htail⟩ := mrt_character_global_prime_tail
  refine ⟨C, hC, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually mrt_character_small_height_cost,
    mrt_prime_power_cutoff_log_lower (show (0 : ℝ) < 3 / 4 by norm_num),
    mrt_prime_power_cutoff_eventually (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)]
    with X hcost hlower hcut
  intro q hq hqX χ hχ t ht
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  change |(∑ p ∈ mrtPrimePowerTail (3 / 4) X, characterTwist χ t p / (p : ℂ)).re| ≤ C
  rw [mrt_prime_power_tail_cutoff]
  exact htail q χ hχ t _ _ hcut.1 hcut.2 ((hcost q hqX t ht).trans hlower)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter
open scoped Classical
lemma mrt_VK_height_upper {X t : ℝ} (hX : 1 ≤ X)
    (hL : Real.log 15 ≤ Real.log X) (ht : |t| ≤ 6 * X) :
    mrtVKLog (2 * t) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hh : |2 * t| + 3 ≤ 15 * X := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hl := Real.log_le_log (by positivity : 0 < |2 * t| + 3) hh
  rw [Real.log_mul (by norm_num) hX0.ne'] at hl
  exact hl.trans (by linarith)
lemma mrt_VK_weight_upper {q : ℕ} [NeZero q] {L t : ℝ}
    (hL : 0 < L) (hlogL : 1 ≤ Real.log L)
    (hq : (q : ℝ) ≤ L ^ (1 / 125 : ℝ))
    (hH : mrtVKLog (2 * t) ≤ 2 * L) :
    mrtVKWeight q (2 * t) ≤ 4 * Real.log L := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hq0 hq
  rw [Real.log_rpow hL] at hlogq
  have hlogH := Real.log_le_log (mrt_VKLog_pos (2 * t)) hH
  rw [Real.log_mul (by norm_num) hL.ne'] at hlogH
  have htwo : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  unfold mrtVKWeight
  linarith
lemma mrt_VK_log_square_decay {a : ℝ} (ha : (2 / 3 : ℝ) < a) :
    ∀ᶠ L : ℝ in atTop,
      512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * L ^ a := by
  let ε := (a - 2 / 3) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hs := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at hs
  have hp : (L ^ ε) ^ 2 * L ^ (2 / 3 : ℝ) = L ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ 512 * (((1 / 32 : ℝ) * L ^ ε) ^ 2) * L ^ (2 / 3 : ℝ) := by
      gcongr
      exact Real.log_nonneg hL
    _ = (1 / 2 : ℝ) * ((L ^ ε) ^ 2 * L ^ (2 / 3 : ℝ)) := by ring
    _ = _ := by rw [hp]
theorem mrt_VK_power_tail_parameters {a : ℝ} (ha : (2 / 3 : ℝ) < a) (_ha1 : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ t : ℝ, |t| ≤ 6 * X → 1 ≤ mrtVKLog (2 * t) →
        (1 / Real.log (mrtPrimePowerCutoff a X : ℝ) ≤ mrtVKRadius (2 * t) / 16) ∧
        ((mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤
          Real.log (mrtPrimePowerCutoff a X : ℝ)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloga : 0 < a := lt_trans (by norm_num : (0 : ℝ) < 2 / 3) ha
  filter_upwards [hlog.eventually (mrt_VK_log_square_decay ha),
    hlog.eventually (eventually_ge_atTop (max (Real.exp 1) (Real.log 15))),
    mrt_prime_power_cutoff_log_lower hloga,
    eventually_ge_atTop (1 : ℕ)] with X hdecay hL hcut hX
  intro q _ hq t ht hH
  let L := Real.log (X : ℝ)
  have hLe : Real.exp 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hLe
  have hlogL : 1 ≤ Real.log L := by
    have hh := Real.log_le_log (Real.exp_pos 1) hLe
    simpa using hh
  have hHupper := mrt_VK_height_upper (by exact_mod_cast hX)
    ((le_max_right _ _).trans hL) ht
  have hW := mrt_VK_weight_upper hL0 hlogL hq hHupper
  have hW0 : 0 ≤ mrtVKWeight q (2 * t) := zero_le_one.trans (mrt_VKWeight_ge_one hH)
  have hW2 := pow_le_pow_left₀ hW0 hW 2
  have hHp : (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ 2 * L ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (2 * L) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (mrt_VKLog_pos _).le hHupper (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hL0.le _)
  have hprod := mul_le_mul hW2 hHp (Real.rpow_nonneg (mrt_VKLog_pos _).le _) (sq_nonneg _)
  have hcost : 16 * ((mrtVKWeight q (2 * t)) ^ 2 *
      (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) ≤ Real.log (mrtPrimePowerCutoff a X : ℝ) := by
    have hfirst : 16 * ((mrtVKWeight q (2 * t)) ^ 2 *
        (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) ≤ 512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) := by
      nlinarith only [hprod]
    exact hfirst.trans (hdecay.trans hcut)
  have hW1 : 1 ≤ (mrtVKWeight q (2 * t)) ^ 2 := by
    nlinarith [mrt_VKWeight_ge_one (q := q) hH]
  have hHp0 : 0 < (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (mrt_VKLog_pos _) _
  have hmass : 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤
      Real.log (mrtPrimePowerCutoff a X : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hW1 hHp0.le
    nlinarith only [hh, hcost]
  constructor
  · have hh := one_div_le_one_div_of_le (by positivity :
        0 < 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ)) hmass
    apply hh.trans_eq
    rw [mrtVKRadius, Real.rpow_neg (mrt_VKLog_pos _).le]
    ring
  · have hn : 0 ≤ (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [hcost, hn]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter
open scoped Topology
lemma mrt_sparse_contour_height {L t : ℝ} (hL : Real.log 11 ≤ L) (hL0 : 0 ≤ L)
    (ht : |t| ≤ 4 * Real.exp (2 * L)) : mrtVKLog (2 * t) ≤ 3 * L := by
  have hE : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : |2 * t| + 3 ≤ 11 * Real.exp (2 * L) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have he := Real.log_le_log (by positivity : 0 < |2 * t| + 3) hh
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at he
  exact he.trans (by linarith)
lemma mrt_sparse_contour_budget {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 4 * Real.exp (2 * L) →
      L ^ (-(3 / 4 : ℝ)) ≤ c * mrtVKRadius (2 * t) / mrtVKWeight 1 (2 * t) ∧
      (mrtVKWeight 1 (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ L ^ 2 := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound
    (show 0 < c / 12 by positivity)
  have hd := mrt_VK_log_square_decay (a := 2) (by norm_num)
  filter_upwards [he, hd, eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (Real.log 11)] with L he hd hL1 hL11
  intro t ht
  have hL : 0 < L := (Real.exp_pos 1).trans_le hL1
  have hLge : 1 ≤ L := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL).mpr hL1
  have hH : 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    linarith [Real.exp_one_lt_d9, abs_nonneg (2 * t)]
  have hHp := mrt_VKLog_pos (2 * t)
  have hHup := mrt_sparse_contour_height hL11 hL.le ht
  have hW : mrtVKWeight 1 (2 * t) ≤ 4 * Real.log L := by
    have hh := Real.log_le_log hHp hHup
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hL.ne'] at hh
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    simp only [mrtVKWeight, Nat.cast_one, Real.log_one, add_zero]
    linarith
  have hW0 : 0 < mrtVKWeight 1 (2 * t) :=
    zero_lt_one.trans_le (mrt_VKWeight_ge_one (q := 1) hH)
  have hpow : (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ 3 * L ^ (2 / 3 : ℝ) := by
    apply (Real.rpow_le_rpow hHp.le hHup (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hL.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hLge), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL _)] at he
  have hp : (L ^ (-(3 / 4 : ℝ)) * (4 * Real.log L)) * (3 * L ^ (2 / 3 : ℝ)) ≤ c := by
    have hid : L ^ (-(3 / 4 : ℝ)) * L ^ (2 / 3 : ℝ) = (L ^ (1 / 12 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hL, ← Real.rpow_neg hL.le]
      congr 1
      norm_num
    calc
      _ = 12 * Real.log L * (L ^ (1 / 12 : ℝ))⁻¹ := by rw [← hid]; ring
      _ ≤ 12 * ((c / 12) * L ^ (1 / 12 : ℝ)) * (L ^ (1 / 12 : ℝ))⁻¹ := by gcongr
      _ = c := by field_simp
  refine ⟨?_, ?_⟩
  · apply (le_div_iff₀ hW0).mpr
    rw [mrtVKRadius, Real.rpow_neg hHp.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hHp _)).mpr
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hL.le _))
      hpow (Real.rpow_nonneg hHp.le _) (by positivity)).trans hp
  · have hs : (mrtVKWeight 1 (2 * t)) ^ 2 ≤ 16 * (Real.log L) ^ 2 := by nlinarith
    have hh := mul_le_mul hs hpow (Real.rpow_nonneg hHp.le _) (by positivity)
    have hd' : 512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) * L ^ (2 : ℕ) := by
      simpa only [Real.rpow_two] using hd
    apply hh.trans
    calc
      16 * (Real.log L) ^ 2 * (3 * L ^ (2 / 3 : ℝ)) =
          (3 / 32 : ℝ) * (512 * (Real.log L) ^ 2 * L ^ (2 / 3 : ℝ)) := by ring
      _ ≤ (3 / 32 : ℝ) * ((1 / 2 : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hd' (by norm_num)
      _ ≤ L ^ 2 := by nlinarith [sq_nonneg L]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
open scoped Classical
theorem mrt_moving_strip_logderiv [Fact DiskBounds] : ∃ c K r₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖mrtMovingLFunction (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 - c * r / B ≤ σ → σ ≤ 1 + r →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c₀, r₀, hc₀, hr₀, hstrip⟩ := mrt_moving_zero_free
  let d := min c₀ (1 / 2)
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  let K := mrtCharacterLogDerivativeConstant / 3 + 2 * P / d
  have hd : 0 < d := lt_min hc₀ (by norm_num)
  have hdc : d ≤ c₀ := min_le_left _ _
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos mrtCharacterLogDerivativeConstant_pos (by norm_num)) (by positivity)
  refine ⟨d / 2, K, r₀, by positivity, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hdelt : (d / 2) * r / B = (d * r / B) / 2 := by ring
  have hdcost : d * r / B ≤ c₀ * r / B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdc hr.le) hBp.le
  have hdz : 0 ≤ d * r / B := by positivity
  have hn : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hstrip q χ r t B σ hr hrr ht3 hB hlocal.1 hlocal.2
    rw [hdelt] at hσ
    linarith
  have hrad : (d / 2) * r / B ≤ r / 4 := by
    have hnumer : (d / 2) * r ≤ r / 4 := by nlinarith
    exact (div_le_div_of_nonneg_right hnumer hBp.le).trans
      (div_le_self (by positivity) hB)
  have hz := mrt_moving_real_point_norm hr (by linarith) hσ2
  have hn' : DirichletCharacter.LFunction χ (mrtMovingPoint r t (mrtMovingRealPoint r σ)) ≠ 0 := by
    rwa [mrt_moving_real_point hr]
  have hsep : ∀ ρ ∈ mrtDiskZeros (mrtMovingLFunction χ r t),
      d / (6 * B) ≤ ‖mrtMovingRealPoint r σ - ρ‖ := by
    intro ρ hρ
    have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
    let v := (mrtMovingPoint r t ρ).im
    have hv : |v - t| ≤ 3 * r := by
      have hi := (Complex.abs_im_le_norm ρ).trans (hρn.trans (by norm_num : (7 / 8 : ℝ) ≤ 1))
      have he : v - t = 3 * r * ρ.im := by
        dsimp [v, mrtMovingPoint]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, mul_zero, zero_add, add_zero]
        ring
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)]
      nlinarith
    have hvt : 3 * r < |v| := by
      have hh := abs_add_le (t - v) v
      rw [sub_add_cancel, abs_sub_comm] at hh
      linarith
    have hβ : (mrtMovingPoint r t ρ).re < 1 - c₀ * r / B := by
      by_contra! hh
      have he : (((mrtMovingPoint r t ρ).re : ℝ) : ℂ) + Complex.I * (v : ℂ) =
          mrtMovingPoint r t ρ := by dsimp [v]; apply Complex.ext <;> simp
      apply hstrip q χ r v B (mrtMovingPoint r t ρ).re hr hrr hvt hB
        (hg v hv).1 (hg v hv).2 hh
      rw [he]
      exact mrt_moving_zero_physical χ hr hρ
    have hgap : (d * r / B) / 2 ≤ σ - (mrtMovingPoint r t ρ).re := by
      rw [hdelt] at hσ
      linarith
    have hre : (mrtMovingRealPoint r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, mrtMovingRealPoint, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = ((d * r / B) / 2) / (3 * r) := by field_simp; norm_num
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (mrtMovingRealPoint r σ - ρ).re := hre.symm
      _ ≤ |(mrtMovingRealPoint r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := mrt_moving_logderiv_norm χ hr ht3 hBp hlocal.1 hz hn'
    (show 0 < d / (6 * B) by positivity) hsep
  rw [mrt_moving_real_point hr] at hh
  refine ⟨hn, hh.trans ?_⟩
  change ((mrtCharacterLogDerivativeConstant + P / (d / (6 * B))) * B) / (3 * r) ≤ _
  have hmul : mrtCharacterLogDerivativeConstant * B ≤ mrtCharacterLogDerivativeConstant * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) mrtCharacterLogDerivativeConstant_pos.le
  have heq : P / (d / (6 * B)) = 6 * P * B / d := by field_simp
  rw [heq]
  have halg : (mrtCharacterLogDerivativeConstant + 6 * P * B / d) * B / (3 * r) =
      (mrtCharacterLogDerivativeConstant * B / 3 + (2 * P / d) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped Classical Topology
theorem MRTWeakHurwitzGrowthInput.strip_logderiv [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 - c * mrtVKRadius (2 * t) / mrtVKWeight q (2 * t) ≤ σ →
      σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨c, K, r₂, hc, hK, hr₂, hb⟩ := mrt_moving_strip_logderiv
  have hrzero : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ)) / 16) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).div_const 16
  have hrsmall := hrzero.eventually (gt_mem_nhds (lt_min hr₁ hr₂))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp hrsmall
  let T₀ := max T (max 7 (Real.exp (max H₀ 1)))
  have hT₀ : 0 < T₀ := hT.trans_le (le_max_left _ _)
  refine ⟨c / (16 * D), 16 * K * D ^ 2, T₀, by positivity, by positivity, hT₀, ?_⟩
  intro q _ χ t σ ht hσ hσr
  have htT : T ≤ |t| := (le_max_left _ _).trans ht
  have ht7 : 7 ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htE : Real.exp (max H₀ 1) ≤ |t| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hHmax : max H₀ 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hH : 1 ≤ mrtVKLog (2 * t) := (le_max_right _ _).trans hHmax
  have hsmall := hH₀ _ ((le_max_left _ _).trans hHmax)
  have hr1 : mrtVKRadius (2 * t) / 16 ≤ r₁ := (le_of_lt hsmall).trans (min_le_left _ _)
  have hr2 : mrtVKRadius (2 * t) / 16 ≤ r₂ := (le_of_lt hsmall).trans (min_le_right _ _)
  let r := mrtVKRadius (2 * t) / 16
  have hH0 : 0 < mrtVKLog (2 * t) := mrt_VKLog_pos (2 * t)
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hH0 _) (by norm_num)
  have hrle : r ≤ 1 / 16 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 16)
    exact Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num)
  have hheight : 6 * r < |t| := by linarith
  have hw : 1 ≤ mrtVKWeight q (2 * t) := mrt_VKWeight_ge_one hH
  have hbudget : 1 ≤ D * mrtVKWeight q (2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw)]
  have hgrowth := hg t htT hH hr1 q χ
  have hh := hb q χ r t (D * mrtVKWeight q (2 * t)) σ hr hr2 hheight hbudget
    hgrowth (by
      convert! hσ using 1
      dsimp [r]
      congr 1
      ring) hσr
  have hrinv : r⁻¹ = 16 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [inv_div, div_eq_mul_inv, mrtVKRadius, Real.rpow_neg hH0.le, inv_inv]
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply le_of_eq
  rw [div_eq_mul_inv, hrinv]
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex
theorem mrt_zeta_logderiv_right_bound [Fact ZetaOrigin] : ∃ C : ℝ, 0 < C ∧
    ∀ δ t : ℝ, 0 < δ →
      ‖(deriv riemannZeta) (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / δ + C := by
  obtain ⟨C, hC, hb⟩ := modFive_logderiv_right_bound
  refine ⟨C + Real.log 5, by positivity, ?_⟩
  intro δ t hδ
  let s : ℂ := (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hs : 1 < s.re := by simpa [s] using hδ
  have he := mrt_principal_logderiv_error (q := 5) hs
  norm_num only [Nat.cast_ofNat] at he
  have hh := hb (1 : DirichletCharacter ℂ 5) δ t hδ
  have hnorm : ‖logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s‖ ≤
      1 / δ + C := by
    simpa only [logDeriv_apply, neg_div, norm_neg] using hh
  have hx := norm_sub_le (logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s)
    (logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s - logDeriv riemannZeta s)
  rw [sub_sub_cancel] at hx
  change ‖logDeriv riemannZeta s‖ ≤ _
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped Topology
theorem MRTWeakHurwitzGrowthInput.zeta_right_growth [Fact ZetaOrigin] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ σ t : ℝ, T ≤ |t| → 1 < σ →
      ‖(deriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (mrtVKLog (2 * t)) ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, hT₀, hb⟩ := h.logderiv
  obtain ⟨C₁, hC₁, hright⟩ := mrt_zeta_logderiv_right_bound
  refine ⟨16 * C₀ + 16 + C₁, max T₀ 2, by positivity,
    lt_of_lt_of_le hT₀ (le_max_left _ _), ?_⟩
  intro σ t ht hσ
  have ht₀ : T₀ ≤ |t| := (le_max_left _ _).trans ht
  have ht₂ : 2 ≤ |t| := (le_max_right _ _).trans ht
  let H := mrtVKLog (2 * t)
  have hH : 1 ≤ H := by
    have hh : Real.exp 1 ≤ |2 * t| + 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hh
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have h13 : 1 ≤ H ^ (1 / 3 : ℝ) := Real.one_le_rpow hH (by norm_num)
  have hlog : Real.log H ≤ 3 * H ^ (1 / 3 : ℝ) := by
    have hh := Real.log_le_rpow_div hH0.le (by norm_num : (0 : ℝ) < 1 / 3)
    linarith
  have hweight : mrtVKWeight 1 (2 * t) ≤ 4 * H ^ (1 / 3 : ℝ) := by
    simp only [mrtVKWeight, Nat.cast_one, Real.log_one, add_zero]
    dsimp only [H] at hlog h13
    linarith
  have hw0 : 0 ≤ mrtVKWeight 1 (2 * t) := zero_le_one.trans (mrt_VKWeight_ge_one (q := 1) hH)
  have hpower : (H ^ (1 / 3 : ℝ)) ^ 2 * H ^ (2 / 3 : ℝ) ≤ H ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, ← Real.rpow_add hH0]
    norm_num only [Nat.cast_ofNat]
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hsmall : H ^ (2 / 3 : ℝ) ≤ H ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  by_cases hs : σ ≤ 1 + mrtVKRadius (2 * t) / 16
  · have hh := hb 1 (1 : DirichletCharacter ℂ 1) t σ ht₀ hσ hs
    simp only [DirichletCharacter.LFunction_modOne_eq] at hh
    rw [mul_comm Complex.I (t : ℂ)] at hh
    apply hh.trans
    have hw : (mrtVKWeight 1 (2 * t)) ^ 2 ≤ 16 * (H ^ (1 / 3 : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (4 * H ^ (1 / 3 : ℝ) - mrtVKWeight 1 (2 * t))]
    have hb' := mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hH0.le (2 / 3 : ℝ))
    dsimp only [H] at hpower hsmall
    nlinarith [mul_le_mul_of_nonneg_left hpower hC₀.le, sq_nonneg (mrtVKLog (2 * t))]
  · have hh := hright (σ - 1) t (by linarith)
    have he : (1 + (σ - 1) : ℝ) = σ := by ring
    rw [he] at hh
    have hinv : 1 / (σ - 1) ≤ 16 * H ^ (2 / 3 : ℝ) := by
      have hr : 0 < mrtVKRadius (2 * t) := Real.rpow_pos_of_pos hH0 _
      have hh' : mrtVKRadius (2 * t) / 16 ≤ σ - 1 := by linarith
      apply (one_div_le_one_div_of_le (div_pos hr (by norm_num)) hh').trans_eq
      dsimp only [mrtVKRadius, H]
      rw [one_div, inv_div, Real.rpow_neg (mrt_VKLog_pos (2 * t)).le,
        div_eq_mul_inv, inv_inv]
    have hHsq : 1 ≤ H ^ 2 := by nlinarith
    dsimp only [H] at hsmall hHsq
    nlinarith [mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 16),
      mul_le_mul_of_nonneg_left hHsq hC₁.le,
      mul_nonneg (show 0 ≤ 16 * C₀ by positivity) (sq_nonneg (mrtVKLog (2 * t)))]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Metric Set Filter
open scoped Topology
theorem mrt_zeta_compact_strip (B : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ s : ℂ,
      1 - a ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖mrtZetaPoleCorrection s‖ ≤ C := by
  let U := |B| + 1
  obtain ⟨σ₀, hσ₀, hz⟩ := Erdos970.ZetaNoZerosInBox U
  let A := max σ₀ (1 / 2)
  have hA : A < 1 := max_lt hσ₀ (by norm_num)
  have hAh : 1 / 2 ≤ A := le_max_right _ _
  have hnon (s : ℂ) (hs : A ≤ s.re) (hn : ‖s‖ ≤ U) : riemannZeta s ≠ 0 := by
    have hi := (Complex.abs_im_le_norm s).trans hn
    have hh := hz s.im hi s.re ((le_max_left _ _).trans hs)
    simpa only [Complex.re_add_im] using hh
  obtain ⟨C₀, hC₀⟩ := Erdos970.riemannZetaLogDerivResidueBigO.bound
  have he : ∀ᶠ s : ℂ in 𝓝[({1}ᶜ)] 1, ‖mrtZetaPoleCorrection s‖ ≤ C₀ := by
    filter_upwards [hC₀] with s hs
    simpa only [mrtZetaPoleCorrection, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  let K : Set ℂ := closedBall 0 U ∩ {s : ℂ | A ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) U).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hE : IsCompact (K \ ball (1 : ℂ) r) := hK.diff isOpen_ball
  have hcont : ContinuousOn mrtZetaPoleCorrection (K \ ball (1 : ℂ) r) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro heq
      apply hs.2
      rw [heq]
      exact mem_ball_self hr
    have hn : riemannZeta s ≠ 0 := hnon s hs.1.2 (by simpa using hs.1.1)
    have hd := (analyticOn_riemannZeta s hs1).deriv.continuousAt
    have hc := (differentiableAt_riemannZeta hs1).continuousAt
    exact ((hd.neg.div hc hn).sub
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs1))).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hE.exists_bound_of_continuousOn hcont
  refine ⟨1 - A, max 0 (max C₀ C₁), by linarith, by linarith, le_max_left _ _, ?_⟩
  intro s hs hn hs1
  have hsA : A ≤ s.re := by linarith
  have hnU : ‖s‖ ≤ U := hn.trans (by dsimp [U]; linarith [le_abs_self B])
  refine ⟨hnon s hsA hnU, ?_⟩
  by_cases hsr : s ∈ ball (1 : ℂ) r
  · exact (hlocal ⟨hsr, hs1⟩).trans ((le_max_left C₀ C₁).trans (le_max_right _ _))
  · have hm : s ∈ K \ ball (1 : ℂ) r := by
      exact ⟨⟨by simpa only [mem_closedBall, dist_zero_right] using hnU, hsA⟩, hsr⟩
    exact (hC₁ s hm).trans ((le_max_right C₀ C₁).trans (le_max_right _ _))
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter
open scoped Topology
theorem MRTWeakHurwitzGrowthInput.zeta_sparse_rectangle [Fact ZetaOrigin] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∀ s : ℂ,
      1 - L ^ (-(3 / 4 : ℝ)) ≤ s.re → s.re ≤ 2 →
      |s.im| ≤ 4 * Real.exp (2 * L) → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖mrtZetaPoleCorrection s‖ ≤ C * L ^ 2 := by
  obtain ⟨c, C₀, T₀, hc, hC₀, hT₀, hstrip⟩ := h.strip_logderiv
  obtain ⟨C₁, T₁, hC₁, hT₁, hright⟩ := h.zeta_right_growth
  let T := max 2 (max T₀ T₁)
  obtain ⟨a, B, ha, _, hB, hcompact⟩ := mrt_zeta_compact_strip (T + 2)
  have hdecay := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
    (gt_mem_nhds (lt_min ha (by norm_num : (0 : ℝ) < 1 / 2)))
  have he := (mrt_sparse_contour_budget hc).and
    (hdecay.and ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (Real.log 11))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp he
  refine ⟨C₀ + 9 * C₁ + B + 1, L₀, by positivity, ?_⟩
  intro L hL s hσ hσ2 ht hs1
  obtain ⟨hbudget, hδ, hL1, hL11⟩ := hL₀ L hL
  have hLa : L ^ (-(3 / 4 : ℝ)) ≤ a := hδ.le.trans (min_le_left _ _)
  have hLh : L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := hδ.le.trans (min_le_right _ _)
  have hσh : 1 / 2 ≤ s.re := by linarith
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  by_cases hheight : T ≤ |s.im|
  · have ht₀ : T₀ ≤ |s.im| := (le_max_left _ _).trans ((le_max_right _ _).trans hheight)
    have ht₁ : T₁ ≤ |s.im| := (le_max_right _ _).trans ((le_max_right _ _).trans hheight)
    have ht₂ : 2 ≤ |s.im| := (le_max_left _ _).trans hheight
    have hpar := hbudget s.im ht
    have hH := mrt_sparse_contour_height hL11 (by linarith) ht
    have hsrep : ((s.re : ℂ) + Complex.I * (s.im : ℂ)) = s := by
      rw [mul_comm]
      exact Complex.re_add_im s
    have hg : riemannZeta s ≠ 0 ∧
        ‖(deriv riemannZeta) s / riemannZeta s‖ ≤ (C₀ + 9 * C₁) * L ^ 2 := by
      by_cases hsupper : s.re ≤ 1 + mrtVKRadius (2 * s.im) / 16
      · have hh := hstrip 1 (1 : DirichletCharacter ℂ 1) s.im s.re ht₀
          (by linarith [hpar.1]) hsupper
        simp only [DirichletCharacter.LFunction_modOne_eq, hsrep] at hh
        exact ⟨hh.1, hh.2.trans (by
          have hh' := mul_le_mul_of_nonneg_left hpar.2 hC₀.le
          nlinarith [mul_nonneg hC₁.le (sq_nonneg L)])⟩
      · have hσ1 : 1 < s.re := by
          have hr := Real.rpow_pos_of_pos (mrt_VKLog_pos (2 * s.im)) (-(2 / 3 : ℝ))
          change 0 < mrtVKRadius (2 * s.im) at hr
          linarith
        have hh := hright s.re s.im ht₁ hσ1
        rw [Complex.re_add_im] at hh
        refine ⟨riemannZeta_ne_zero_of_one_le_re hσ1.le, hh.trans ?_⟩
        have hH0 := (mrt_VKLog_pos (2 * s.im)).le
        have hh' : (mrtVKLog (2 * s.im)) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
        have hh'' := mul_le_mul_of_nonneg_left hh' hC₁.le
        nlinarith [mul_nonneg hC₀.le (sq_nonneg L)]
    have hi : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hn : 1 ≤ ‖s - 1‖ := by
        have hh := Complex.abs_im_le_norm (s - 1)
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at hh
        linarith
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
    refine ⟨hg.1, ?_⟩
    unfold mrtZetaPoleCorrection
    have hh := norm_sub_le (-(deriv riemannZeta) s / riemannZeta s) ((s - 1)⁻¹)
    rw [neg_div, norm_neg] at hh
    rw [neg_div]
    nlinarith [mul_nonneg hB (sq_nonneg L)]
  · have hn : ‖s‖ ≤ T + 2 := by
      have hh := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
      linarith
    have hh := hcompact s (by linarith) hn hs1
    refine ⟨hh.1, hh.2.trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hLsq hB,
      mul_nonneg hC₀.le (sq_nonneg L), mul_nonneg hC₁.le (sq_nonneg L)]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter Set
open scoped Topology
lemma mrt_zeta_logderiv_of_correction {s : ℂ} {B D : ℝ}
    (hc : ‖mrtZetaPoleCorrection s‖ ≤ B) (hi : ‖(s - 1)⁻¹‖ ≤ D) :
    ‖-(deriv riemannZeta) s / riemannZeta s‖ ≤ B + D := by
  have hh := norm_add_le (mrtZetaPoleCorrection s) ((s - 1)⁻¹)
  have he : mrtZetaPoleCorrection s + (s - 1)⁻¹ =
      -(deriv riemannZeta) s / riemannZeta s := by
    unfold mrtZetaPoleCorrection
    ring
  rw [he] at hh
  exact hh.trans (add_le_add hc hi)
theorem MRTWeakHurwitzGrowthInput.riesz_boundary [Fact ZetaOrigin] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ K L₀ : ℝ, 0 < K ∧ ∀ L : ℝ, L₀ ≤ L → 1 ≤ L →
      L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 → ∀ b T u : ℝ,
      1 < b → b ≤ 2 → 2 ≤ T → T ≤ 2 * Real.exp (2 * L) → |u| ≤ T / 2 →
      (∀ s ∈ Rectangle
        (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
        s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0) ∧
      (∀ t ∈ Icc (-T) T,
        ‖-(deriv riemannZeta)
            (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
          riemannZeta
            (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤
          K * L ^ 2) ∧
      (∀ σ ∈ Icc (1 - L ^ (-(3 / 4 : ℝ))) b, ∀ t : ℝ, |t| = T →
        ‖-(deriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ K * L ^ 2) := by
  obtain ⟨C, L₀, hC, hr⟩ := h.zeta_sparse_rectangle
  refine ⟨C + 1, L₀, by positivity, ?_⟩
  intro L hL₀ hL hδ b T u hb hb2 hT hTup hu
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hδ0 : 0 < L ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hheight {t : ℝ} (ht : |t| ≤ T) :
      |t + u| ≤ 4 * Real.exp (2 * L) := by
    have hh := abs_add_le t u
    linarith [Real.exp_pos (2 * L)]
  have happ {σ t : ℝ} (hσ : 1 - L ^ (-(3 / 4 : ℝ)) ≤ σ)
      (hσ2 : σ ≤ 2) (ht : |t| ≤ T)
      (hne : (σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I ≠ 1) :=
    hr L hL₀ ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)
      (by simpa using hσ) (by simpa using hσ2) (by simpa using hheight ht) hne
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hs1
    have hab : 1 - L ^ (-(3 / 4 : ℝ)) ≤ b := by linarith
    have hm : s.re ∈ Icc (1 - L ^ (-(3 / 4 : ℝ))) b ∧ s.im ∈ Icc (-T) T := by
      simpa [Rectangle, Complex.mem_reProdIm, uIcc_of_le hab,
        uIcc_of_le (show -T ≤ T by linarith)] using hs
    exact (hr L hL₀ (s + (u : ℂ) * Complex.I) (by simpa using hm.1.1)
      (by simpa using hm.1.2.trans hb2)
      (by simpa using hheight (abs_le.mpr hm.2)) hs1).1
  · intro t ht
    let s : ℂ := ((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) +
      (t : ℂ) * Complex.I + (u : ℂ) * Complex.I
    have hn : L ^ (-(3 / 4 : ℝ)) ≤ ‖s - 1‖ := by
      have hh := Complex.abs_re_le_norm (s - 1)
      have he : (s - 1).re = -L ^ (-(3 / 4 : ℝ)) := by simp [s]
      rw [he, abs_neg, abs_of_nonneg hδ0.le] at hh
      exact hh
    have hs1 : s ≠ 1 := by intro he; simp [he] at hn; linarith
    have hi : ‖(s - 1)⁻¹‖ ≤ L ^ 2 := by
      rw [norm_inv]
      have hi := one_div_le_one_div_of_le hδ0 hn
      simp only [one_div] at hi
      apply hi.trans
      rw [← Real.rpow_neg hL0.le, neg_neg, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hc := (happ le_rfl (by linarith) (abs_le.mpr ht) hs1).2
    exact (mrt_zeta_logderiv_of_correction hc hi).trans_eq (by ring)
  · intro σ hσ t ht
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I
    have hn : 1 ≤ ‖s - 1‖ := by
      have hh := Complex.abs_im_le_norm (s - 1)
      have ha := abs_add_le (t + u) (-u)
      rw [add_neg_cancel_right, abs_neg, ht] at ha
      have he : (s - 1).im = t + u := by simp [s]
      rw [he] at hh
      linarith
    have hs1 : s ≠ 1 := by intro he; norm_num [he] at hn
    have hi : ‖(s - 1)⁻¹‖ ≤ L ^ 2 := by
      rw [norm_inv]
      have hi : ‖s - 1‖⁻¹ ≤ 1 := by
        simpa only [one_div, inv_one] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
      exact hi.trans hLsq
    have hc := (happ hσ.1 (hσ.2.trans hb2) ht.le hs1).2
    exact (mrt_zeta_logderiv_of_correction hc hi).trans_eq (by ring)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Set MeasureTheory
open scoped Classical
noncomputable def mrtRieszSquare (x : ℝ) : ℂ :=
  (((max (1 - x) 0) ^ 2 : ℝ) : ℂ)
noncomputable def mrtRieszKernel (x : ℝ) (s : ℂ) : ℂ :=
  2 * (x : ℂ) ^ s / (s * (s + 1) * (s + 2))
lemma mrt_riesz_square_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin mrtRieszSquare s (2 / (s * (s + 1) * (s + 2))) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (show 0 < s.re + 1 by linarith))
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simpa using (show 0 < s.re + 2 by linarith))
  have h11 := hasMellin_add h1.1 h1.1
  have hd := hasMellin_sub h0.1 h11.1
  have hf := hasMellin_add hd.1 h2.1
  have he : ∀ t ∈ Ioi (0 : ℝ), mrtRieszSquare t =
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        ((Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t +
         (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) +
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (2 : ℂ)) t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp only [mrtRieszSquare, max_eq_left (sub_nonneg.mpr ht1), indicator_of_mem hm,
        Complex.cpow_one, Complex.cpow_ofNat, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [mrtRieszSquare, indicator_of_notMem hm, max_eq_right (by linarith : 1 - t ≤ 0)]
  have hc : MellinConvergent mrtRieszSquare s :=
    hf.1.congr_fun (fun t ht => by rw [he t ht]) measurableSet_Ioi
  refine ⟨hc, ?_⟩
  calc
    mellin mrtRieszSquare s = mellin (fun t =>
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        ((Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t +
         (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) +
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (2 : ℂ)) t) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [he t ht]
    _ = 1 / s - (1 / (s + 1) + 1 / (s + 1)) + 1 / (s + 2) := by
      rw [hf.2, hd.2, h11.2, h0.2, h1.2, h2.2]
    _ = _ := by
      have hs0 : s ≠ 0 := by intro h; simp [h] at hs
      have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hs2 : s + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      field_simp
      ring
lemma mrt_riesz_square_continuous : Continuous mrtRieszSquare := by
  unfold mrtRieszSquare
  fun_prop
lemma mrt_riesz_kernel_factor (x : ℝ) (s : ℂ) :
    mrtRieszKernel x s = modFivePerronKernel x s * (2 / (s + 2)) := by
  unfold mrtRieszKernel modFivePerronKernel
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
lemma mrt_riesz_kernel_vertical {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * x ^ σ / (1 + t ^ 2) := by
  have hl : (2 : ℝ) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 2‖ := by
    have hh := Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I + 2)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_zero, sub_self, add_zero] at hh
    norm_num at hh
    linarith
  have hf : ‖(2 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I + 2)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_one (by linarith)).mpr hl
  rw [mrt_riesz_kernel_factor, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans
    (modFive_perron_kernel_vertical hx hσ t)
lemma mrt_riesz_kernel_integrable {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h2 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 2 ≠ 0 := by
    intro t he
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith
  have hc : Continuous (fun t : ℝ => mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp only [mrt_riesz_kernel_factor]
    apply Continuous.mul
    · unfold modFivePerronKernel
      apply Continuous.div
      · exact (show Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) by
          fun_prop).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      · fun_prop
      · intro t
        apply mul_ne_zero
        · intro he
          have hh := congrArg Complex.re he
          norm_num at hh
          linarith
        · intro he
          have hh := congrArg Complex.re he
          norm_num at hh
          linarith
    · exact continuous_const.div (by fun_prop) h2
  have hm : Integrable (fun t : ℝ => 4 * x ^ σ / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_sq.const_mul (4 * x ^ σ))
  exact hm.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (mrt_riesz_kernel_vertical hx hσ))
lemma mrt_riesz_square_verticalIntegrable {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin mrtRieszSquare) σ := by
  apply (mrt_riesz_kernel_integrable (by norm_num : (0 : ℝ) < 1) hσ).congr
  filter_upwards [] with t
  have hs : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa using (show 0 < σ by linarith)
  rw [(mrt_riesz_square_hasMellin hs).2]
  simp [mrtRieszKernel]
theorem mrt_riesz_inversion {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.VerticalIntegral' (mrtRieszKernel x) σ = mrtRieszSquare (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ mrtRieszSquare (one_div_pos.mpr hx)
    (mrt_riesz_square_hasMellin (by simpa using hsp)).1
    (mrt_riesz_square_verticalIntegrable hσ) (mrt_riesz_square_continuous.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin mrtRieszSquare ((σ : ℂ) + (t : ℂ) * Complex.I) =
          mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (mrt_riesz_square_hasMellin (by simpa using hsp)).2]
    unfold mrtRieszKernel
    ring
  have hconst : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [Erdos970.VerticalIntegral', Erdos970.VerticalIntegral, mellinInv,
    smul_eq_mul, ← mul_assoc, hconst]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (hpoint t).symm
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Erdos970
open scoped BigOperators
lemma mrt_riesz_term_kernel (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * mrtRieszKernel x s =
      a n * mrtRieszKernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold mrtRieszKernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring
lemma mrt_riesz_term_integrable (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [mrt_riesz_term_kernel a hn hx]
    exact (mrt_riesz_kernel_integrable (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)
lemma mrt_riesz_term_norm (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  congr 1
  simp [LSeries.norm_term_eq]
theorem mrt_riesz_series_interchange (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    VerticalIntegral' (fun s => LSeries a s * mrtRieszKernel x s) σ =
      ∑' n : ℕ, VerticalIntegral'
        (fun s => LSeries.term a s n * mrtRieszKernel x s) σ := by
  have hi := mrt_riesz_kernel_integrable hx hσ
  have hterms := fun n => mrt_riesz_term_integrable a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [mrt_riesz_term_norm, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm
lemma mrt_riesz_term_value (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    VerticalIntegral' (fun s => LSeries.term a s n * mrtRieszKernel x s) σ =
      a n * mrtRieszSquare ((n : ℝ) / x) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * mrtRieszKernel x s) =
      fun s => a n * mrtRieszKernel (x / (n : ℝ)) s := by
    funext s
    exact mrt_riesz_term_kernel a hn hx s
  rw [hk]
  have hconst : VerticalIntegral' (fun s => a n * mrtRieszKernel (x / (n : ℝ)) s) σ =
      a n * VerticalIntegral' (mrtRieszKernel (x / (n : ℝ))) σ := by
    simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst, mrt_riesz_inversion (div_pos hx hn') hσ]
  congr 2
  field_simp
theorem mrt_riesz_finite_sum (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    VerticalIntegral' (fun s => LSeries a s * mrtRieszKernel x s) σ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * mrtRieszSquare ((n : ℝ) / x) := by
  rw [mrt_riesz_series_interchange a hx hσ ha]
  have hz : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      VerticalIntegral' (fun s => LSeries.term a s n * mrtRieszKernel x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [VerticalIntegral', VerticalIntegral]
    · rw [mrt_riesz_term_value a hn0 hx hσ]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hlarge : ⌊x⌋₊ < n := by
        by_contra! h
        exact hn (Finset.mem_Icc.mpr ⟨hn1, h⟩)
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hlarge
      have hquot : 1 ≤ (n : ℝ) / x := (le_div_iff₀ hx).mpr (by linarith)
      simp [mrtRieszSquare, max_eq_right (by linarith : 1 - (n : ℝ) / x ≤ 0)]
  rw [tsum_eq_sum hz]
  apply Finset.sum_congr rfl
  intro n hn
  exact mrt_riesz_term_value a (by have hh := (Finset.mem_Icc.mp hn).1; omega) hx hσ
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma halasz_dyadic_prime_log_mass {Y : ℝ} (hY : 2 ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) :
    (∑ p ∈ P, Real.log (p:ℝ)) ≤ (2*Real.log 4)*Y := by
  have hsub : P ⊆ (Icc 0 ⌊2*Y⌋₊).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,
      (Nat.le_floor_iff (by linarith : 0 ≤ 2*Y)).mpr (hP p hp).2.2⟩,(hP p hp).1⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p:ℝ)) hsub
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  have ht := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ 2*Y)
  rw [Chebyshev.theta_eq_sum_Icc] at ht
  exact hs.trans (by convert! ht using 1; ring)
theorem halasz_sparse_prime_card_bound {Y : ℝ} (hY : 2 ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (a : ℕ → ℂ) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      (2*Real.log 4)*(S.card:ℝ)*Y*(∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)) := by
  let D := ∑ p ∈ P, Real.log (p:ℝ)
  have hlog (p : ℕ) (hp : p ∈ P) : 0 < Real.log (p:ℝ) :=
    Real.log_pos (by exact_mod_cast (hP p hp).1.one_lt)
  have hD : 0 ≤ D := sum_nonneg (fun p hp => (hlog p hp).le)
  have hkernel (t s : ℝ) :
      ‖mrtExponentialPolynomial P (fun p => (Real.log (p:ℝ):ℂ))
        (fun p => -Real.log (p:ℝ)) (t-s)‖ ≤ D := by
    unfold mrtExponentialPolynomial
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p hp
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hlog p hp),
      Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  have hh := mrt_sparse_divided_weight_energy P P (Subset.refl _) (fun p => Real.log (p:ℝ))
    (fun p => -Real.log (p:ℝ)) a (fun p hp => (hlog p hp).le) hlog S hsep
    (show (0:ℝ) ≤ 0 by rfl) hD (fun t _ s _ => by simpa using hkernel t s)
  simp only [mul_zero,zero_add] at hh
  have hm : 0 ≤ ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) :=
    sum_nonneg (fun p hp => div_nonneg (sq_nonneg _) (hlog p hp).le)
  calc
    _ ≤ ((S.card:ℝ)*D)*(∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)) := hh
    _ ≤ ((S.card:ℝ)*((2*Real.log 4)*Y))*(∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (halasz_dyadic_prime_log_mass hY P hP) (Nat.cast_nonneg _)) hm
    _ = _ := by ring
lemma halasz_sparse_small_scale {L Y : ℝ} (hL : 1 ≤ L)
    (hY : Real.log Y ≤ 2*L^(3/4:ℝ)*Real.log L) :
    1 ≤ Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2 := by
  have hL0 : 0 < L := by linarith
  have hp : 0 < L^(3/4:ℝ) := Real.rpow_pos_of_pos hL0 _
  have hy : Real.log Y/L^(3/4:ℝ) ≤ 2*Real.log L := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [hY]
  have he : 1 ≤ Real.exp (-Real.log Y/L^(3/4:ℝ)+2*Real.log L) :=
    Real.one_le_exp_iff.mpr (by rw [neg_div]; linarith only [hy])
  have hs : Real.exp (2*Real.log L) = L^2 := by
    rw [show 2*Real.log L=Real.log L+Real.log L by ring,Real.exp_add,Real.exp_log hL0]
    ring
  rwa [Real.exp_add,hs] at he
theorem halasz_sparse_small_primes {L Y : ℝ} (hL : 1 ≤ L) (hY : 2 ≤ Y)
    (hscale : Real.log Y ≤ 2*L^(3/4:ℝ)*Real.log L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (a : ℕ → ℂ) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      (2*Real.log 4)*(Y+(S.card:ℝ)*Y*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2)*
        ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) := by
  apply (halasz_sparse_prime_card_bound hY P hP a S hsep).trans
  have hm : 0 ≤ ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) := sum_nonneg (fun p hp =>
    div_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_le)))
  have hfactor := mul_le_mul_of_nonneg_left (halasz_sparse_small_scale hL hscale)
    (show 0 ≤ (S.card:ℝ)*Y by positivity)
  apply mul_le_mul_of_nonneg_right _ hm
  have hlog : 0 ≤ 2*Real.log 4 := by positivity
  have hy0 : 0 ≤ Y := by linarith
  nlinarith only [hfactor,hlog,hy0]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def mrtRieszPrimeWeight (Y : ℝ) (n : ℕ) : ℝ :=
  4 * (max (1 - (n : ℝ) / (4 * Y)) 0) ^ 2
noncomputable def mrtRieszPrimeSupport (Y : ℝ) : Finset ℕ := Icc 1 ⌊4 * Y⌋₊
lemma mrt_riesz_prime_weight_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ mrtRieszPrimeWeight Y n := by
  unfold mrtRieszPrimeWeight
  positivity
lemma mrt_riesz_prime_support {Y : ℝ} (hY : 2 ≤ Y) {p : ℕ}
    (hp : p.Prime) (hpY : (p : ℝ) ≤ 2 * Y) : p ∈ mrtRieszPrimeSupport Y := by
  apply mem_Icc.mpr
  refine ⟨hp.one_le, (Nat.le_floor_iff (by linarith : 0 ≤ 4 * Y)).mpr ?_⟩
  linarith
lemma mrt_riesz_prime_weight_ge_one {Y : ℝ} (hY : 2 ≤ Y) {p : ℕ}
    (hpY : (p : ℝ) ≤ 2 * Y) : 1 ≤ mrtRieszPrimeWeight Y p := by
  have hY0 : 0 < Y := by linarith
  have hr : (p : ℝ) / (4 * Y) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Y)).mpr
    linarith
  have hm : 1 / 2 ≤ max (1 - (p : ℝ) / (4 * Y)) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  unfold mrtRieszPrimeWeight
  nlinarith [sq_nonneg (max (1 - (p : ℝ) / (4 * Y)) 0 - 1 / 2)]
theorem mrt_sparse_prime_of_riesz_kernel
    (hkernel : ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
      2 * L ^ (3 / 4 : ℝ) * Real.log L < Real.log Y →
      ∀ u : ℝ, |u| ≤ 2 * Real.exp L →
      ‖mrtExponentialPolynomial (mrtRieszPrimeSupport Y)
        (fun n => (mrtRieszPrimeWeight Y n * ArithmeticFunction.vonMangoldt n : ℝ))
        (fun n => -Real.log (n : ℝ)) u‖ ≤
          C * Y / (1 + u ^ 2) + C * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2) :
    HalaszPrimeSparseInput := by
  obtain ⟨C, L₀, hC, hk⟩ := hkernel
  let D := 2 * Real.log 4 + 8 * C
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, L₀, hD, ?_⟩
  intro L Y hL₀ hL hY P hP a S hheight hsep
  have hmass : 0 ≤ ∑ p ∈ P, ‖a p‖ ^ 2 / Real.log (p : ℝ) := by
    apply sum_nonneg
    intro p hp
    apply div_nonneg (sq_nonneg _)
    exact Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_le)
  have hE : 0 ≤ Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2 := by positivity
  have hY0 : 0 ≤ Y := by linarith
  have hfactor : 0 ≤ Y + (S.card : ℝ) * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2 := by
    positivity
  by_cases hs : Real.log Y ≤ 2 * L ^ (3 / 4 : ℝ) * Real.log L
  · apply (halasz_sparse_small_primes hL hY hs P hP a S hsep).trans
    apply mul_le_mul_of_nonneg_right _ hmass
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hfactor
  · have hPK : P ⊆ mrtRieszPrimeSupport Y := by
      intro p hp
      exact mrt_riesz_prime_support hY (hP p hp).1 (hP p hp).2.2
    have hh := mrt_sparse_prime_gram (mrtRieszPrimeSupport Y) P hPK
      (fun p hp => (hP p hp).1) (mrtRieszPrimeWeight Y)
      (fun n _ => mrt_riesz_prime_weight_nonneg Y n)
      (fun p hp => mrt_riesz_prime_weight_ge_one hY (hP p hp).2.2)
      a S hsep (A := C * Y)
      (D := C * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2)
      (by positivity) (by positivity) (fun t ht s hs' => hk L Y hL₀ hL hY
        (lt_of_not_ge hs) (t - s) (by
          have hr := abs_sub t s
          linarith [hheight t ht, hheight s hs']))
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ hmass
    calc
      _ ≤ (8 * C) * (Y + (S.card : ℝ) * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2) := by
        nlinarith [mul_nonneg (show 0 ≤ 7 * C by positivity)
          (show 0 ≤ (S.card : ℝ) * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by dsimp [D]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) hfactor
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory _root_.Erdos970 Finset ArithmeticFunction
open scoped Classical
noncomputable def mrtMangoldtTwist (u : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((u : ℂ) * Complex.I))
noncomputable def mrtZetaRieszIntegrand (x u : ℝ) (s : ℂ) : ℂ :=
  (-(deriv riemannZeta) (s + (u : ℂ) * Complex.I) /
    riemannZeta (s + (u : ℂ) * Complex.I)) * mrtRieszKernel x s
lemma mrt_mangoldt_twist_term (u : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (mrtMangoldtTwist u) s n =
      LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))
        (s + (u : ℂ) * Complex.I) n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      mrtMangoldtTwist, Complex.cpow_neg, Complex.cpow_add _ _ hnC]
    ring
lemma mrt_mangoldt_twist_summable (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mrtMangoldtTwist u) s := by
  have ht : 1 < (s + (u : ℂ) * Complex.I).re := by simpa using hs
  exact (LSeriesSummable_vonMangoldt ht).congr (fun n => (mrt_mangoldt_twist_term u s n).symm)
lemma mrt_mangoldt_twist_LSeries (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (mrtMangoldtTwist u) s =
      -(deriv riemannZeta) (s + (u : ℂ) * Complex.I) /
        riemannZeta (s + (u : ℂ) * Complex.I) := by
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hs)]
  exact tsum_congr (mrt_mangoldt_twist_term u s)
lemma mrt_mangoldt_twist_phase (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    mrtMangoldtTwist u n = (ArithmeticFunction.vonMangoldt n : ℂ) *
      Complex.exp (((-Real.log (n : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold mrtMangoldtTwist
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 2
  push_cast
  ring
theorem mrt_riesz_mangoldt_finite_sum {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) (u : ℝ) :
    VerticalIntegral' (mrtZetaRieszIntegrand x u) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, mrtMangoldtTwist u n * mrtRieszSquare ((n : ℝ) / x) := by
  have he := mrt_riesz_finite_sum (mrtMangoldtTwist u) hx (by linarith : 1 / 2 ≤ σ)
    (mrt_mangoldt_twist_summable u (by simpa using hσ))
  unfold VerticalIntegral' VerticalIntegral
  unfold VerticalIntegral' VerticalIntegral at he
  rw [← he]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with t
  rw [mrtZetaRieszIntegrand, mrt_mangoldt_twist_LSeries u (by simpa using hσ)]
theorem mrt_riesz_prime_kernel_integral {Y σ : ℝ} (hY : 0 < Y) (hσ : 1 < σ) (u : ℝ) :
    mrtExponentialPolynomial (mrtRieszPrimeSupport Y)
      (fun n => (mrtRieszPrimeWeight Y n * ArithmeticFunction.vonMangoldt n : ℝ))
      (fun n => -Real.log (n : ℝ)) u =
        4 * VerticalIntegral' (mrtZetaRieszIntegrand (4 * Y) u) σ := by
  rw [mrt_riesz_mangoldt_finite_sum (by positivity) hσ]
  unfold mrtExponentialPolynomial mrtRieszPrimeSupport
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [mrt_mangoldt_twist_phase u (by have h := (mem_Icc.mp hn).1; omega)]
  unfold mrtRieszPrimeWeight mrtRieszSquare
  push_cast
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Set MeasureTheory Erdos970 intervalIntegral
lemma mrt_riesz_kernel_differentiableAt {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    DifferentiableAt ℂ (mrtRieszKernel x) s := by
  unfold mrtRieszKernel
  apply DifferentiableAt.div
  · exact ((hasDerivAt_id s).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt.const_mul 2
  · fun_prop
  · exact mul_ne_zero (mul_ne_zero hs hs1) hs2
lemma mrt_riesz_kernel_cubic {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * x ^ σ / |t| ^ 3 := by
  have hn : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 2‖ := by
    simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I + 2)
  have hf : ‖(2 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I + 2)‖ ≤ 2 / |t| := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr ht) hn
  rw [mrt_riesz_kernel_factor, norm_mul]
  calc
    _ ≤ (x ^ σ / t ^ 2) * (2 / |t|) :=
      mul_le_mul (modFive_perron_kernel_horizontal hx σ ht) hf (norm_nonneg _) (by positivity)
    _ = _ := by rw [← sq_abs t]; ring
lemma mrt_riesz_kernel_pole {x : ℝ} (hx : 0 < x) (u : ℝ) :
    ‖mrtRieszKernel x (1 - (u : ℂ) * Complex.I)‖ ≤ 4 * x / (1 + u ^ 2) := by
  have he : (1 : ℂ) - (u : ℂ) * Complex.I = (1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  simpa using mrt_riesz_kernel_vertical hx (by norm_num : (1 / 2 : ℝ) ≤ 1) (-u)
lemma mrt_power_integral_tail {f : ℝ → ℂ} {T D a : ℝ}
    (hT : 0 < T) (ha : 1 < a)
    (hbound : ∀ t ∈ Ioi T, ‖f t‖ ≤ D * t ^ (-a)) :
    ‖∫ t in Ioi T, f t‖ ≤ D * T ^ (1 - a) / (a - 1) := by
  have hi : IntegrableOn (fun t : ℝ => D * t ^ (-a)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) hT).const_mul D
  have he : (∫ t in Ioi T, D * t ^ (-a)) = D * T ^ (1 - a) / (a - 1) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -a < -1) hT]
    rw [show -a + 1 = 1 - a by ring]
    rw [show 1 - a = -(a - 1) by ring]
    simp only [div_neg]
    ring
  exact (norm_integral_le_of_norm_le hi
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbound t ht)).trans_eq he
lemma mrt_rectangle_pole_shift_bound {f : ℂ → ℂ} {a b T B : ℝ} {A : ℂ}
    (hab : a ≤ b)
    (hres : RectangleIntegral' f ((a : ℂ) - Complex.I * (T : ℂ))
      ((b : ℂ) + Complex.I * (T : ℂ)) = A)
    (hup : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B)
    (hdown : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral f b (-T) T - A‖ ≤
      (‖VIntegral f a (-T) T‖ + 2 * B * (b - a)) / (2 * Real.pi) := by
  have htop : ‖HIntegral f a b T‖ ≤ B * (b - a) := by
    have hp : ∀ σ ∈ uIoc a b, ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B := by
      intro σ hσ
      exact hup σ (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hσ))
    simpa only [HIntegral, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hp
  have hbot : ‖HIntegral f a b (-T)‖ ≤ B * (b - a) := by
    have hp : ∀ σ ∈ uIoc a b, ‖f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B := by
      intro σ hσ
      exact hdown σ (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hσ))
    simpa only [HIntegral, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hp
  have hid : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral f b (-T) T - A =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (VIntegral f a (-T) T + HIntegral f a b T - HIntegral f a b (-T)) := by
    rw [← hres]
    simp only [RectangleIntegral', RectangleIntegral, smul_eq_mul, Complex.sub_re,
      Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, one_mul, zero_sub, sub_zero, add_zero, zero_add]
    ring
  rw [hid, norm_mul]
  have hn : ‖1 / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
    simp [Complex.norm_real, Real.norm_eq_abs, Real.pi_pos.le]
  rw [hn]
  have hm : ‖VIntegral f a (-T) T + HIntegral f a b T - HIntegral f a b (-T)‖ ≤
      ‖VIntegral f a (-T) T‖ + 2 * B * (b - a) := by
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
  calc
    _ ≤ (1 / (2 * Real.pi)) * (‖VIntegral f a (-T) T‖ + 2 * B * (b - a)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter Asymptotics
open scoped Topology
lemma mrt_riesz_integrand_simple_pole {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (mrtZetaRieszIntegrand x u - (fun s =>
      mrtRieszKernel x (1 - (u : ℂ) * Complex.I) / (s - (1 - (u : ℂ) * Complex.I))))
      =O[𝓝[≠] (1 - (u : ℂ) * Complex.I)] (1 : ℂ → ℂ) := by
  let p : ℂ := 1 - (u : ℂ) * Complex.I
  have hadd : Tendsto (fun s : ℂ => s + (u : ℂ) * Complex.I) (𝓝[≠] p) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun s : ℂ => s + (u : ℂ) * Complex.I) := by fun_prop
      have hh := hc.continuousAt.tendsto.mono_left
        (show 𝓝[≠] p ≤ 𝓝 p from nhdsWithin_le_nhds)
      have he : p + (u : ℂ) * Complex.I = 1 := by dsimp [p]; ring
      simpa only [he] using hh
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s + (u : ℂ) * Complex.I ≠ 1
      change s ≠ p at hs
      intro he
      apply hs
      dsimp [p]
      linear_combination he
  have hpole : (fun s : ℂ =>
      -(deriv riemannZeta) (s + (u : ℂ) * Complex.I) /
        riemannZeta (s + (u : ℂ) * Complex.I) - (s - p)⁻¹)
      =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have hh := Erdos970.riemannZetaLogDerivResidueBigO.comp_tendsto hadd
    convert! hh using 1
    · funext s
      simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
      congr 1
      dsimp [p]
      ring
  have hk : DifferentiableAt ℂ (mrtRieszKernel x) p := by
    apply mrt_riesz_kernel_differentiableAt hx
    · intro he
      have hh := congrArg Complex.re he
      norm_num [p] at hh
    · intro he
      have hh := congrArg Complex.re he
      norm_num [p] at hh
    · intro he
      have hh := congrArg Complex.re he
      norm_num [p] at hh
  have hb : mrtRieszKernel x =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    hk.continuousAt.isBigO.mono nhdsWithin_le_nhds
  have hd : (fun s : ℂ => mrtRieszKernel x s - mrtRieszKernel x p)
      =O[𝓝[≠] p] (fun s : ℂ => s - p) := hk.isBigO_sub.mono nhdsWithin_le_nhds
  obtain ⟨C₁, hC₁, h₁⟩ := hpole.exists_nonneg
  obtain ⟨C₂, hC₂, h₂⟩ := hb.exists_nonneg
  obtain ⟨C₃, _, h₃⟩ := hd.exists_nonneg
  apply IsBigO.of_bound (C₁ * C₂ + C₃)
  filter_upwards [h₁.bound, h₂.bound, h₃.bound, self_mem_nhdsWithin] with s hs₁ hs₂ hs₃ hs
  change s ≠ p at hs
  simp only [Pi.one_apply, norm_one, mul_one] at hs₁ hs₂ ⊢
  have hq : ‖(mrtRieszKernel x s - mrtRieszKernel x p) / (s - p)‖ ≤ C₃ := by
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs))).mpr hs₃
  have hid : mrtZetaRieszIntegrand x u s - mrtRieszKernel x p / (s - p) =
      (-(deriv riemannZeta) (s + (u : ℂ) * Complex.I) /
        riemannZeta (s + (u : ℂ) * Complex.I) - (s - p)⁻¹) * mrtRieszKernel x s +
          (mrtRieszKernel x s - mrtRieszKernel x p) / (s - p) := by
    unfold mrtZetaRieszIntegrand
    ring
  change ‖mrtZetaRieszIntegrand x u s - mrtRieszKernel x p / (s - p)‖ ≤ _
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul hs₁ hs₂ (norm_nonneg _) hC₁) hq
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Set MeasureTheory _root_.Erdos970
open scoped Topology
lemma mrt_zeta_riesz_residue {x a b T u : ℝ} (hx : 0 < x)
    (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hu : |u| < T)
    (hzero : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0) :
    RectangleIntegral' (mrtZetaRieszIntegrand x u)
      ((a : ℂ) - Complex.I * (T : ℂ)) ((b : ℂ) + Complex.I * (T : ℂ)) =
        mrtRieszKernel x (1 - (u : ℂ) * Complex.I) := by
  have hab : a ≤ b := by linarith
  have hT : 0 < T := (abs_nonneg u).trans_lt hu
  apply ResidueTheoremOnRectangleWithSimplePole' (p := 1 - (u : ℂ) * Complex.I)
  · simpa using hab
  · simp
    linarith
  · rw [rectangle_mem_nhds_iff]
    simpa [Complex.mem_reProdIm, uIoo_of_le hab, uIoo_of_le (show -T ≤ T by linarith),
      Complex.mul_re, Complex.mul_im] using
      (show (a < 1 ∧ 1 < b) ∧ -T < -u ∧ -u < T from ⟨⟨ha1, hb⟩, by
        have := abs_lt.mp hu
        linarith, by have := abs_lt.mp hu; linarith⟩)
  · intro s hs
    have hsr : a ≤ s.re := by
      have hh : s.re ∈ Icc a b ∧ s.im ∈ Icc (-T) T := by
        simpa [Rectangle, Complex.mem_reProdIm, uIcc_of_le hab,
          uIcc_of_le (show -T ≤ T by linarith)] using hs.1
      exact hh.1.1
    have hne : s + (u : ℂ) * Complex.I ≠ 1 := by
      intro he
      apply hs.2
      change s = 1 - (u : ℂ) * Complex.I
      linear_combination he
    have hn := hzero s hs.1 hne
    have hadd : DifferentiableAt ℂ (fun z : ℂ => z + (u : ℂ) * Complex.I) s := by fun_prop
    have hd := ((analyticOn_riemannZeta _ hne).deriv.differentiableAt.comp s hadd).neg
    have hz := (differentiableAt_riemannZeta hne).comp s hadd
    have hk := mrt_riesz_kernel_differentiableAt hx (s := s)
      (by intro he; have hh := congrArg Complex.re he; simp at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; simp at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; norm_num at hh; linarith)
    exact ((hd.div hz hn).mul hk).differentiableWithinAt
  · exact mrt_riesz_integrand_simple_pole hx u
theorem mrt_zeta_riesz_finite_shift {x a b T u B : ℝ}
    (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (hu : |u| < T) (hB : 0 ≤ B)
    (hzero : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0)
    (hleft : ∀ t ∈ Icc (-T) T,
      ‖-(deriv riemannZeta) ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B)
    (hside : ∀ σ ∈ Icc a b, ∀ t : ℝ, |t| = T →
      ‖-(deriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (mrtZetaRieszIntegrand x u) b (-T) T‖ ≤
        4 * x / (1 + u ^ 2) +
          (4 * B * x ^ a * Real.pi + 4 * B * x ^ b / T ^ 3 * (b - a)) / (2 * Real.pi) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hT : 0 < T := (abs_nonneg u).trans_lt hu
  have hab : a ≤ b := by linarith
  have hres := mrt_zeta_riesz_residue hx0 ha ha1 hb hu hzero
  have hsides (t : ℝ) (ht : |t| = T) : ∀ σ ∈ Icc a b,
      ‖mrtZetaRieszIntegrand x u ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * B * x ^ b / T ^ 3 := by
    intro σ hσ
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
    rw [mrtZetaRieszIntegrand, norm_mul]
    have hh := mul_le_mul (hside σ hσ t ht) (mrt_riesz_kernel_cubic hx0 σ ht0)
      (norm_nonneg _) hB
    rw [ht] at hh
    apply hh.trans
    have hp := Real.rpow_le_rpow_of_exponent_le hx hσ.2
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * B by positivity)
    calc
      B * (2 * x ^ σ / T ^ 3) = (2 * B * x ^ σ) / T ^ 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)
  have hv : ‖VIntegral (mrtZetaRieszIntegrand x u) a (-T) T‖ ≤
      4 * B * x ^ a * Real.pi := by
    apply modFive_vertical_quadratic_bound hT.le (by positivity)
    intro t ht
    rw [mrtZetaRieszIntegrand, norm_mul]
    exact (mul_le_mul (hleft t ht) (mrt_riesz_kernel_vertical hx0 ha t)
      (norm_nonneg _) hB).trans_eq (by ring)
  have hh := mrt_rectangle_pole_shift_bound hab hres
    (hsides T (abs_of_pos hT)) (hsides (-T) (by simp [abs_of_pos hT]))
  have hadd := norm_add_le
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (mrtZetaRieszIntegrand x u) b (-T) T - mrtRieszKernel x (1 - (u : ℂ) * Complex.I))
    (mrtRieszKernel x (1 - (u : ℂ) * Complex.I))
  rw [sub_add_cancel] at hadd
  apply hadd.trans
  have hp := mrt_riesz_kernel_pole hx0 u
  have hsum : ‖VIntegral (mrtZetaRieszIntegrand x u) a (-T) T‖ +
      2 * (2 * B * x ^ b / T ^ 3) * (b - a) ≤
      4 * B * x ^ a * Real.pi + 2 * (2 * B * x ^ b / T ^ 3) * (b - a) := by
    linarith only [hv]
  have hv' := div_le_div_of_nonneg_right hsum (show 0 ≤ 2 * Real.pi by positivity)
  exact (add_le_add (hh.trans hv') hp).trans_eq (by ring)
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Set MeasureTheory _root_.Erdos970
lemma mrt_zeta_riesz_integrable [Fact ZetaOrigin] {x b : ℝ} (hx : 0 < x) (hb : 1 < b) (u : ℝ) :
    Integrable (fun t : ℝ => mrtZetaRieszIntegrand x u ((b : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hr⟩ := mrt_zeta_logderiv_right_bound
  have hB : 0 ≤ 1 / (b - 1) + C := by positivity
  have hc : Continuous (fun t : ℝ => mrtZetaRieszIntegrand x u ((b : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let s : ℂ := (b : ℂ) + (t : ℂ) * Complex.I
    let z : ℂ := s + (u : ℂ) * Complex.I
    have hzr : 1 < z.re := by simpa [z, s] using hb
    have hz1 : z ≠ 1 := by intro he; rw [he] at hzr; norm_num at hzr
    have hline : ContinuousAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I) t := by fun_prop
    have hadd : ContinuousAt (fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I +
        (u : ℂ) * Complex.I) t := by fun_prop
    have hg := (((analyticOn_riemannZeta z hz1).deriv.continuousAt.neg.div
      (differentiableAt_riemannZeta hz1).continuousAt
      (riemannZeta_ne_zero_of_one_le_re hzr.le)).comp
        (f := fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) hadd)
    have hk := (mrt_riesz_kernel_differentiableAt hx (s := s)
      (by intro he; have hh := congrArg Complex.re he; norm_num [s] at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; norm_num [s] at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; norm_num [s] at hh; linarith)).continuousAt.comp
        (f := fun t : ℝ => (b : ℂ) + (t : ℂ) * Complex.I) hline
    exact hg.mul hk
  have hm : Integrable (fun t : ℝ =>
      ((1 / (b - 1) + C) * (4 * x ^ b)) / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      integrable_inv_one_add_sq.const_mul ((1 / (b - 1) + C) * (4 * x ^ b))
  apply hm.mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  have hh := hr (b - 1) (t + u) (by linarith)
  have heq : (((1 + (b - 1) : ℝ) : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I) =
      (b : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I := by push_cast; ring
  rw [heq] at hh
  rw [mrtZetaRieszIntegrand, norm_mul, neg_div, norm_neg]
  exact (mul_le_mul hh (mrt_riesz_kernel_vertical hx (by linarith) t)
    (norm_nonneg _) hB).trans_eq (by ring)
lemma mrt_vertical_power_tails {f : ℂ → ℂ} {b T D a : ℝ}
    (hT : 0 < T) (ha : 1 < a)
    (hf : Integrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I)))
    (hbound : ∀ t : ℝ, T ≤ |t| →
      ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D * |t| ^ (-a)) :
    ‖VerticalIntegral f b - VIntegral f b (-T) T‖ ≤
      2 * D * T ^ (1 - a) / (a - 1) := by
  have hu : ‖∫ t in Ioi T, f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * T ^ (1 - a) / (a - 1) := by
    apply mrt_power_integral_tail hT ha
    intro t ht
    simpa only [abs_of_pos (hT.trans ht)] using hbound t
      (by rw [abs_of_pos (hT.trans ht)]; exact ht.le)
  have hd : ‖∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * T ^ (1 - a) / (a - 1) := by
    rw [← integral_comp_neg_Ioi T]
    apply mrt_power_integral_tail hT ha
    intro t ht
    simpa only [abs_neg, abs_of_pos (hT.trans ht)] using hbound (-t)
      (by rw [abs_neg, abs_of_pos (hT.trans ht)]; exact ht.le)
  rw [verticalIntegral_split_three (-T) T hf]
  have he (x y z : ℂ) : x + y + z - y = x + z := by ring
  rw [he]
  calc
    _ ≤ ‖Complex.I • (∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖Complex.I • (∫ t in Ici T, f ((b : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = ‖∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ t in Ioi T, f ((b : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_smul, norm_smul, norm_I, one_mul, one_mul, integral_Ici_eq_integral_Ioi]
    _ ≤ D * T ^ (1 - a) / (a - 1) + D * T ^ (1 - a) / (a - 1) := add_le_add hd hu
    _ = _ := by ring
lemma mrt_shifted_log_height {t u : ℝ} (ht : Real.exp 1 ≤ |t|) (hu : |u| ≤ |t| / 2) :
    mrtVKLog (2 * (t + u)) ≤ 6 * Real.log |t| := by
  have ht0 : 0 < |t| := (Real.exp_pos _).trans_le ht
  have ht1 : 1 ≤ |t| := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log |t| := (Real.le_log_iff_exp_le ht0).mpr ht
  have hh : |2 * (t + u)| + 3 ≤ 6 * |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le t u
    linarith
  have hl := Real.log_le_log (by positivity : 0 < |2 * (t + u)| + 3) hh
  rw [Real.log_mul (by norm_num) ht0.ne'] at hl
  have h6 : Real.log 6 ≤ 5 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  change Real.log (|2 * (t + u)| + 3) ≤ 6 * Real.log |t|
  linarith
theorem MRTWeakHurwitzGrowthInput.riesz_far_tail [Fact ZetaOrigin] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ x b T u : ℝ,
      0 < x → 1 < b → T₀ ≤ T → |u| ≤ T / 2 →
        ‖VerticalIntegral (mrtZetaRieszIntegrand x u) b -
          VIntegral (mrtZetaRieszIntegrand x u) b (-T) T‖ ≤
            C * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, T₁, hC, hT₁, hg⟩ := h.zeta_right_growth
  refine ⟨1536 * C, max (2 * T₁) (Real.exp 1), by positivity,
    lt_of_lt_of_le (by positivity : 0 < 2 * T₁) (le_max_left _ _), ?_⟩
  intro x b T u hx hb hT hu
  have hT1 : 2 * T₁ ≤ T := (le_max_left _ _).trans hT
  have hTe : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hTe
  have htbound : ∀ t : ℝ, T ≤ |t| →
      ‖mrtZetaRieszIntegrand x u ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (1152 * C * x ^ b) * |t| ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
    have htu : T₁ ≤ |t + u| := by
      have hh := abs_add_le (t + u) (-u)
      rw [add_neg_cancel_right, abs_neg] at hh
      linarith
    have hh := hg b (t + u) htu hb
    have heq : (b : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I =
        (b : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I := by push_cast; ring
    rw [heq] at hh
    have hlog := mrt_shifted_log_height (hTe.trans ht) (hu.trans (by linarith))
    have hl : Real.log |t| ≤ 4 * |t| ^ (1 / 4 : ℝ) := by
      have hz := Real.log_le_rpow_div (abs_nonneg t) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hH0 := (mrt_VKLog_pos (2 * (t + u))).le
    have hlog0 : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hp : (mrtVKLog (2 * (t + u))) ^ 2 ≤ 576 * |t| ^ (1 / 2 : ℝ) := by
      have he : (|t| ^ (1 / 4 : ℝ)) ^ 2 = |t| ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
        congr 1
        norm_num
      nlinarith [sq_nonneg (6 * Real.log |t| - mrtVKLog (2 * (t + u))),
        sq_nonneg (4 * |t| ^ (1 / 4 : ℝ) - Real.log |t|)]
    rw [mrtZetaRieszIntegrand, norm_mul, neg_div, norm_neg]
    apply (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left hp hC.le))
      (mrt_riesz_kernel_cubic hx b ht0) (norm_nonneg _) (by positivity)).trans_eq
    have htpos := abs_pos.mpr ht0
    have hid : |t| ^ (1 / 2 : ℝ) / |t| ^ (3 : ℕ) = |t| ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub htpos]
      congr 1
      norm_num
    calc
      _ = (1152 * C * x ^ b) * (|t| ^ (1 / 2 : ℝ) / |t| ^ (3 : ℕ)) := by ring
      _ = _ := by rw [hid]
  have hh := mrt_vertical_power_tails hT0 (by norm_num : (1 : ℝ) < 5 / 2)
    (mrt_zeta_riesz_integrable hx hb u) htbound
  convert! hh using 1
  norm_num
  ring
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter
open scoped Topology
lemma mrt_sparse_right_abscissa {x : ℝ} (hx : 8 ≤ x) :
    1 < 1 + 1 / Real.log x ∧ 1 + 1 / Real.log x ≤ 2 ∧
      x ^ (1 + 1 / Real.log x) = Real.exp 1 * x := by
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    apply (Real.le_log_iff_exp_le hx0).mpr
    linarith [Real.exp_one_lt_d9]
  have hl0 : 0 < Real.log x := by linarith
  refine ⟨by have hp := one_div_pos.mpr hl0; linarith, ?_, ?_⟩
  · have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlog
    norm_num at hh
    rw [one_div]
    linarith
  · rw [Real.rpow_def_of_pos hx0]
    have he : Real.log x * (1 + 1 / Real.log x) = 1 + Real.log x := by
      field_simp
      ring
    rw [he, Real.exp_add, Real.exp_log hx0]
lemma mrt_sparse_left_power {L Y : ℝ} (hL : 0 < L) (hY : 2 ≤ Y) :
    (4 * Y) ^ (1 - L ^ (-(3 / 4 : ℝ))) ≤
      4 * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hx0 : 0 < 4 * Y := by positivity
  have hlogs : Real.log Y ≤ Real.log (4 * Y) :=
    Real.log_le_log hY0 (by linarith)
  rw [Real.rpow_def_of_pos hx0]
  have he : Real.log (4 * Y) * (1 - L ^ (-(3 / 4 : ℝ))) =
      Real.log (4 * Y) - L ^ (-(3 / 4 : ℝ)) * Real.log (4 * Y) := by ring
  rw [he, Real.exp_sub, Real.exp_log hx0]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  apply Real.exp_le_exp.mpr
  rw [Real.rpow_neg hL.le]
  have hp := mul_le_mul_of_nonneg_left hlogs
    (inv_nonneg.mpr (Real.rpow_nonneg hL.le (3 / 4 : ℝ)))
  simp only [div_eq_mul_inv] at hp ⊢
  nlinarith only [hp]
lemma mrt_sparse_height_choices (T₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 ∧
      T₀ ≤ Real.exp (2 * L) ∧ 2 * Real.exp L ≤ Real.exp (2 * L) / 2 ∧
      (5 * Real.exp (2 * L)) * (Real.exp (2 * L)) ^ (-(3 / 2 : ℝ)) ≤ 1 ∧
      (5 * Real.exp (2 * L)) * L ^ 2 / (Real.exp (2 * L)) ^ 3 ≤ 1 := by
  have hd := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have he := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2))).eventually (eventually_ge_atTop T₀)
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    2 4 (by norm_num)).const_mul 5
  simp only [mul_zero] at hp
  filter_upwards [hd, he, hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 5)] with L hd he hp hL hL5
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hE : 5 ≤ Real.exp L := (Real.log_le_iff_le_exp (by norm_num)).mp hL5
  have hprod : Real.exp (2 * L) = Real.exp L * Real.exp L := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
  refine ⟨hL, hd.le, he, ?_, ?_, ?_⟩
  · rw [hprod]
    nlinarith [Real.exp_pos L]
  · rw [← Real.exp_mul, show 2 * L * (-(3 / 2 : ℝ)) = -3 * L by ring]
    rw [show 5 * Real.exp (2 * L) * Real.exp (-3 * L) =
      5 * Real.exp (-L) by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    rw [Real.exp_neg]
    exact (div_le_one (Real.exp_pos L)).mpr hE
  · have hid : 5 * Real.exp (2 * L) * L ^ 2 / Real.exp (2 * L) ^ 3 =
        5 * (L ^ (2 : ℝ) * Real.exp (-4 * L)) := by
      rw [Real.rpow_two, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
      norm_num only [Nat.cast_ofNat]
      rw [show 5 * Real.exp (2 * L) * L ^ 2 * Real.exp (-(3 * (2 * L))) =
        5 * L ^ 2 * (Real.exp (2 * L) * Real.exp (-(3 * (2 * L)))) by ring,
        ← Real.exp_add]
      rw [show 2 * L + -(3 * (2 * L)) = -4 * L by ring]
      ring
    rw [hid]
    exact hp.le
lemma mrt_sparse_frequency_height {L u : ℝ} (hL : 0 ≤ L)
    (hu : |u| ≤ 2 * Real.exp L) : 1 + u ^ 2 ≤ 5 * Real.exp (2 * L) := by
  have hE : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : u ^ 2 ≤ 4 * Real.exp (2 * L) := by
    have hs := sq_le_sq₀ (abs_nonneg u) (by positivity : 0 ≤ 2 * Real.exp L)
    have hp := hs.mpr hu
    rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.exp_nat_mul] at hp
    simpa only [Nat.cast_ofNat] using hp
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Complex Filter Set _root_.Erdos970
open scoped Topology
lemma mrt_riesz_finite_shift_simple {x a b T u B : ℝ}
    (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hb2 : b ≤ 2)
    (hu : |u| < T) (hB : 0 ≤ B)
    (hz : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0)
    (hl : ∀ t ∈ Icc (-T) T,
      ‖-(deriv riemannZeta) ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B)
    (hs : ∀ σ ∈ Icc a b, ∀ t : ℝ, |t| = T →
      ‖-(deriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (mrtZetaRieszIntegrand x u) b (-T) T‖ ≤
        4 * x / (1 + u ^ 2) + 2 * B * x ^ a + 4 * B * x ^ b / T ^ 3 := by
  have hh := mrt_zeta_riesz_finite_shift hx ha ha1 hb hu hB hz hl hs
  have hT : 0 < T := (abs_nonneg u).trans_lt hu
  have hD : 0 ≤ 4 * B * x ^ b / T ^ 3 := by positivity
  have hside : (4 * B * x ^ b / T ^ 3 * (b - a)) / (2 * Real.pi) ≤
      4 * B * x ^ b / T ^ 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hD
  have he : (4 * B * x ^ a * Real.pi) / (2 * Real.pi) = 2 * B * x ^ a := by
    field_simp
    ring
  apply hh.trans
  rw [add_div, he]
  linarith only [hside]
theorem MRTWeakHurwitzGrowthInput.riesz_sparse_kernel [Fact ZetaOrigin] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
      ∀ u : ℝ, |u| ≤ 2 * Real.exp L →
      ‖mrtExponentialPolynomial (mrtRieszPrimeSupport Y)
        (fun n => (mrtRieszPrimeWeight Y n * ArithmeticFunction.vonMangoldt n : ℝ))
        (fun n => -Real.log (n : ℝ)) u‖ ≤
          C * Y / (1 + u ^ 2) + C * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2 := by
  obtain ⟨K, Lr, hK, hb⟩ := h.riesz_boundary
  obtain ⟨D, Tr, hD, hTr, ht⟩ := h.riesz_far_tail
  have he := (mrt_sparse_height_choices (max 2 Tr)).and (eventually_ge_atTop Lr)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp he
  let C := 1000 * (K + D + 1) * (Real.exp 1 + 1)
  refine ⟨C, L₀, by dsimp [C]; positivity, ?_⟩
  intro L Y hL₀' hL hY u hu
  obtain ⟨⟨_, hδ, hT, hU, htail, hside⟩, hLr⟩ := hL₀ L hL₀'
  let x := 4 * Y
  let a := 1 - L ^ (-(3 / 4 : ℝ))
  let b := 1 + 1 / Real.log x
  let T := Real.exp (2 * L)
  let Z := Y / (1 + u ^ 2)
  let E := Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx : 8 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hb1, hb2, hxb⟩ := mrt_sparse_right_abscissa hx
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith [Real.rpow_pos_of_pos hL0 (-(3 / 4 : ℝ))]
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by positivity
  have huT : |u| ≤ T / 2 := hu.trans hU
  have huT' : |u| < T := by linarith
  obtain ⟨hz, hl, hs⟩ := hb L hLr hL hδ b T u hb1 hb2 hT2
    (by dsimp [T]; linarith [Real.exp_pos (2 * L)]) huT
  have hf := mrt_riesz_finite_shift_simple (by linarith : 1 ≤ x) ha ha1 hb1 hb2 huT'
    (by positivity : 0 ≤ K * L ^ 2) hz hl hs
  have hfar := ht x b T u hx0 hb1 ((le_max_right _ _).trans hT) huT
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I) : ℂ)‖ ≤ 1 := by
    simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    apply (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Real.pi_gt_three]
  have hv : ‖VerticalIntegral' (mrtZetaRieszIntegrand x u) b‖ ≤
      4 * x / (1 + u ^ 2) + 2 * (K * L ^ 2) * x ^ a +
        4 * (K * L ^ 2) * x ^ b / T ^ 3 + D * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
    have hi := norm_add_le
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (mrtZetaRieszIntegrand x u) b (-T) T)
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (VerticalIntegral (mrtZetaRieszIntegrand x u) b - VIntegral (mrtZetaRieszIntegrand x u) b (-T) T))
    have hid : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (mrtZetaRieszIntegrand x u) b (-T) T +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (VerticalIntegral (mrtZetaRieszIntegrand x u) b - VIntegral (mrtZetaRieszIntegrand x u) b (-T) T) =
        VerticalIntegral' (mrtZetaRieszIntegrand x u) b := by
      simp only [VerticalIntegral', smul_eq_mul]
      ring
    rw [hid] at hi
    have hn := mul_le_mul hnorm hfar (norm_nonneg _) (by positivity)
    have hn' : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (VerticalIntegral (mrtZetaRieszIntegrand x u) b -
          VIntegral (mrtZetaRieszIntegrand x u) b (-T) T)‖ ≤
        D * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul]
      simpa only [one_mul] using hn
    exact hi.trans (add_le_add hf hn')
  have hfreq := mrt_sparse_frequency_height hL0.le hu
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hleft : 2 * (K * L ^ 2) * x ^ a ≤ 8 * K * E := by
    have hh := mul_le_mul_of_nonneg_left (mrt_sparse_left_power hL0 hY)
      (show 0 ≤ 2 * (K * L ^ 2) by positivity)
    exact hh.trans_eq (by dsimp [E]; ring)
  have hhor : 4 * (K * L ^ 2) * x ^ b / T ^ 3 ≤ 16 * K * Real.exp 1 * Z := by
    dsimp only [Z]
    rw [← mul_div_assoc]
    rw [hxb]
    apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
    have hh := (mul_le_mul_of_nonneg_left hfreq (show 0 ≤ L ^ 2 / T ^ 3 by positivity)).trans
      (by simpa [T, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hside)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * K * Real.exp 1 * Y by positivity)
    dsimp [x]
    convert! hh' using 1 <;> ring
  have hfar' : D * x ^ b * T ^ (-(3 / 2 : ℝ)) ≤ 4 * D * Real.exp 1 * Z := by
    dsimp only [Z]
    rw [← mul_div_assoc]
    rw [hxb]
    apply (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
    have hh := (mul_le_mul_of_nonneg_right hfreq (Real.rpow_nonneg hT0.le (-(3 / 2 : ℝ)))).trans htail
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * D * Real.exp 1 * Y by positivity)
    dsimp [x]
    nlinarith only [hh']
  rw [mrt_riesz_prime_kernel_integral (by linarith : 0 < Y) hb1 u, norm_mul]
  norm_num only [Complex.norm_ofNat]
  have hp : 4 * x / (1 + u ^ 2) = 16 * Z := by dsimp [x, Z]; ring
  have hv' : ‖VerticalIntegral' (mrtZetaRieszIntegrand x u) b‖ ≤
      16 * Z + 8 * K * E + 16 * K * Real.exp 1 * Z + 4 * D * Real.exp 1 * Z :=
    hv.trans (by linarith only [hleft, hhor, hfar', hp])
  have hC1 : 64 + 64 * K * Real.exp 1 + 16 * D * Real.exp 1 ≤ C := by
    dsimp [C]
    nlinarith [Real.exp_pos 1, mul_nonneg hK.le (Real.exp_pos 1).le,
      mul_nonneg hD.le (Real.exp_pos 1).le]
  have hC2 : 32 * K ≤ C := by
    dsimp [C]
    nlinarith [Real.exp_pos 1, mul_nonneg hK.le (Real.exp_pos 1).le,
      mul_nonneg hD.le (Real.exp_pos 1).le]
  have hh := add_le_add (mul_le_mul_of_nonneg_right hC1 hZ)
    (mul_le_mul_of_nonneg_right hC2 hE)
  change 4 * ‖VerticalIntegral' (mrtZetaRieszIntegrand x u) b‖ ≤ _
  calc
    _ ≤ 4 * (16 * Z + 8 * K * E + 16 * K * Real.exp 1 * Z +
        4 * D * Real.exp 1 * Z) :=
      mul_le_mul_of_nonneg_left hv' (by norm_num : (0 : ℝ) ≤ 4)
    _ = (64 + 64 * K * Real.exp 1 + 16 * D * Real.exp 1) * Z + 32 * K * E := by ring
    _ ≤ C * Z + C * E := hh
    _ = _ := by dsimp [Z, E]; ring
theorem MRTWeakHurwitzGrowthInput.prime_sparse [Fact ZetaOrigin] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    HalaszPrimeSparseInput := by
  obtain ⟨C, L₀, hC, hb⟩ := h.riesz_sparse_kernel
  exact mrt_sparse_prime_of_riesz_kernel ⟨C, L₀, hC, fun L Y hL₀ hL hY _ u hu =>
    hb L Y hL₀ hL hY u hu⟩
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset
open scoped Classical
lemma mrt_cosine_log_integrable (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => Real.cos (t * y) / y) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro y hy
  have hn := (ha.trans_le hy.1).ne'
  exact (by fun_prop (disch := assumption) :
    ContinuousAt (fun y : ℝ => Real.cos (t * y) / y) y).continuousWithinAt
lemma mrt_cosine_log_nonneg (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a)
    (hab : a ≤ b) (hb : t * b ≤ 1) :
    0 ≤ ∫ y in a..b, Real.cos (t * y) / y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  have hy0 : 0 < y := ha.trans_le hy.1
  have hty : 0 ≤ t * y := mul_nonneg ht hy0.le
  have hty1 : t * y ≤ 1 := (mul_le_mul_of_nonneg_left hy.2 ht).trans hb
  apply div_nonneg _ hy0.le
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> linarith [Real.pi_gt_three]
lemma mrt_cosine_log_lower_pos (t a b : ℝ) (ht : 0 < t) (ha : 0 < a)
    (hab : a ≤ b) : -3 ≤ ∫ y in a..b, Real.cos (t * y) / y := by
  by_cases hta : 1 ≤ t * a
  · exact (abs_le.mp (cosine_log_tail t a b ht ha hab hta)).1
  by_cases htb : t * b ≤ 1
  · exact (by norm_num : (-3 : ℝ) ≤ 0).trans (mrt_cosine_log_nonneg t a b ht.le ha hab htb)
  let c := 1 / t
  have hc : 0 < c := by dsimp [c]; positivity
  have hac : a ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ ht).mpr
    nlinarith only [le_of_not_ge hta]
  have hcb : c ≤ b := by
    dsimp [c]
    apply (div_le_iff₀ ht).mpr
    nlinarith only [le_of_not_ge htb]
  have htc : t * c = 1 := by dsimp [c]; field_simp
  have hhead := mrt_cosine_log_nonneg t a c ht.le ha hac htc.le
  have htail := (abs_le.mp (cosine_log_tail t c b ht hc hcb htc.ge)).1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mrt_cosine_log_integrable t a c ha hac) (mrt_cosine_log_integrable t c b hc hcb)]
  linarith
lemma mrt_cosine_log_lower (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    -3 ≤ ∫ y in a..b, Real.cos (t * y) / y := by
  by_cases ht : t = 0
  · subst t
    exact (by norm_num : (-3 : ℝ) ≤ 0).trans
      (mrt_cosine_log_nonneg 0 a b (by norm_num) ha hab (by norm_num))
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  simpa only [hcos] using mrt_cosine_log_lower_pos |t| a b (abs_pos.mpr ht) ha hab
lemma mrt_logarithmic_phase_upper (a b t : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, oscillatoryReciprocalLog t x) ≤
      Real.log (Real.log b) - Real.log (Real.log a) + 3 := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log (zero_lt_one.trans ha) hab
  have hlb : 0 < Real.log b := hla.trans_le hlab
  have h₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume (Real.log a) (Real.log b) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlab
    intro y hy
    exact (continuousAt_const.div continuousAt_id (hla.trans_le hy.1).ne').continuousWithinAt
  have h₂ := mrt_cosine_log_integrable t (Real.log a) (Real.log b) hla hlab
  have he : (∫ y in Real.log a..Real.log b, (1 - Real.cos (t * y)) / y) =
      Real.log (Real.log b / Real.log a) -
        ∫ y in Real.log a..Real.log b, Real.cos (t * y) / y := by
    rw [← integral_one_div_of_pos hla hlb, ← intervalIntegral.integral_sub h₁ h₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [halasz_log_phase_substitution a b t ha hab, he, Real.log_div hlb.ne' hla.ne']
  have hh := mrt_cosine_log_lower t (Real.log a) (Real.log b) hla hlab
  linarith
theorem mrt_prime_cosine_lower [Fact OrdinaryThetaInput] : ∃ c K C : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ C ∧
    ∀ a b t : ℝ, Real.exp 1 ≤ a → a ≤ b →
      -C - (8 + |t|) * K * Real.exp (-c * Real.sqrt (Real.log a)) / Real.log a ≤
        ∑ p ∈ mrtPrimeBand a b, Real.cos (t * Real.log p) / p := by
  obtain ⟨c, K, hc, hK, herr⟩ := (Fact.out (p := OrdinaryThetaInput)).halasz_prime_phase_error
  obtain ⟨C, hC, hmass⟩ := mrt_prime_band_mertens
  refine ⟨c, K, C + 3, hc, hK, by positivity, ?_⟩
  intro a b t ha hab
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hE := (abs_le.mp (herr a b t ha hab)).2
  have hM := (abs_le.mp (hmass a b ha2 hab)).1
  have hI := mrt_logarithmic_phase_upper a b t ha1 hab
  have he : (∑ p ∈ mrtPrimeBand a b, (1 - Real.cos (t * Real.log p)) / p) =
      (∑ p ∈ mrtPrimeBand a b, 1 / (p : ℝ)) -
        ∑ p ∈ mrtPrimeBand a b, Real.cos (t * Real.log p) / p := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  rw [he] at hE
  linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
lemma mrt_liouville_tail_above_modulus {X q : ℕ}
    (hX : 1≤ Real.log (X:ℝ))
    (hq : (q:ℝ)≤(Real.log (X:ℝ))^(1/125:ℝ))
    {p : ℕ} (hp : p∈mrtLiouvillePrimeTail X) : q< p := by
  have hlower := (mrtPrimeBand_bounds (Real.exp_pos _).le (Nat.cast_nonneg X) hp).1
  have hpow : (Real.log (X:ℝ))^(1/125:ℝ)≤(Real.log (X:ℝ))^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hexp : (Real.log (X:ℝ))^(3/4:ℝ)<
      Real.exp ((Real.log (X:ℝ))^(3/4:ℝ)) := by
    linarith [Real.add_one_le_exp ((Real.log (X:ℝ))^(3/4:ℝ))]
  have hh : (q:ℝ)< p := lt_of_le_of_lt (hq.trans hpow) (hexp.trans hlower)
  exact_mod_cast hh
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter Finset
open scoped Classical Topology
lemma mrt_small_height_phase_error (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ Real.exp (L ^ (1 / 3 : ℝ)) →
      (8 + |t|) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) / L ^ (3 / 4 : ℝ) ≤ 1 := by
  have hg := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).eventually
    (eventually_ge_atTop (2 / c))
  have hd := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c / 2) (by positivity)).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num))
  simp only [Real.rpow_zero, one_mul] at hd
  have hd' : Tendsto (fun L : ℝ => 9 * K * Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)))
      atTop (𝓝 0) := by simpa using hd.const_mul (9 * K)
  have he := hd'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hg, he] with L hL hg he
  intro t ht
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsum : L ^ (1 / 3 : ℝ) * L ^ (1 / 24 : ℝ) = L ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hm := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hL0.le (1 / 3))
  rw [hsum] at hm
  have hsmall : L ^ (1 / 3 : ℝ) ≤ (c / 2) * L ^ (3 / 8 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ c / 2 by positivity)
    have heq : (c / 2) * (L ^ (1 / 3 : ℝ) * (2 / c)) = L ^ (1 / 3 : ℝ) := by field_simp
    rw [heq] at hh
    exact hh
  have hexp : Real.exp (L ^ (1 / 3 : ℝ)) * Real.exp (-c * L ^ (3 / 8 : ℝ)) ≤
      Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hone : 1 ≤ Real.exp (L ^ (1 / 3 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hmain : (8 + |t|) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) ≤
      9 * K * Real.exp (-(c / 2) * L ^ (3 / 8 : ℝ)) := by
    calc
      _ ≤ (9 * Real.exp (L ^ (1 / 3 : ℝ))) * K * Real.exp (-c * L ^ (3 / 8 : ℝ)) := by
        gcongr
        linarith
      _ = (9 * K) * (Real.exp (L ^ (1 / 3 : ℝ)) * Real.exp (-c * L ^ (3 / 8 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hden : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  exact (div_le_self (by positivity) hden).trans (hmain.trans he.le)
lemma mrt_principal_twist_re {q : ℕ} (hq : 0 < q) {p : ℕ}
    (hp : p.Prime) (hqp : q < p) (t : ℝ) :
    (characterTwist (1 : DirichletCharacter ℂ q) t p).re = Real.cos (t * Real.log (p : ℝ)) := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact (not_le_of_gt hqp) (Nat.le_of_dvd hq h))
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  unfold characterTwist
  rw [MulChar.one_apply hu, one_mul, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    sub_zero, Real.exp_zero, one_mul]
theorem mrt_liouville_principal_small_height [Fact OrdinaryThetaInput] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ t : ℝ, |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        -C ≤ (∑ p ∈ mrtLiouvillePrimeTail X,
          characterTwist (1 : DirichletCharacter ℂ q) t p / (p : ℂ)).re := by
  obtain ⟨c, K, C, hc, hK, hC, hprime⟩ := mrt_prime_cosine_lower
  refine ⟨C + 1, by positivity, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (mrt_small_height_phase_error c K hc hK),
    hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X herr hL
  intro q hq hqX t ht
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  have hX0 : (0 : ℝ) < X :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp hL0)
  let a := Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))
  have ha : Real.exp 1 ≤ a := Real.exp_le_exp.mpr (Real.one_le_rpow hL (by norm_num))
  have haX : a ≤ X := by
    rw [← Real.exp_log hX0]
    exact Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hp := hprime a X t ha haX
  have he := herr t ht
  have hroot : Real.sqrt ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) =
      (Real.log (X : ℝ)) ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  simp only [a, Real.log_exp, hroot] at hp
  have hid : (∑ p ∈ mrtLiouvillePrimeTail X,
      characterTwist (1 : DirichletCharacter ℂ q) t p / (p : ℂ)).re =
      ∑ p ∈ mrtLiouvillePrimeTail X, Real.cos (t * Real.log (p : ℝ)) / p := by
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [mrt_principal_twist_re hq (mrtPrimeBand_prime hp)
      (mrt_liouville_tail_above_modulus hL hqX hp) t]
  rw [hid]
  change -C - _ ≤ ∑ p ∈ mrtLiouvillePrimeTail X, _ at hp
  linarith
theorem mrt_liouville_all_characters_small_height [Fact OrdinaryThetaInput] [Fact ZetaDouble] [Fact DiskBounds] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ)) →
        -C ≤ (∑ p ∈ mrtLiouvillePrimeTail X, characterTwist χ t p / (p : ℂ)).re := by
  obtain ⟨C₁, hC₁, hnon⟩ := mrt_liouville_nonprincipal_small_height
  obtain ⟨C₂, hC₂, hprincipal⟩ := mrt_liouville_principal_small_height
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  filter_upwards [hnon, hprincipal] with X hn hp
  intro q hq hqX χ t ht
  by_cases hχ : χ = 1
  · rw [hχ]
    exact le_trans (by linarith) (hp q hq hqX t ht)
  · have hh := (abs_le.mp (hn q hq hqX χ hχ t ht)).1
    linarith
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset
lemma halasz_sqrt_polynomial_minorant (a : ℝ) (ha : 0 ≤ a) :
    (1-a^2)/2+(1-a^2)^2/8+(1-a^2)^3/16 ≤ 1-a := by
  have h : 0 ≤ (a-1)^4*(a^2+4*a+5)/16 := by positivity
  nlinarith only [h]
lemma halasz_cosine_three_harmonics (x : ℝ) :
    (81/256:ℝ)-(175/512)*Real.cos (2*x)+(7/256)*Real.cos (4*x)-
      (1/512)*Real.cos (6*x) ≤ 1-|Real.cos x| := by
  have h := halasz_sqrt_polynomial_minorant |Real.cos x| (abs_nonneg _)
  have hsq : |Real.cos x|^2 = Real.cos x^2 := sq_abs _
  rw [hsq] at h
  have hfour : Real.cos (4*x) = 2*(2*Real.cos x^2-1)^2-1 := by
    rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul,Real.cos_two_mul]
  have hsix : Real.cos (6*x) = 4*(2*Real.cos x^2-1)^3-3*(2*Real.cos x^2-1) := by
    rw [show 6*x=3*(2*x) by ring,Real.cos_three_mul,Real.cos_two_mul]
  rw [hfour,hsix,Real.cos_two_mul]
  convert! h using 1; ring
theorem halasz_weighted_cosine_repulsion {ι : Type*} (P : Finset ι)
    (w θ : ι → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (E : ℝ)
    (h₁ : |∑ p ∈ P, w p*Real.cos (θ p)| ≤ E)
    (h₂ : |∑ p ∈ P, w p*Real.cos (2*θ p)| ≤ E)
    (h₃ : |∑ p ∈ P, w p*Real.cos (3*θ p)| ≤ E) :
    (81/256:ℝ)*(∑ p ∈ P, w p)-(95/256)*E ≤
      ∑ p ∈ P, w p*(1-|Real.cos (θ p/2)|) := by
  have hpoint (p : ι) (hp : p ∈ P) :=
    mul_le_mul_of_nonneg_left (halasz_cosine_three_harmonics (θ p/2)) (hw p hp)
  have hsum := sum_le_sum hpoint
  have hphase (p : ι) :
      2*(θ p/2)=θ p ∧ 4*(θ p/2)=2*θ p ∧ 6*(θ p/2)=3*θ p := by
    constructor
    · ring
    constructor <;> ring
  simp only [(hphase _).1,(hphase _).2.1,(hphase _).2.2,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at hsum
  have hm (c : ℝ) (f : ι → ℝ) :
      (∑ p ∈ P, w p*(c*f p)) = c*(∑ p ∈ P, w p*f p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hm,hm,hm,← sum_mul] at hsum
  have ha := (abs_le.mp h₁).2
  have hb := (abs_le.mp h₂).1
  have hc := (abs_le.mp h₃).2
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hsum,ha,hb,hc]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
theorem halasz_high_prime_of_three_phases
    (hphase : ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ∀ u : ℝ, (Real.log X)^20 ≤ |u| → |u| ≤ 2*X →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ p ∈ mrtPrimePowerTail (27/40) X,
          Real.cos ((k:ℝ)*u*Real.log (p:ℝ))/(p:ℝ)| ≤ K) :
    HalaszHighPrimeInput := by
  obtain ⟨K,hphase⟩ := hphase
  obtain ⟨C,hC,hmass⟩ := mrt_prime_power_tail_mass
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (10240*((81/256)*C+(95/256)*K)))
  filter_upwards [hphase,hll,hlog.eventually (eventually_ge_atTop (1:ℝ))]
    with X hp hlarge hL
  intro u hu hux
  let P := mrtPrimePowerTail (27/40) X
  have hs : (13/40:ℝ)*Real.log (Real.log X)-C ≤ ∑ p ∈ P, 1/(p:ℝ) := by
    simpa only [show (1:ℝ)-27/40=13/40 by norm_num] using
      hmass (27/40) (by norm_num) (by norm_num) X hL
  have hsum (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
      |∑ p ∈ P, (1/(p:ℝ))*Real.cos ((k:ℝ)*(u*Real.log (p:ℝ)))| ≤ K := by
    simpa only [P,div_eq_mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm] using
      hp u hu hux k hk hk3
  have h₁ := hsum 1 (by omega) (by omega)
  simp only [Nat.cast_one,one_mul] at h₁
  have h₂ := hsum 2 (by omega) (by omega)
  have h₃ := hsum 3 (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  have hrep := halasz_weighted_cosine_repulsion P (fun p => 1/(p:ℝ))
    (fun p => u*Real.log (p:ℝ)) (fun p _ => by positivity) K h₁ h₂ h₃
  have hsub : P ⊆ primesUpTo X := by
    intro p hp
    have hh : p ∈ sievePrimesUpTo (X:ℝ) := (mem_sdiff.mp hp).1
    rwa [mrt_sievePrimesUpTo_nat] at hh
  have hfull : (∑ p ∈ P, (1/(p:ℝ))*(1-|Real.cos (u*Real.log (p:ℝ)/2)|)) ≤
      ∑ p ∈ primesUpTo X, (1-|Real.cos (u*Real.log (p:ℝ)/2)|)/(p:ℝ) := by
    have hh := sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ => (1/(p:ℝ))*(1-|Real.cos (u*Real.log (p:ℝ)/2)|))
      hsub (fun p _ _ => mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.abs_cos_le_one _)))
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using hh
  apply le_trans _ hfull
  dsimp only [Function.comp_def] at hlarge
  have hll0 : 0 ≤ Real.log (Real.log (X:ℝ)) := Real.log_nonneg hL
  linarith only [hs,hrep,hlarge,hll0]
end TwoPointCorrelations
end OAI
namespace OAI
namespace TwoPointCorrelations
open Filter Finset
open scoped Classical
theorem MRTWeakHurwitzGrowthInput.power_prime_tail [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput)
    {a : ℝ} (ha : (2 / 3 : ℝ) < a) (ha1 : a ≤ 1) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), T ≤ |t| → |t| ≤ 6 * X →
          |(∑ p ∈ mrtPrimePowerTail a X, characterTwist χ t p / (p : ℂ)).re| ≤ C := by
  obtain ⟨C, T, hC, hT, ht⟩ := h.prime_tail
  refine ⟨C, max T (Real.exp 1), hC, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  filter_upwards [mrt_VK_power_tail_parameters ha ha1,
    mrt_prime_power_cutoff_eventually (lt_trans (by norm_num) ha) ha1] with X hp hc
  intro q _ hq χ t hheight htX
  have hTt : T ≤ |t| := (le_max_left _ _).trans hheight
  have hH : 1 ≤ mrtVKLog (2 * t) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < |2 * t| + 3)).mpr
    have hh := (le_max_right T (Real.exp 1)).trans hheight
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨hw, hb⟩ := hp q hq t htX hH
  rw [mrt_prime_power_tail_cutoff]
  exact ht q χ t _ X hc.1 hc.2 hTt hw hb
theorem MRTWeakHurwitzGrowthInput.liouville_distance [Fact OrdinaryThetaInput] [Fact ZetaDouble] [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X →
        (1 / 10 : ℝ) * Real.log (Real.log (X : ℝ)) - K ≤
          squaredDistance liouville (characterTwist χ t) X := by
  obtain ⟨C, T, hC, _, ht⟩ := h.power_prime_tail (by norm_num : (2 / 3 : ℝ) < 3 / 4)
    (by norm_num)
  obtain ⟨D, hD, hlo⟩ := mrt_liouville_all_characters_small_height
  apply mrt_liouville_distance_from_prime_tail (C + D)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hlog)).eventually
      (eventually_ge_atTop T)
  filter_upwards [ht, hlo, he] with X ht hlo he
  intro q hq hqX χ t htX
  have hcast (p : ℕ) : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_cast
  simp only [hcast]
  by_cases hs : |t| ≤ Real.exp ((Real.log (X : ℝ)) ^ (1 / 3 : ℝ))
  · have hh := hlo q hq hqX χ t hs
    linarith
  · let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have hTt : T ≤ |t| := he.trans (le_of_not_ge hs)
    have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have h6 : |t| ≤ 6 * (X : ℝ) := htX.trans (by linarith)
    have hh := (abs_le.mp (ht q hqX χ t hTt h6)).1
    change -(C + D) ≤ (∑ p ∈ mrtPrimePowerTail (3 / 4) X,
      characterTwist χ t p / (p : ℂ)).re
    linarith
theorem MRTWeakHurwitzGrowthInput.high_prime [Fact DiskBounds] (h : MRTWeakHurwitzGrowthInput) :
    HalaszHighPrimeInput := by
  obtain ⟨C, T, _, _, ht⟩ := h.power_prime_tail (by norm_num : (2 / 3 : ℝ) < 27 / 40)
    (by norm_num)
  apply halasz_high_prime_of_three_phases
  refine ⟨C, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := ((tendsto_rpow_atTop (show (0 : ℝ) < 20 by norm_num)).comp hlog).eventually
    (eventually_ge_atTop T)
  filter_upwards [ht, he, hlog.eventually (eventually_ge_atTop (1 : ℝ))] with X ht he hL
  simp only [Function.comp_apply, Real.rpow_ofNat] at he
  intro u hu hux k hk hk3
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hktu : T ≤ |(k : ℝ) * u| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact he.trans (hu.trans (le_mul_of_one_le_left hu0 hkR))
  have hktX : |(k : ℝ) * u| ≤ 6 * (X : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hh := mul_le_mul_of_nonneg_left hux hk0
    have hh' := mul_le_mul_of_nonneg_right hk3R (show (0 : ℝ) ≤ 2 * X by positivity)
    linarith
  have hq : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 125 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hh := ht 1 (by simpa using hq) (1 : DirichletCharacter ℂ 1) ((k : ℝ) * u) hktu hktX
  have hid : (∑ p ∈ mrtPrimePowerTail (27 / 40) X,
      characterTwist (1 : DirichletCharacter ℂ 1) ((k : ℝ) * u) p / (p : ℂ)).re =
      ∑ p ∈ mrtPrimePowerTail (27 / 40) X,
        Real.cos ((k : ℝ) * u * Real.log (p : ℝ)) / (p : ℝ) := by
    simp only [Complex.re_sum]
    apply sum_congr rfl
    intro p hp
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [mrt_principal_twist_re (by norm_num) (mrtPrimeBand_prime hp)
      (mrtPrimeBand_prime hp).one_lt]
  rwa [hid] at hh
end TwoPointCorrelations
end OAI

open OAI.TwoPointCorrelations
theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3_H1_R1.H4 := by
  intro hd h₀ h₂ hθ
  letI : Fact DiskBounds := ⟨hd⟩
  letI : Fact ZetaOrigin := ⟨h₀⟩
  letI : Fact ZetaDouble := ⟨h₂⟩
  letI : Fact OrdinaryThetaInput := ⟨hθ⟩
  have h := mrt_weak_hurwitz_growth
  exact ⟨h.prime_sparse,h.high_prime,h.liouville_distance⟩

