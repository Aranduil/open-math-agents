import OMAReductions.R_lee_yang_first_zero_covering_conjecture_R1
import Mathlib

/-!
# First positive zero and a one-sided estimate for a finite Ising model

Step H1 of the reduction by @qtyan0721 of the covering conjecture in
Y. Watanabe, arXiv:2612.02542, Conjecture 1. We prove the needed
single-graph facts directly, using the Lee–Yang circle theorem argument
via Asano contraction. No result about graph covers is assumed.

Each time an edge is added, two affine activities are contracted to
one. This proves nonvanishing when every vertex favors the same spin
in modulus. Spin reversal gives the other side of the circle.
The fundamental theorem of algebra then supplies a unit root different
from one. The least positive angle and the estimate in tangent coordinates
follow from compactness and continuous differentiability.
-/
-- Credit: @jasperg619 with Codex

namespace LY

private lemma linear_disk (a b : ℂ)
    (h : ∀ x : ℂ, ‖x‖ < 1 → a + b*x ≠ 0) : ‖b‖ ≤ ‖a‖ := by
  by_contra! hlt
  have hb := (norm_nonneg a).trans_lt hlt
  apply h (-a / b)
  · rw [norm_div, norm_neg]
    exact (div_lt_one hb).2 hlt
  · rw [mul_div_cancel₀ _ (norm_pos_iff.mp hb), add_neg_cancel]

/-- Average the estimates at opposite points of the disk to remove the mixed terms. -/
private lemma disk_pair (A B C D r : ℂ) (hr : ‖r‖ < 1)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B*x + C*y + D*x*y ≠ 0) :
    ‖C‖ ^ 2 + ‖D*r‖ ^ 2 ≤ ‖A‖ ^ 2 + ‖B*r‖ ^ 2 := by
  have bound (x : ℂ) (hx : ‖x‖ < 1) :
      ‖C + D*x‖ ^ 2 ≤ ‖A + B*x‖ ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    apply linear_disk
    intro y hy
    rw [add_mul, ← add_assoc]
    exact h x y hx hy
  have pos := bound r hr
  have neg := bound (-r) (by rwa [norm_neg])
  simp only [mul_neg, ← sub_eq_add_neg] at neg
  have both := add_le_add pos neg
  rw [parallelogram_law_with_norm ℂ, parallelogram_law_with_norm ℂ] at both
  exact le_of_mul_le_mul_left both (by norm_num)

lemma contract (A B C D z : ℂ) (hz : ‖z‖ < 1)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B*x + C*y + D*x*y ≠ 0) :
    A + D*z ≠ 0 := by
  by_cases hd : D = 0
  · simpa [hd] using h 0 0 (by simp) (by simp)
  -- A single radius between ‖z‖ and 1 suffices.
  obtain ⟨t, ht, ht'⟩ := exists_between hz
  let r : ℂ := t
  have hr : ‖r‖ = t := Complex.norm_of_nonneg ((norm_nonneg z).trans ht.le)
  have hr' : ‖r‖ < 1 := hr.trans_lt ht'
  have small (X : ℂ) : ‖X*r‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg X) hr'.le
  have xy := disk_pair A B C D r hr' h
  have yx := disk_pair A C B D r hr' (by
    intro x y hx hy
    rw [add_right_comm A (C*x) (B*y), mul_right_comm D x y]
    exact h y x hy hx)
  have bound : ‖D*r‖ ≤ ‖A‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [xy, yx, small B, small C]
  have strict : ‖D*z‖ < ‖D*r‖ := by
    rw [norm_mul, norm_mul, hr]
    exact mul_lt_mul_of_pos_left ht (norm_pos_iff.mpr hd)
  intro he
  rw [eq_neg_of_add_eq_zero_left he, norm_neg] at bound
  exact (not_lt_of_ge bound) strict

lemma edge_norm (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (y : ℂ) (hy : ‖y‖ < 1) :
    ‖(b:ℂ) + a*y‖ ≤ ‖(a:ℂ) + b*y‖ ∧ 0 < ‖(a:ℂ) + b*y‖ := by
  constructor
  · have identity : ‖(a:ℂ) + b*y‖ ^ 2 - ‖(b:ℂ) + a*y‖ ^ 2 =
        (a ^ 2 - b ^ 2) * (1 - ‖y‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← sub_nonneg, identity]
    exact mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hb ha.le).mpr hba))
      (sub_nonneg.mpr (by simpa using (sq_le_sq₀ (norm_nonneg y) zero_le_one).mpr hy.le))
  · have hlt : ‖(b:ℂ) * y‖ < ‖(a:ℂ)‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hb, Complex.norm_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_right hba (norm_nonneg y)).trans_lt
        (mul_lt_of_lt_one_right ha hy)
    apply norm_pos_iff.mpr
    intro he
    rw [eq_neg_of_add_eq_zero_left he, norm_neg] at hlt
    exact lt_irrefl _ hlt

end LY

namespace LY

open Finset OMA.S_lee_yang_first_zero_covering_conjecture

noncomputable def boltz {V E : Type} [Fintype E] (e : E → Sym2 V) (J : E → ℝ)
    (σ : V → Bool) : ℂ :=
  (Real.exp (∑ i, J i * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v),
    fun _ _ => mul_comm _ _⟩ (e i)) : ℝ)

noncomputable def part {V : Type} [Fintype V] [DecidableEq V] (c : (V → Bool) → ℂ) (z : ℂ) :=
  ∑ σ : V → Bool, c σ * ∏ i, if σ i then z else (1:ℂ)

lemma z_part {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (e : E → Sym2 V) (J : E → ℝ) (t : ℝ) :
    Z e J t = (∏ _i : V, Complex.exp (-(Complex.I * (t:ℂ)))) *
      part (boltz e J) (Complex.exp (2 * Complex.I * (t:ℂ))) := by
  have factor (b : Bool) :
      Complex.exp (Complex.I * t * (spin b : ℂ)) =
        Complex.exp (-(Complex.I * t)) * (if b then Complex.exp (2 * Complex.I * t) else 1) := by
    cases b
    · simp [spin]
    · simp only [spin, ↓reduceIte, Complex.ofReal_one, mul_one, ← Complex.exp_add]
      congr 1
      ring
  unfold Z part
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Complex.exp_add, mul_left_comm _ (boltz e J σ), boltz, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => factor (σ i)

lemma angle (z : ℂ) (hn : ‖z‖ = 1) (h1 : z ≠ 1) :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ Complex.exp (2 * Complex.I * (t:ℂ)) = z := by
  have ha := Complex.norm_mul_exp_arg_mul_I z
  rw [hn, Complex.ofReal_one, one_mul] at ha
  rcases lt_trichotomy (Complex.arg z) 0 with h | h | h
  · refine ⟨(Complex.arg z + 2 * Real.pi) / 2, ?_, ?_, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · linarith
    · push_cast
      rw [show 2 * Complex.I * ((z.arg + 2 * (Real.pi : ℂ)) / 2) =
            z.arg * Complex.I + 2 * Real.pi * Complex.I by ring,
          Complex.exp_add, ha, Complex.exp_two_pi_mul_I, mul_one]
  · exact (h1 (ha.symm.trans (by simp [h]))).elim
  · refine ⟨Complex.arg z / 2, by positivity, ?_, ?_⟩
    · linarith [Complex.arg_le_pi z, Real.pi_pos]
    · push_cast
      rw [show 2 * Complex.I * ((z.arg : ℂ) / 2) = z.arg * Complex.I by ring]
      exact ha

end LY

namespace LY
open Finset OMA.S_lee_yang_first_zero_covering_conjecture

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/- We use homogeneous activities, assigning two complex numbers to each vertex.
The preferred spin has strictly greater modulus at every vertex. -/
def Stable (c : (V → Bool) → ℂ) : Prop :=
  ∀ f : V → Bool → ℂ, (∀ v, ‖f v true‖ < ‖f v false‖) →
    ∑ σ : V → Bool, c σ * ∏ i, f i (σ i) ≠ 0

lemma stable_empty : Stable (V:=V) (fun _ => 1) := by
  intro f hf
  simp only [one_mul, ← Fintype.prod_sum]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Fintype.sum_bool]
  intro h
  have hx : f i true = -f i false := eq_neg_of_add_eq_zero_left h
  have := hf i
  rw [hx, norm_neg] at this
  exact lt_irrefl _ this

lemma prod_mark (v : V) (f : V → Bool → ℂ) (w : Bool → ℂ) (σ : V → Bool) :
    (∏ i, if i = v then w (σ i) else f i (σ i)) =
    w (σ v) * ∏ i ∈ univ.erase v, f i (σ i) := by
  rw [← mul_prod_erase _ _ (mem_univ v), if_pos rfl]
  congr 1
  exact prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1

/-- Add one interaction to an arbitrary stable spin weight.
The extra variable y first carries the second endpoint of the new edge.
Contract it with the activity x at vertex v. -/
lemma stable_edge (c : (V → Bool) → ℂ) (hc : Stable c) (u v : V)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    Stable (fun σ => c σ * (if σ u = σ v then (a:ℂ) else (b:ℂ))) := by
  intro f hf
  have hpos : 0 < ‖f v false‖ := lt_of_le_of_lt (norm_nonneg _) (hf v)
  have hne := norm_pos_iff.mp hpos
  let z := f v true / f v false
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_div, div_lt_one hpos]
    exact hf v
  let base (σ : V → Bool) := c σ * ∏ i ∈ univ.erase v, f i (σ i)
  let coef (s t : Bool) := ∑ σ : V → Bool,
    if σ v = s then base σ * (if σ u = t then (a:ℂ) else (b:ℂ)) else 0
  have hxy : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      coef false false + coef true false * x + coef false true * y + coef true true * x * y ≠ 0 := by
    intro x y hx hy
    let X (s : Bool) := if s then x else (1:ℂ)
    let Y (s : Bool) := if s then (b:ℂ) + a*y else (a:ℂ) + b*y
    let g (i : V) (s : Bool) := if i = v then X s else f i s
    let F (i : V) (s : Bool) := g i s * (if i = u then Y s else 1)
    have hg (i : V) : ‖g i true‖ < ‖g i false‖ := by
      by_cases hi : i = v
      · simpa [g,hi,X] using hx
      simpa [g,hi] using hf i
    have hF (i : V) : ‖F i true‖ < ‖F i false‖ := by
      by_cases hi : i = u
      · simp only [F,hi,if_true,norm_mul]
        obtain ⟨hY,hY'⟩ := edge_norm a b ha hb hba y hy
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
          (mul_lt_mul_of_pos_right (hg u) hY')
      simpa [F,hi] using hg i
    refine ne_of_eq_of_ne ?_ (hc F hF)
    simp only [coef, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    simp only [F, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, g, prod_mark]
    cases σ u <;> cases σ v <;> simp [X,Y,base] <;> ring
  have hn := contract _ _ _ _ z hz hxy
  refine ne_of_eq_of_ne ?_ (mul_ne_zero hne hn)
  simp only [coef, sum_mul, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [← mul_prod_erase _ (fun i => f i (σ i)) (mem_univ v)]
  cases σ u <;> cases σ v <;> simp [base,z] <;> field_simp

/-- Use the one-edge lemma successively. Parallel edges are allowed. -/
lemma stable_boltz (e : E → Sym2 V) (J : E → ℝ) (hj : ∀ i, 0 < J i) :
    Stable (boltz e J) := by
  let weight (s : Finset E) (σ : V → Bool) : ℂ :=
    (Real.exp (∑ i ∈ s, J i * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v),
      fun _ _ => mul_comm _ _⟩ (e i)) : ℝ)
  suffices ht : ∀ s : Finset E, Stable (weight s) from ht univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [weight] using (stable_empty (V:=V))
  | @insert i s hi ih =>
    obtain ⟨u,v,he⟩ : ∃ u v, e i = s(u,v) := by
      induction e i using Sym2.ind with
      | _ u v => exact ⟨u,v,rfl⟩
    have eq : weight (insert i s) = fun σ => weight s σ *
        (if σ u = σ v then (Real.exp (J i) : ℂ) else (Real.exp (-J i) : ℂ)) := by
      funext σ
      simp only [weight, sum_insert hi, he, Sym2.lift_mk, Real.exp_add, Complex.ofReal_mul]
      cases σ u <;> cases σ v <;> simp [spin] <;> ring
    rw [eq]
    exact stable_edge _ ih u v (Real.exp (J i)) (Real.exp (-J i))
      (Real.exp_pos _) (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hj i]))

def invert (σ : V → Bool) (i : V) := !(σ i)

end

lemma flip_boltz {V E : Type} [Fintype E] (e : E → Sym2 V) (J : E → ℝ) (σ : V → Bool) :
    boltz e J (invert σ) = boltz e J σ := by
  unfold boltz
  apply congrArg (fun r : ℝ => (Real.exp r : ℂ))
  apply sum_congr rfl
  intro i _
  congr 1
  induction e i using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, invert]
    cases σ u <;> cases σ v <;> norm_num [spin]

/-- The all-spin reversal rules out a zero outside the unit circle
by the very same strict inequality for the reversed activities. -/
lemma unit_of_root {V : Type} [Fintype V] [DecidableEq V] (c : (V → Bool) → ℂ) (hc : Stable c)
    (hf : ∀ σ, c (invert σ) = c σ) (z : ℂ) (hz : part c z = 0) :
    ‖z‖ = 1 := by
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact (hc (fun _ b => if b then z else 1) (fun _ => by simpa using h) hz).elim
  · exact h
  · have hswap : Function.Involutive (invert (V:=V)) := by
      intro σ
      funext i
      simp [invert]
    let f (_ : V) (b : Bool) : ℂ := if b then 1 else z
    have e : (∑ σ : V → Bool, c σ * ∏ i, f i (σ i)) = part c z := by
      unfold part
      apply Fintype.sum_equiv (hswap.toPerm invert)
      intro σ
      change _ = c (invert σ) * ∏ i, if invert σ i then z else 1
      rw [hf]
      congr 1
      apply prod_congr rfl
      intro i _
      cases hσ : σ i <;> simp [invert,f,hσ]
    exact (hc f (fun _ => by simpa [f] using h) (e.trans hz)).elim

end LY

namespace LY
open Finset Polynomial

/-- At zero only the all-false configuration contributes. At one the
all-true configuration gives a strictly positive additional real part. -/
lemma root {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (c : (V → Bool) → ℂ) (h : ∀ σ, 0 < (c σ).re) :
    part c 1 ≠ 0 ∧ ∃ z : ℂ, part c z = 0 := by
  have hzero : part c 0 = c (fun _ => false) := by
    unfold part
    rw [Finset.sum_eq_single_of_mem (fun _ : V => false) (Finset.mem_univ _)]
    · simp
    · intro σ _ hσ
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
      have hi' : σ i = true := by simpa using hi
      have hz : (∏ j, if σ j then (0 : ℂ) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi'])
      rw [hz, mul_zero]
  have hone : part c 1 = ∑ σ, c σ := by simp [part]
  have hlt : (part c 0).re < (part c 1).re := by
    rw [hzero, hone, Complex.re_sum]
    have hne : (fun _ : V => true) ≠ (fun _ : V => false) := by
      obtain ⟨i⟩ := ‹Nonempty V›
      intro he
      exact (by decide : true ≠ false) (congrFun he i)
    exact Finset.single_lt_sum hne (mem_univ _) (mem_univ _) (h _) (fun σ _ _ => (h σ).le)
  constructor
  · have hpos : 0 < (part c 1).re := lt_trans (by rw [hzero]; exact h _) hlt
    intro he
    simp [he] at hpos
  · let p : ℂ[X] := ∑ σ : V → Bool, C (c σ) * ∏ i, if σ i then X else (1 : ℂ[X])
    have heval (z : ℂ) : p.eval z = part c z := by
      simp only [p, part, eval_finsetSum, eval_mul, eval_C, eval_prod, apply_ite (eval z),
        eval_X, eval_one]
    have hd : p.degree ≠ 0 := by
      intro he
      apply hlt.ne
      rw [← heval 0, ← heval 1, eq_C_of_degree_le_zero he.le, eval_C, eval_C]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hd
    exact ⟨z, (heval z).symm.trans hz⟩

end LY

namespace LY
open OMA.S_lee_yang_first_zero_covering_conjecture

/-- A zero below π gives the first positive zero. In the tangent
parameter the partition function is Lipschitz up to this endpoint. -/
lemma finish {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (e : E → Sym2 V) (J : E → ℝ) (hne : Z e J 0 ≠ 0)
    (hz : ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ Z e J t = 0) :
    ∃ T : ℝ, 0 < T ∧ Z e J (2 * Real.arctan T) = 0 ∧
      (∀ t : ℝ, 0 < t → t < 2 * Real.arctan T → Z e J t ≠ 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x < T →
        ‖Z e J (2 * Real.arctan x)‖ ≤ C * (T - x) := by
  have hZ : ContDiff ℝ 1 (Z e J) := by
    unfold Z
    have hc : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    apply ContDiff.sum
    intro σ _
    apply ContDiff.cexp
    exact contDiff_const.add ((contDiff_const.mul hc).mul contDiff_const)
  obtain ⟨b, hb, hbπ, hbz⟩ := hz
  let S := Set.Icc 0 b ∩ {t : ℝ | Z e J t = 0}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hZ.continuous continuous_const)
  obtain ⟨a, ha, hmin⟩ := hS.exists_isLeast ⟨b, ⟨hb.le, le_rfl⟩, hbz⟩
  have haz : Z e J a = 0 := ha.2
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha.1.1 ?_
    intro h
    exact hne (h.symm ▸ haz)
  have haπ : a / 2 < Real.pi / 2 := by linarith [ha.1.2]
  let T := Real.tan (a / 2)
  have hT : 0 < T := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) haπ
  have harg : 2 * Real.arctan T = a := by
    rw [show Real.arctan T = a / 2 from Real.arctan_tan (by linarith [Real.pi_pos]) haπ]
    ring
  have hzero : Z e J (2 * Real.arctan T) = 0 := by rw [harg, haz]
  refine ⟨T, hT, hzero, ?_, ?_⟩
  · intro t ht ht' ht0
    rw [harg] at ht'
    exact (not_le.mpr ht') (hmin ⟨⟨ht.le, ht'.le.trans ha.1.2⟩, ht0⟩)
  · have hF : ContDiff ℝ 1 (fun x : ℝ => Z e J (2 * Real.arctan x)) :=
      hZ.comp (contDiff_const.mul Real.contDiff_arctan)
    obtain ⟨K, hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_Icc (0 : ℝ) T) isCompact_Icc
    refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
    intro x hx hxT
    have h := hK.dist_le_mul x ⟨hx.le, hxT.le⟩ T ⟨hT.le, le_rfl⟩
    rw [hzero, dist_zero_right, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxT)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxT.le))

end LY

theorem OMA.solution : OMA.R_lee_yang_first_zero_covering_conjecture_R1.H1 := by
  intro V E _ _ _ e J _ hconn hj
  let : Nonempty V := hconn.nonempty
  have hpos (σ : V → Bool) : 0 < (LY.boltz e J σ).re := by
    exact Real.exp_pos _
  obtain ⟨hone, z, hz⟩ := LY.root (LY.boltz e J) hpos
  have hn := LY.unit_of_root _ (LY.stable_boltz e J hj) (LY.flip_boltz e J) z hz
  have hne : z ≠ 1 := fun h => hone (h ▸ hz)
  obtain ⟨t,ht,hπ,he⟩ := LY.angle z hn hne
  refine LY.finish e J ?_ ⟨t,ht,hπ,?_⟩
  · rw [LY.z_part]
    simpa using hone
  · rw [LY.z_part,he,hz,mul_zero]

