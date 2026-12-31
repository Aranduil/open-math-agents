import OMAReductions.R_lee_yang_first_zero_covering_conjecture_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Pin one vertex per component. The maximum modulus principle compares the two
-- pinned Lee-Yang polynomials, so each pin costs one factor (1 - r) on the
-- radius to a zero. Hence the order of a zero is at most the component count.


namespace OMA.P_lee_yang_first_zero_covering_conjecture_R1_H2

open OMA.S_lee_yang_first_zero_covering_conjecture
open Finset

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Homogeneous Lee-Yang polynomial on the vertex set `S`. -/
noncomputable def F (t : W → W → ℝ) (S : Finset W) (p q : W → ℂ) : ℂ :=
  ∑ A ∈ S.powerset, (∏ a ∈ A, p a) * (∏ b ∈ S \ A, q b) * ∏ a ∈ A, ∏ b ∈ S \ A, (t a b : ℂ)

lemma F_insert (t : W → W → ℝ) (S : Finset W) (v : W) (hv : v ∉ S) (p q : W → ℂ) :
    F t (insert v S) p q = q v * F t S (fun a => p a * t a v) q
      + p v * F t S p (fun b => q b * t v b) := by
  unfold F
  rw [Finset.sum_powerset_insert hv, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hA' := Finset.mem_powerset.mp hA
    have hvA : v ∉ A := fun h => hv (hA' h)
    have h1 : insert v S \ A = insert v (S \ A) := Finset.insert_sdiff_of_notMem _ hvA
    have h2 : v ∉ S \ A := fun h => hv (Finset.mem_sdiff.mp h).1
    rw [h1, Finset.prod_insert h2, Finset.prod_mul_distrib]
    have h3 : ∏ a ∈ A, ∏ b ∈ insert v (S \ A), (t a b : ℂ)
        = (∏ a ∈ A, (t a v : ℂ)) * ∏ a ∈ A, ∏ b ∈ S \ A, (t a b : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => Finset.prod_insert h2
    rw [h3]; ring
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hA' := Finset.mem_powerset.mp hA
    have hvA : v ∉ A := fun h => hv (hA' h)
    have h1 : insert v S \ insert v A = S \ A := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (Or.inl h) h'
        · exact ⟨h, fun h2 => h' (Or.inr h2)⟩
      · rintro ⟨h, h'⟩
        exact ⟨Or.inr h, fun h2 => h2.elim (fun h3 => hv (h3 ▸ h)) h'⟩
    rw [h1, Finset.prod_insert hvA, Finset.prod_insert hvA, Finset.prod_mul_distrib]
    ring

lemma F_symm (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (S : Finset W) (p q : W → ℂ) :
    F t S p q = F t S q p := by
  unfold F
  refine Finset.sum_nbij' (fun A => S \ A) (fun A => S \ A) ?_ ?_ ?_ ?_ ?_
  · intro A _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A hA; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)
  · intro A hA; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)
  · intro A hA
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA), Finset.prod_comm]
    simp only [ht]
    rw [mul_comm (∏ a ∈ A, p a)]

lemma F_conj (t : W → W → ℝ) (S : Finset W) (p q : W → ℂ) :
    (starRingEnd ℂ) (F t S p q) =
      F t S (fun a => (starRingEnd ℂ) (p a)) (fun a => (starRingEnd ℂ) (q a)) := by
  unfold F
  simp only [map_sum, map_mul, map_prod, Complex.conj_ofReal]

lemma F_scale (t : W → W → ℝ) (S : Finset W) (p q z : W → ℂ) :
    F t S (fun a => z a * p a) (fun a => z a * q a) = (∏ a ∈ S, z a) * F t S p q := by
  unfold F
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_sdiff (Finset.mem_powerset.mp hA)]
  ring

/-- On the torus both pinned partition functions have the same modulus. -/
lemma torus (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (S : Finset W) (s : W → ℝ)
    (z : W → ℂ) (hz : ∀ b, ‖z b‖ = 1) :
    ‖F t S z (fun b => (s b : ℂ))‖ = ‖F t S (fun b => z b * s b) (fun _ => 1)‖ := by
  have hzz : ∀ b, z b * (starRingEnd ℂ) (z b) = 1 := by
    intro b; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have h := F_scale t S (fun b => (starRingEnd ℂ) (z b) * s b) (fun _ => 1) z
  have h1 : (fun a => z a * ((starRingEnd ℂ) (z a) * (s a : ℂ))) = fun a => (s a : ℂ) := by
    funext a; rw [← mul_assoc, hzz, one_mul]
  have h2 : (fun a => z a * (1 : ℂ)) = z := by funext a; rw [mul_one]
  rw [h1, h2, F_symm t ht] at h
  rw [h, norm_mul, Finset.prod_congr rfl (fun _ _ => rfl), norm_prod,
    Finset.prod_eq_one (fun a _ => hz a), one_mul, ← Complex.norm_conj, F_conj]
  congr 2
  · funext a; simp
  · funext a; simp

lemma F_diff (t : W → W → ℝ) (S : Finset W) (p q : W → ℂ → ℂ)
    (hp : ∀ b, Differentiable ℂ (p b)) (hq : ∀ b, Differentiable ℂ (q b)) :
    Differentiable ℂ (fun w => F t S (fun b => p b w) (fun b => q b w)) := by
  unfold F
  refine Differentiable.fun_sum fun A _ => ?_
  refine Differentiable.mul (Differentiable.mul ?_ ?_) (differentiable_const _)
  · exact Differentiable.fun_finsetProd fun b _ => hp b
  · exact Differentiable.fun_finsetProd fun b _ => hq b

lemma upd_diff (z : W → ℂ) (u b : W) : Differentiable ℂ (fun w => Function.update z u w b) := by
  by_cases h : b = u
  · subst h; simp only [Function.update_self]; exact differentiable_id
  · simp only [Function.update_of_ne h]; exact differentiable_const _

lemma ratio_strict (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (S : Finset W)
    (hN : ∀ z : W → ℂ, (∀ b, ‖z b‖ < 1) → F t S z (fun _ => 1) ≠ 0)
    (s : W → ℝ) (hs0 : ∀ b, 0 < s b) (hs1 : ∀ b, s b < 1) (U : Finset W) :
    ∀ z : W → ℂ, (∀ b, ‖z b‖ ≤ 1) → (∀ b, b ∉ U → ‖z b‖ = 1) →
    ‖F t S z (fun b => (s b : ℂ))‖ ≤ ‖F t S (fun b => z b * s b) (fun _ => 1)‖ := by
  induction U using Finset.induction_on with
  | empty => intro z _ h; exact (torus t ht S s z fun b => h b (Finset.notMem_empty b)).le
  | insert u U _ ih =>
    intro z hz hU
    have hbd : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ b, ‖Function.update z u w b‖ ≤ 1 := by
      intro w hw b
      by_cases h : b = u
      · subst h; simpa using hw
      · rw [Function.update_of_ne h]; exact hz b
    have hne : ∀ w : ℂ, ‖w‖ ≤ 1 →
        F t S (fun b => Function.update z u w b * s b) (fun _ => 1) ≠ 0 := by
      intro w hw
      apply hN
      intro b
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 b).le]
      calc _ ≤ 1 * s b := mul_le_mul_of_nonneg_right (hbd w hw b) (hs0 b).le
        _ < 1 := by rw [one_mul]; exact hs1 b
    have hd1 : Differentiable ℂ (fun w => F t S (Function.update z u w) (fun b => (s b : ℂ))) :=
      F_diff t S (fun b w => Function.update z u w b) (fun b _ => (s b : ℂ))
        (upd_diff z u) (fun _ => differentiable_const _)
    have hd2 : Differentiable ℂ
        (fun w => F t S (fun b => Function.update z u w b * s b) (fun _ => 1)) :=
      F_diff t S (fun b w => Function.update z u w b * s b) (fun _ _ => 1)
        (fun b => (upd_diff z u b).mul_const _) (fun _ => differentiable_const _)
    have key : ‖F t S (Function.update z u (z u)) (fun b => (s b : ℂ)) /
        F t S (fun b => Function.update z u (z u) b * s b) (fun _ => 1)‖ ≤ 1 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0:ℂ) 1)
        (f := fun w => F t S (Function.update z u w) (fun b => (s b : ℂ)) /
          F t S (fun b => Function.update z u w b * s b) (fun _ => 1))
        Metric.isBounded_ball ?_ ?_ ?_
      · apply DifferentiableOn.diffContOnCl
        rw [closure_ball (0:ℂ) one_ne_zero]
        intro w hw
        exact (hd1 w).differentiableWithinAt.div (hd2 w).differentiableWithinAt
          (hne w (by simpa using hw))
      · intro w hw
        rw [frontier_ball (0:ℂ) one_ne_zero] at hw
        have hw1 : ‖w‖ = 1 := by simpa using hw
        rw [norm_div]
        refine div_le_one_of_le₀ (ih _ (hbd w hw1.le) ?_) (norm_nonneg _)
        intro b hb
        by_cases h : b = u
        · subst h; simpa using hw1
        · rw [Function.update_of_ne h]
          exact hU b (by simp [h, hb])
      · rw [closure_ball (0:ℂ) one_ne_zero]; simpa using hz u
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hne _ (hz u))), Function.update_eq_self] at key
    exact key

lemma ratio (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (S : Finset W)
    (hN : ∀ z : W → ℂ, (∀ b, ‖z b‖ < 1) → F t S z (fun _ => 1) ≠ 0)
    (s : W → ℝ) (hs0 : ∀ b, 0 < s b) (hs1 : ∀ b, s b ≤ 1) (z : W → ℂ) (hz : ∀ b, ‖z b‖ ≤ 1) :
    ‖F t S z (fun b => (s b : ℂ))‖ ≤ ‖F t S (fun b => z b * s b) (fun _ => 1)‖ := by
  have hc1 : Continuous fun r : ℝ => ‖F t S z (fun b => ((r * s b : ℝ) : ℂ))‖ := by
    unfold F; fun_prop
  have hc2 : Continuous fun r : ℝ => ‖F t S (fun b => z b * ((r * s b : ℝ) : ℂ)) (fun _ => 1)‖ := by
    unfold F; fun_prop
  have h1 := (hc1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have h2 := (hc2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [one_mul] at h1 h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  refine ratio_strict t ht S hN (fun b => r * s b) (fun b => mul_pos hr.1 (hs0 b)) (fun b => ?_)
    Finset.univ z hz (fun b hb => absurd (Finset.mem_univ b) hb)
  calc r * s b ≤ r * 1 := mul_le_mul_of_nonneg_left (hs1 b) hr.1.le
    _ < 1 := by rw [mul_one]; exact hr.2

lemma split (t : W → W → ℝ) (S : Finset W) (v : W) (hv : v ∉ S) (z : W → ℂ) :
    F t (insert v S) z (fun _ => 1) = F t S (fun a => z a * t a v) (fun _ => 1)
      + z v * F t S z (fun b => (t v b : ℂ)) := by
  rw [F_insert t S v hv]; simp only [one_mul]

lemma split_bound (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (h0 : ∀ a b, 0 < t a b)
    (h1 : ∀ a b, t a b ≤ 1) (S : Finset W) (v : W) (hv : v ∉ S)
    (hN : ∀ z : W → ℂ, (∀ b, ‖z b‖ < 1) → F t S z (fun _ => 1) ≠ 0)
    (z : W → ℂ) (hz : ∀ b, ‖z b‖ ≤ 1) :
    (1 - ‖z v‖) * ‖F t S (fun a => z a * t a v) (fun _ => 1)‖ ≤
      ‖F t (insert v S) z (fun _ => 1)‖ := by
  have hr := ratio t ht S hN (fun b => t v b) (h0 v) (h1 v) z hz
  have he : (fun b => z b * ((t v b : ℝ) : ℂ)) = fun a => z a * t a v := by
    funext a; rw [ht v a]
  simp only [he] at hr
  rw [split t S v hv]
  have h3 := norm_sub_le_norm_add (F t S (fun a => z a * t a v) (fun _ => 1))
    (z v * F t S z (fun b => (t v b : ℂ)))
  rw [norm_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left hr (norm_nonneg (z v))
  linarith

lemma mul_t_le (x : ℂ) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : ‖x * (r : ℂ)‖ ≤ ‖x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma lee_yang (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (h0 : ∀ a b, 0 < t a b)
    (h1 : ∀ a b, t a b ≤ 1) (S : Finset W) :
    ∀ z : W → ℂ, (∀ b, ‖z b‖ < 1) → F t S z (fun _ => 1) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => intro z _; simp [F]
  | insert v S hv ih =>
    intro z hz
    have hb := split_bound t ht h0 h1 S v hv ih z (fun b => (hz b).le)
    have hA := ih (fun a => z a * t a v)
      (fun b => (mul_t_le _ _ (h0 b v) (h1 b v)).trans_lt (hz b))
    have : 0 < (1 - ‖z v‖) * ‖F t S (fun a => z a * t a v) (fun _ => 1)‖ :=
      mul_pos (sub_pos.mpr (hz v)) (norm_pos_iff.mpr hA)
    exact norm_pos_iff.mp (this.trans_le hb)

/-- Radial lower bound: pin one vertex of `R` at a time. -/
lemma radial (t : W → W → ℝ) (ht : ∀ a b, t a b = t b a) (h0 : ∀ a b, 0 < t a b)
    (h1 : ∀ a b, t a b ≤ 1) (n : ℕ) : ∀ S : Finset W, S.card = n → ∀ a : W → ℂ,
    (∀ b, ‖a b‖ ≤ 1) → ∀ R : Finset W, R ⊆ S →
    (∀ X : Finset W, X ⊆ S → X.Nonempty → (∀ b ∈ X, ∀ c ∈ S, t b c < 1 → c ∈ X) →
      ∃ b ∈ X, b ∈ R ∨ ‖a b‖ < 1) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      c * (1 - r) ^ R.card ≤ ‖F t S (fun b => (r : ℂ) * a b) (fun _ => 1)‖ := by
  induction n with
  | zero =>
    intro S hS a _ R hR _
    have hS' := Finset.card_eq_zero.mp hS
    subst hS'
    have hR' := Finset.subset_empty.mp hR
    subst hR'
    exact ⟨1, one_pos, fun r _ _ => by simp [F]⟩
  | succ n ih =>
    intro S hS a ha R hR hX
    have step : ∀ v ∈ S, ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
        (1 - r * ‖a v‖) * (c * (1 - r) ^ (R.erase v).card) ≤
          ‖F t S (fun b => (r : ℂ) * a b) (fun _ => 1)‖ := by
      intro v hv
      have hle : ∀ b, ‖a b * (t b v : ℂ)‖ ≤ ‖a b‖ := fun b => mul_t_le _ _ (h0 b v) (h1 b v)
      obtain ⟨c, hc, hcr⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; rfl)
        (fun b => a b * t b v) (fun b => (hle b).trans (ha b)) (R.erase v)
        (Finset.erase_subset_erase v hR) (by
          intro X hXS hXn hcl
          by_cases hh : ∃ b ∈ X, t b v < 1
          · obtain ⟨b, hb, hbt⟩ := hh
            refine ⟨b, hb, Or.inr ?_⟩
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 b v).le]
            calc _ ≤ 1 * t b v := mul_le_mul_of_nonneg_right (ha b) (h0 b v).le
              _ < 1 := by rw [one_mul]; exact hbt
          · push Not at hh
            obtain ⟨b, hb, hbb⟩ := hX X (hXS.trans (Finset.erase_subset _ _)) hXn (by
              intro b hb c hcS hbc
              by_cases hcv : c = v
              · subst hcv; exact absurd hbc (not_lt.mpr (hh b hb))
              · exact hcl b hb c (Finset.mem_erase.mpr ⟨hcv, hcS⟩) hbc)
            refine ⟨b, hb, hbb.imp (fun h => ?_) (fun h => (hle b).trans_lt h)⟩
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hXS hb)).1, h⟩)
      refine ⟨c, hc, fun r hr0 hr1 => ?_⟩
      have hnr : ∀ b, ‖(r : ℂ) * a b‖ = r * ‖a b‖ := fun b => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      have hb1 : ∀ b, r * ‖a b‖ ≤ 1 := fun b =>
        mul_le_one₀ hr1.le (norm_nonneg _) (ha b)
      have hsb := split_bound t ht h0 h1 (S.erase v) v (Finset.notMem_erase v S)
        (lee_yang t ht h0 h1 _) (fun b => (r : ℂ) * a b) (fun b => by rw [hnr]; exact hb1 b)
      rw [Finset.insert_erase hv, hnr] at hsb
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hb1 v))) hsb
      have := hcr r hr0 hr1
      simpa only [mul_assoc] using this
    by_cases hRn : R.Nonempty
    · obtain ⟨v, hv⟩ := hRn
      obtain ⟨c, hc, h⟩ := step v (hR hv)
      refine ⟨c, hc, fun r hr0 hr1 => le_trans ?_ (h r hr0 hr1)⟩
      have hcard : R.card = (R.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
      rw [hcard, pow_succ]
      have h2 : 1 - r ≤ 1 - r * ‖a v‖ := by
        have := mul_le_of_le_one_right hr0 (ha v); linarith
      have h3 : 0 ≤ c * (1 - r) ^ (R.erase v).card :=
        mul_nonneg hc.le (pow_nonneg (sub_nonneg.mpr hr1.le) _)
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    · have hRe := Finset.not_nonempty_iff_eq_empty.mp hRn
      subst hRe
      have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv, hvv⟩ := hX S subset_rfl hSn (fun _ _ c hc _ => hc)
      have hav : ‖a v‖ < 1 := hvv.resolve_left (Finset.notMem_empty v)
      obtain ⟨c, hc, h⟩ := step v hv
      refine ⟨(1 - ‖a v‖) * c, mul_pos (sub_pos.mpr hav) hc, fun r hr0 hr1 => ?_⟩
      refine le_trans ?_ (h r hr0 hr1)
      have h2 : 1 - ‖a v‖ ≤ 1 - r * ‖a v‖ := by
        have := mul_le_of_le_one_left (norm_nonneg (a v)) hr1.le; linarith
      simp only [Finset.erase_empty, Finset.card_empty, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right h2 hc.le

/-- One-variable polynomial. -/
noncomputable def P (t : W → W → ℝ) : Polynomial ℂ :=
  ∑ A ∈ (Finset.univ : Finset W).powerset,
    Polynomial.C (∏ a ∈ A, ∏ b ∈ Finset.univ \ A, (t a b : ℂ)) * Polynomial.X ^ A.card

lemma P_eval (t : W → W → ℝ) (z : ℂ) :
    (P t).eval z = F t Finset.univ (fun _ => z) (fun _ => 1) := by
  unfold P F
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.prod_const, one_pow, mul_one]
  ring

/-- The order of a unimodular root is at most the number of pinned vertices. -/
lemma order_le (p q : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) (k m : ℕ)
    (hp : p = (Polynomial.X - Polynomial.C z) ^ k * q) (c : ℝ) (hc : 0 < c)
    (h : ∀ r : ℝ, 0 ≤ r → r < 1 → c * (1 - r) ^ m ≤ ‖p.eval ((r : ℂ) * z)‖) : k ≤ m := by
  by_contra! hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have hcont : Continuous fun r : ℝ => (1 - r) ^ (j + 1) * ‖q.eval ((r : ℂ) * z)‖ := by
    have : Continuous fun r : ℝ => q.eval ((r : ℂ) * z) := q.continuous.comp (by fun_prop)
    fun_prop
  have hl := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [sub_self, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hl
  have : c ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    have h1 := h r hr.1.le hr.2
    have hpos : 0 < 1 - r := sub_pos.mpr hr.2
    have h2 : ‖(r : ℂ) * z - z‖ = 1 - r := by
      have : (r : ℂ) * z - z = ((r - 1 : ℝ) : ℂ) * z := by push_cast; ring
      rw [this, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos hpos]
    rw [hp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, norm_mul, norm_pow, h2] at h1
    have h3 : (1 - r) ^ (m + j + 1) = (1 - r) ^ m * (1 - r) ^ (j + 1) := by
      rw [add_assoc, pow_add]
    rw [h3, mul_comm c, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos hpos m)
  linarith

/-- Edge Boltzmann factor between two vertices. -/
noncomputable def tt {D : Type} [Fintype D] (d : D → Sym2 W) (K : D → ℝ) (a b : W) : ℝ :=
  Real.exp (-2 * ∑ e, if d e = s(a, b) then K e else 0)

lemma edge_cut (A : Finset W) (s : Sym2 W) (k : ℝ) (σ : W → Bool)
    (hσ : ∀ v, σ v = decide (v ∉ A)) :
    k * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩ s
      = k + -2 * ∑ a ∈ A, ∑ b ∈ Finset.univ \ A, if s = s(a, b) then k else 0 := by
  induction s using Sym2.inductionOn with
  | _ u v =>
    rw [Sym2.lift_mk]
    simp only [hσ, spin]
    have zero : (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, s(u, v) ≠ s(a, b)) →
        ∑ a ∈ A, ∑ b ∈ Finset.univ \ A, (if s(u, v) = s(a, b) then k else 0) = 0 :=
      fun h => Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg (h a ha b hb)
    have one : ∀ x y : W, s(u, v) = s(x, y) → x ∈ A → y ∉ A →
        ∑ a ∈ A, ∑ b ∈ Finset.univ \ A, (if s(u, v) = s(a, b) then k else 0) = k := by
      intro x y hxy hx hy
      rw [hxy]
      have hy' : y ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
      rw [Finset.sum_eq_single_of_mem x hx, Finset.sum_eq_single_of_mem y hy', if_pos rfl]
      · intro b _ hb
        refine if_neg fun h => ?_
        rcases Sym2.eq_iff.mp h with h | h
        · exact hb h.2.symm
        · exact hy (h.2 ▸ hx)
      · intro a ha hax
        refine Finset.sum_eq_zero fun b hb => if_neg fun h => ?_
        rcases Sym2.eq_iff.mp h with h | h
        · exact hax h.1.symm
        · exact hy (h.2 ▸ ha)
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · rw [zero]
      · simp [hu, hv]
      · intro a _ b hb h
        have hb' := (Finset.mem_sdiff.mp hb).2
        rcases Sym2.eq_iff.mp h with h | h
        · exact hb' (h.2 ▸ hv)
        · exact hb' (h.1 ▸ hu)
    · rw [one u v rfl hu hv]; simp [hu, hv]; ring
    · rw [one v u Sym2.eq_swap hv hu]; simp [hu, hv]; ring
    · rw [zero]
      · simp [hu, hv]
      · intro a ha b _ h
        rcases Sym2.eq_iff.mp h with h | h
        · exact hu (h.1 ▸ ha)
        · exact hv (h.2 ▸ ha)

lemma spin_sum (A : Finset W) (σ : W → Bool) (hσ : ∀ v, σ v = decide (v ∉ A)) :
    ∑ v, spin (σ v) = (Fintype.card W : ℝ) - 2 * A.card := by
  have h : ∀ v, spin (σ v) = 1 - 2 * (if v ∈ A then (1:ℝ) else 0) := by
    intro v; rw [hσ]; by_cases hv : v ∈ A <;> simp [spin, hv]; norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma Z_eq {D : Type} [Fintype D] (d : D → Sym2 W) (K : D → ℝ) (θ : ℝ) :
    Z d K θ = Complex.exp (((∑ e, K e : ℝ) : ℂ) + Complex.I * θ * (Fintype.card W : ℂ)) *
      (P (tt d K)).eval (Complex.exp (-2 * Complex.I * θ)) := by
  unfold Z P
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun σ => Finset.univ.filter fun v => σ v = false)
    (fun A v => decide (v ∉ A)) ?_ ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro A _; exact Finset.mem_univ _
  · intro σ _; funext v; by_cases h : σ v = false <;> simp [h]
  · intro A _; ext v; simp
  · intro σ _
    set A := Finset.univ.filter fun v => σ v = false with hA
    have hσ : ∀ v, σ v = decide (v ∉ A) := by
      intro v; by_cases h : σ v = false <;> simp [hA, h]
    have hE : ∑ e, K e * Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v),
        fun _ _ => mul_comm _ _⟩ (d e) = ∑ e, K e + ∑ a ∈ A, ∑ b ∈ Finset.univ \ A,
          (-2 * ∑ e, if d e = s(a, b) then K e else 0) := by
      rw [Finset.sum_congr rfl fun e _ => edge_cut A (d e) (K e) σ hσ, Finset.sum_add_distrib]
      congr 1
      simp only [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have ht : ∏ a ∈ A, ∏ b ∈ Finset.univ \ A, (tt d K a b : ℂ) =
        Complex.exp ((∑ a ∈ A, ∑ b ∈ Finset.univ \ A,
          (-2 * ∑ e, if d e = s(a, b) then K e else 0) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_sum]
      simp only [Real.exp_sum, tt, Complex.ofReal_prod]
    rw [hE, spin_sum A σ hσ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, ht, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

noncomputable def uu (x : ℝ) : ℂ := (1 - Complex.I * x) / (1 + Complex.I * x)

lemma den_ne (x : ℝ) : (1 + Complex.I * x : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma num_ne (x : ℝ) : (1 - Complex.I * x : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma exp_arctan (x : ℝ) :
    Complex.exp (-2 * Complex.I * ((2 * Real.arctan x : ℝ) : ℂ)) = uu x ^ 2 := by
  have hc : (Real.cos (Real.arctan x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cos_arctan_pos x).ne'
  have hs : (Real.sin (Real.arctan x) : ℂ) = x * Real.cos (Real.arctan x) := by
    have := Real.tan_mul_cos (Real.cos_arctan_pos x).ne'
    rw [Real.tan_arctan] at this
    exact_mod_cast this.symm
  have h1 : Complex.exp (Complex.I * Real.arctan x) =
      Real.cos (Real.arctan x) * (1 + Complex.I * x) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    ring
  have h2 : Complex.exp (-(Complex.I * Real.arctan x)) =
      Real.cos (Real.arctan x) * (1 - Complex.I * x) := by
    rw [show -(Complex.I * (Real.arctan x : ℂ)) = (-(Real.arctan x) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hs]
    ring
  have h3 : uu x = Complex.exp (-(Complex.I * Real.arctan x)) /
      Complex.exp (Complex.I * Real.arctan x) := by
    rw [h1, h2, uu, mul_div_mul_left _ _ hc]
  rw [h3, ← Complex.exp_sub, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma uu_diff (x T : ℝ) : uu x ^ 2 - uu T ^ 2 =
    ((T - x : ℝ) : ℂ) * (4 * Complex.I * ((1 + x * T : ℝ) : ℂ) /
      ((1 + Complex.I * x) ^ 2 * (1 + Complex.I * T) ^ 2)) := by
  have h1 := den_ne x
  have h2 := den_ne T
  unfold uu
  field_simp
  push_cast
  linear_combination (4 * Complex.I * x * T * (x - T)) * Complex.I_sq

lemma uu_norm (x : ℝ) : ‖uu x ^ 2‖ = 1 := by
  rw [← exp_arctan, Complex.norm_exp]
  simp [-Complex.ofReal_arctan]

lemma uu_cont : Continuous uu := by
  unfold uu
  exact Continuous.div (by fun_prop) (by fun_prop) den_ne

open Classical in
theorem final (W D : Type) [Fintype W] [DecidableEq W] [Fintype D] (d : D → Sym2 W)
    (K : D → ℝ) (hK : ∀ b, 0 < K b) (T : ℝ) (hT : 0 < T)
    (hZ : ∀ x : ℝ, 0 < x → x < T → Z d K (2 * Real.arctan x) ≠ 0) :
    ∃ k : ℕ, k ≤ Nat.card (adj d).ConnectedComponent ∧
      (0 < k → Z d K (2 * Real.arctan T) = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < T →
        c * (T - x) ^ k ≤ ‖Z d K (2 * Real.arctan x)‖ := by
  have ht : ∀ a b, tt d K a b = tt d K b a := by
    intro a b; unfold tt; rw [Sym2.eq_swap]
  have h0 : ∀ a b, 0 < tt d K a b := fun a b => Real.exp_pos _
  have h1 : ∀ a b, tt d K a b ≤ 1 := by
    intro a b
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ ∑ e, if d e = s(a, b) then K e else 0 :=
      Finset.sum_nonneg fun e _ => by split_ifs <;> [exact (hK e).le; exact le_rfl]
    linarith
  have hlt : ∀ a b, (adj d).Adj a b → tt d K a b < 1 := by
    intro a b hab
    rw [adj, SimpleGraph.fromRel_adj] at hab
    obtain ⟨e, he⟩ : ∃ e, d e = s(a, b) := by
      rcases hab.2 with h | ⟨e, he⟩
      · exact h
      · exact ⟨e, he.trans Sym2.eq_swap⟩
    unfold tt
    rw [← Real.exp_zero]
    refine Real.exp_lt_exp.mpr ?_
    have : 0 < ∑ e, if d e = s(a, b) then K e else 0 := by
      refine Finset.sum_pos' (fun e _ => by split_ifs <;> [exact (hK e).le; exact le_rfl])
        ⟨e, Finset.mem_univ _, ?_⟩
      rw [if_pos he]; exact hK e
    linarith
  set t := tt d K with htt
  set z := uu T ^ 2 with hz
  have hz1 : ‖z‖ = 1 := uu_norm T
  have hnorm : ∀ x : ℝ, ‖Z d K (2 * Real.arctan x)‖ =
      Real.exp (∑ e, K e) * ‖(P t).eval (uu x ^ 2)‖ := by
    intro x
    rw [Z_eq, exp_arctan, norm_mul, Complex.norm_exp]
    congr 2
    simp [-Complex.ofReal_arctan]
  have hP0 : (P t).eval 0 ≠ 0 := by
    rw [P_eval]; exact lee_yang t ht h0 h1 _ _ (fun _ => by simp)
  have hPne : P t ≠ 0 := fun h => hP0 (by rw [h, Polynomial.eval_zero])
  obtain ⟨q, hq, hqd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (P t) hPne z
  set k := (P t).rootMultiplicity z with hk
  have hqz : q.eval z ≠ 0 := fun h => hqd (Polynomial.dvd_iff_isRoot.mpr h)
  -- one representative in each component
  let rep : (adj d).ConnectedComponent → W := fun c => c.out
  let R : Finset W := Finset.univ.image rep
  obtain ⟨c, hc, hcr⟩ := radial t ht h0 h1 _ Finset.univ rfl (fun _ => z) (fun _ => hz1.le) R
    (Finset.subset_univ _) (by
      intro X _ hXn hcl
      obtain ⟨x, hx⟩ := hXn
      have hreach : ∀ y, (adj d).Reachable x y → y ∈ X := by
        rintro y ⟨w⟩
        induction w with
        | nil => exact hx
        | cons hab _ ih => exact ih (hcl _ hx _ (Finset.mem_univ _) (hlt _ _ hab))
      refine ⟨rep ((adj d).connectedComponentMk x), hreach _ ?_, Or.inl ?_⟩
      · exact (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)).symm
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hkR : k ≤ R.card := order_le (P t) q z hz1 k R.card hq c hc (by
    intro r hr0 hr1
    rw [P_eval]; exact hcr r hr0 hr1)
  refine ⟨k, hkR.trans ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le
  · intro hkp
    have hr : (P t).eval z = 0 := (Polynomial.rootMultiplicity_pos hPne).mp hkp
    have := hnorm T
    rw [← hz, hr, norm_zero, mul_zero] at this
    exact norm_eq_zero.mp this
  · -- compactness on the closed interval
    let g : ℝ → ℝ := fun x => ‖4 * Complex.I * ((1 + x * T : ℝ) : ℂ) /
      ((1 + Complex.I * x) ^ 2 * (1 + Complex.I * T) ^ 2)‖ ^ k * ‖q.eval (uu x ^ 2)‖
    have hfac : ∀ x : ℝ, x ≤ T → ‖(P t).eval (uu x ^ 2)‖ = (T - x) ^ k * g x := by
      intro x hx
      conv_lhs => rw [hq]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hz, uu_diff, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hx), mul_pow, mul_assoc]
    have hgc : Continuous g := by
      have a1 : Continuous fun x : ℝ => q.eval (uu x ^ 2) := q.continuous.comp (uu_cont.pow 2)
      have a2 : Continuous fun x : ℝ => 4 * Complex.I * ((1 + x * T : ℝ) : ℂ) /
          ((1 + Complex.I * x) ^ 2 * (1 + Complex.I * T) ^ 2) :=
        Continuous.div (by fun_prop) (by fun_prop)
          fun x => mul_ne_zero (pow_ne_zero 2 (den_ne x)) (pow_ne_zero 2 (den_ne T))
      exact (a2.norm.pow k).mul a1.norm
    have hgpos : ∀ x ∈ Set.Icc 0 T, 0 < g x := by
      intro x hx
      have hge : 0 ≤ g x := by positivity
      refine lt_of_le_of_ne hge (Ne.symm ?_)
      rcases hx.2.lt_or_eq with hxT | rfl
      · intro hg
        have h3 := hfac x hxT.le
        rw [hg, mul_zero] at h3
        rcases hx.1.lt_or_eq with hx0 | rfl
        · refine hZ x hx0 hxT (norm_eq_zero.mp ?_)
          rw [hnorm, h3, mul_zero]
        · have h4 := hnorm 0
          rw [h3, mul_zero, Real.arctan_zero, mul_zero] at h4
          have h5 : Z d K 0 = ((∑ σ : W → Bool, Real.exp (∑ e, K e * Sym2.lift
              ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩ (d e)) : ℝ) : ℂ) := by
            unfold Z; push_cast; simp
          have h6 := norm_eq_zero.mp h4
          rw [h5] at h6
          have h7 : 0 < ∑ σ : W → Bool, Real.exp (∑ e, K e * Sym2.lift
              ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩ (d e)) :=
            Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
          exact h7.ne' (Complex.ofReal_eq_zero.mp h6)
      · refine mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr ?_)) (norm_ne_zero_iff.mpr hqz)
        refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_)
          (mul_ne_zero (pow_ne_zero 2 (den_ne _)) (pow_ne_zero 2 (den_ne _)))
        exact Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
      hgc.continuousOn
    refine ⟨Real.exp (∑ e, K e) * g y, mul_pos (Real.exp_pos _) (hgpos y hy), ?_⟩
    intro x hx0 hxT
    rw [hnorm, hfac x hxT.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin ⟨hx0, hxT.le⟩) (pow_nonneg (sub_nonneg.mpr hxT.le) _)

end OMA.P_lee_yang_first_zero_covering_conjecture_R1_H2

theorem OMA.solution : OMA.R_lee_yang_first_zero_covering_conjecture_R1.H2 := by
  intro W D _ _ _ d K hK T hT hZ
  exact OMA.P_lee_yang_first_zero_covering_conjecture_R1_H2.final W D d K hK T hT hZ
