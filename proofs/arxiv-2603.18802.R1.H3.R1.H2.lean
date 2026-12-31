import OMAReductions.R_arxiv_2603_18802_R1_H3_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @Genovia35
-- Apache-2.0. The Shanks power basis and field identities are adapted from
-- arxiv-2603.18802.R1.H1 and the two parent reductions.

noncomputable section
open Classical Filter Topology MeasureTheory NumberField Module
open scoped NumberField nonZeroDivisors Pointwise
open OMA.S_arxiv_2603_18802

namespace ShanksLarge

section Estimates
open Finset Asymptotics

private lemma smallLog {t : ℝ} (ht : 0 < t) (a : ℝ) :
    2 * (Real.log t * a) ≤ t ^ a := by
  rw [Real.rpow_def_of_pos ht]
  have e := Real.add_one_le_exp (Real.log t * a - 1)
  have h := mul_le_mul_of_nonneg_left e (Real.exp_pos 1).le
  rw [← Real.exp_add, show 1 + (Real.log t * a - 1) = Real.log t * a by ring] at h
  by_cases hx : 0 ≤ Real.log t * a
  · exact (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le hx).trans (by linarith)
  · linarith [Real.exp_pos (Real.log t * a)]

variable {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)

private lemma blockBound (hc : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ min (n : ℝ) p := by
  have hb (j : ℕ) : ‖∑ k ∈ Icc 1 j, χ k‖ ≤ (j : ℝ) := by
    calc
      ‖∑ k ∈ Icc 1 j, χ k‖ ≤ ∑ k ∈ Icc 1 j, ‖χ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Icc 1 j, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one k
      _ = (j : ℝ) := by simp
  refine le_min (hb n) ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ p
    · exact (hb n).trans (by exact_mod_cast hn)
    have he (j : ℕ) : ∑ k ∈ Icc 1 j, χ k = ∑ k ∈ range j, χ (1 + (k : ZMod p)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
      simp
    have hz : ∑ k ∈ range p, χ (1 + (k : ZMod p)) = 0 := by
      rw [← MulChar.sum_eq_zero_of_ne_one hc]
      refine sum_bij (fun k _ => 1 + (k : ZMod p)) (by simp) ?_ ?_ (by simp)
      · intro i hi j hj hij
        simpa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
          using congrArg ZMod.val (add_left_cancel hij)
      · intro x _
        exact ⟨(x - 1).val, mem_range.mpr (ZMod.val_lt _), by simp⟩
    have hp := (Fact.out : p.Prime).pos
    have h := ih (n-p) (by omega)
    rw [he] at h ⊢
    conv_lhs => rw [show n = p + (n-p) by omega, sum_range_add, hz]
    simpa [Nat.cast_add, ZMod.natCast_self] using h

private def kernel (c : ℕ → ℂ) (s t : ℝ) : ℂ :=
  (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * ↑(t ^ (-(s+1)))

private lemma integralRep (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    {s : ℝ} (hs : 1 < s) (hsum : LSeriesSummable c s) :
    LSeries c s = (s : ℂ) * ∫ t in Set.Ioi (1 : ℝ), kernel c s t := by
  have ho : (fun n => ∑ k ∈ Icc 1 n, c k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le _ (fun n => (norm_sum_le _ _).trans ?_)
    exact (sum_le_sum fun i _ => hc i).trans (by simp [Nat.card_Icc])
  rw [LSeries_eq_mul_integral c zero_le_one (by simpa using hs) hsum ho]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [kernel, Complex.ofReal_cpow (show 0 ≤ t from le_trans zero_le_one (Set.mem_Ioi.mp ht).le)]

private lemma zetaBound {s : ℝ} (hs : 1 < s) :
    ‖riemannZeta s‖ ≤ s / (s - 1) := by
  have hs' : 1 < (s : ℂ).re := hs
  rw [← LSeries_one_eq_riemannZeta hs', integralRep 1 (by simp) hs
    (LSeriesSummable_one_iff.mpr hs'), norm_mul, Complex.norm_of_nonneg (by linarith : 0 ≤ s)]
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hi := integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    simp only [kernel, Pi.one_apply, sum_const, nsmul_eq_mul, mul_one, norm_mul,
      Complex.norm_natCast, Complex.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le ht'.le)
      (Real.rpow_nonneg ht'.le (-(s+1)))).trans (le_of_eq ?_)
    rw [mul_comm, ← Real.rpow_add_one ht'.ne' (-(s+1)), show -(s+1)+1 = -s by ring]
  · rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_one, Real.one_rpow]
    exact le_of_eq (by rw [show -s+1 = -(s-1) by ring, neg_div_neg_eq])

private lemma kernelDiff (hc : χ ≠ 1) {f : ℝ} (hf : (p : ℝ) ≤ f)
    {r s t : ℝ} (hr : 1 < r) (hrs : r ≤ s) (ht : 1 < t) :
    ‖kernel (fun n => χ n) r t - kernel (fun n => χ n) s t‖ ≤
      (8 * f ^ (1/8 : ℝ) * (s-r)) * t ^ (-17/16 : ℝ) := by
  have ht0 := zero_lt_one.trans ht
  have hf0 : 0 < f := lt_of_lt_of_le (by exact_mod_cast (Fact.out : p.Prime).pos) hf
  have hm : ‖∑ k ∈ Icc 1 ⌊t⌋₊, χ k‖ ≤ f ^ (1/8 : ℝ) * t ^ (7/8 : ℝ) := by
    refine (blockBound χ hc _).trans ?_
    rcases le_total f t with h|h
    · refine (min_le_right _ _).trans (hf.trans ?_)
      calc
        f = f ^ (1/8 : ℝ) * f ^ (7/8 : ℝ) := by rw [← Real.rpow_add hf0]; norm_num
        _ ≤ _ := by gcongr
    · refine (min_le_left _ _).trans ((Nat.floor_le ht0.le).trans ?_)
      calc
        t = t ^ (1/8 : ℝ) * t ^ (7/8 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
        _ ≤ _ := by gcongr
  have hd : t ^ (-(r+1)) - t ^ (-(s+1)) ≤
      t ^ (-2 : ℝ) * ((s-r) * (8 * t ^ (1/16 : ℝ))) := by
    have he := Real.add_one_le_exp (Real.log t * (-(s-r)))
    rw [← Real.rpow_def_of_pos ht0] at he
    calc
      _ = t ^ (-(r+1)) * (1 - t ^ (-(s-r))) := by
        rw [mul_sub, mul_one, ← Real.rpow_add ht0]; ring_nf
      _ ≤ t ^ (-(r+1)) * ((s-r) * Real.log t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ ≤ _ := by
        have hl : 0 ≤ Real.log t := Real.log_nonneg ht.le
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith [smallLog ht0 (1/16)]) (sub_nonneg.mpr hrs))
          (mul_nonneg (sub_nonneg.mpr hrs) hl) (by positivity)
  unfold kernel
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_of_nonneg
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)))]
  refine (mul_le_mul hm hd (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le ht.le
    (by linarith))) (by positivity)).trans (le_of_eq ?_)
  rw [show (-17/16 : ℝ) = 7/8 + (-2) + 1/16 by norm_num, Real.rpow_add ht0,
    Real.rpow_add ht0]; ring


private def B (s : ℝ) := χ.LFunction s / (s : ℂ)

private lemma Bkernel {s : ℝ} (hs : 1 < s) :
    B χ s = ∫ t in Set.Ioi (1 : ℝ), kernel (fun n => χ n) s t := by
  have hs' : 1 < (s : ℂ).re := hs
  rw [B, χ.LFunction_eq_LSeries hs', integralRep _ (fun n => χ.norm_le_one n) hs
    (χ.LSeriesSummable_of_one_lt_re hs'), mul_div_cancel_left₀ _ (by
      exact_mod_cast (zero_lt_one.trans hs).ne')]

private lemma Bint {s : ℝ} (hs : 1 < s) :
    IntegrableOn (kernel (fun n => χ n) s) (Set.Ioi (1 : ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [← Bkernel χ hs, B, χ.LFunction_eq_LSeries (show 1 < (s : ℂ).re from hs)]
  exact div_ne_zero (χ.LSeries_ne_zero_of_one_lt_re hs) (by exact_mod_cast (zero_lt_one.trans hs).ne')

private lemma Lip (hc : χ ≠ 1) {f : ℝ} (hf : (p : ℝ) ≤ f)
    {s : ℝ} (hs : 1 < s) :
    ‖B χ s‖ ≤ ‖χ.LFunction 1‖ + 128 * f ^ (1/8 : ℝ) * (s-1) := by
  have hB : ContinuousAt (B χ) 1 := by
    unfold B
    exact (((χ.differentiable_LFunction hc).continuous.comp
      Complex.continuous_ofReal).continuousAt).div Complex.continuous_ofReal.continuousAt
        (by simp)
  have hl : Tendsto (fun r : ℝ => ‖B χ r‖ + 128 * f ^ (1/8 : ℝ) * (s-r))
      (𝓝[>] 1) (𝓝 (‖χ.LFunction 1‖ + 128 * f ^ (1/8 : ℝ) * (s-1))) := by
    have hh : ContinuousAt (fun r : ℝ => ‖B χ r‖ + 128 * f ^ (1/8 : ℝ) * (s-r)) 1 :=
      hB.norm.add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    have hb : B χ 1 = χ.LFunction 1 := by simp [B]
    simpa only [hb] using (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
    with r hr hrs
  change 1 < r at hr
  change r < s at hrs
  have hd : ‖B χ r - B χ s‖ ≤ 128 * f ^ (1/8 : ℝ) * (s-r) := by
    rw [Bkernel χ hr, Bkernel χ hs, ← integral_sub (Bint χ hr) (Bint χ hs)]
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-17/16 : ℝ) < -1)
      zero_lt_one).const_mul (8 * f ^ (1/8 : ℝ) * (s-r))
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact kernelDiff χ hc hf hr hrs.le ht
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-17/16 : ℝ) < -1)
        zero_lt_one, Real.one_rpow]
      exact le_of_eq (by ring)
  linarith [norm_sub_norm_le (B χ s) (B χ r), norm_sub_rev (B χ r) (B χ s)]

private lemma explicitLower (hc : χ ≠ 1) {f : ℝ} (hf : (p : ℝ) ≤ f)
    (hprod : ∀ s : ℝ, 1 < s → 1 ≤ ‖riemannZeta s‖ * ‖χ.LFunction s‖ ^ 2) :
    1 / (5 * (128 * f ^ (1/8 : ℝ))) ≤ ‖χ.LFunction 1‖ := by
  let D := 128 * f ^ (1/8 : ℝ)
  have hf1 : 1 ≤ f := le_trans (by exact_mod_cast (Fact.out : p.Prime).one_le) hf
  have hD : 128 ≤ D := by
    unfold D
    nlinarith [Real.one_le_rpow hf1 (by norm_num : (0 : ℝ) ≤ 1/8)]
  have hd : 0 < D := by linarith
  let s := 1 + 1 / (4 * D^2)
  have hs : 1 < s := lt_add_of_pos_right _ (by positivity)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : s ≤ 101/100 := by
    unfold s
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 4 * D^2)]
    nlinarith
  by_contra! h
  have hb : ‖B χ s‖ ≤ 9 / (20 * D) := by
    refine (Lip χ hc hf hs).trans ?_
    change ‖χ.LFunction 1‖ + D * (s-1) ≤ _
    refine (add_le_add h.le (le_refl (D * (s-1)))).trans ?_
    change 1 / (5 * D) + D * (s-1) ≤ _
    exact le_of_eq (by unfold s; field_simp; ring)
  rw [B, norm_div, Complex.norm_of_nonneg hs0.le, div_le_iff₀ hs0] at hb
  have he := calc
    1 ≤ ‖riemannZeta s‖ * ‖χ.LFunction s‖ ^ 2 := hprod s hs
    _ ≤ (s / (s-1)) * (9 / (20*D) * s)^2 := by
      exact mul_le_mul (zetaBound hs) (pow_le_pow_left₀ (norm_nonneg _) hb 2)
        (sq_nonneg _) (div_nonneg hs0.le (by linarith))
    _ = 81/100 * s^3 := by
      rw [show s-1 = 1/(4*D^2) by dsimp [s]; ring]
      field_simp
      ring
    _ ≤ 81/100 * (101/100 : ℝ)^3 := by gcongr
  norm_num at he

end Estimates


section Ideals
open Ideal Finset Asymptotics

variable (K : Type) [Field K] [NumberField K]

private def wt (s : ℝ) (I : Ideal (𝓞 K)) := (absNorm I : ℝ) ^ (-s)

private lemma wpos (s : ℝ) (I : Ideal (𝓞 K)) : 0 ≤ wt K s I := by
  unfold wt; positivity

private lemma zetaSum {s : ℝ} (hs : 1 < s) :
    Summable (wt K s) ∧ ∑' I, wt K s I = ‖dedekindZeta K s‖ := by
  let c (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have ht : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, c k) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [c, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hsum : LSeriesSummable (fun n => (c n : ℂ)) s := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
      (fun n => by unfold c; positivity) zero_le_one hs
    exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K)
      (by simpa using ht)
  let F (n : ℕ) := {I : Ideal (𝓞 K) | absNorm I = n}
  let a (n : ℕ) := ∑' i : F n, wt K s i
  have he : (fun n => (a n : ℂ)) = LSeries.term (fun n => (c n : ℂ)) s := by
    funext n
    have : Finite (F n) := (finite_setOfPred_absNorm_eq n).to_subtype
    have ha : a n = c n * (n : ℝ) ^ (-s) := by
      let : Fintype (F n) := Fintype.ofFinite (F n)
      unfold a c
      rw [tsum_fintype, sum_congr rfl (g := fun _ => (n : ℝ)^(-s))
        (fun i _ => by rw [wt, show absNorm i.val = n from i.property])]
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rfl
    rw [ha, LSeries.term_def]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : -s ≠ 0)]
    · simp [hn, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.cpow_neg, div_eq_mul_inv]
  have ha : Summable a := by
    apply Complex.summable_ofReal.mp
    rw [he]
    exact hsum
  have hw : Summable (wt K s) := by
    refine (summable_partition (f := wt K s) (s := F) (wpos K s)
      (fun I => ⟨absNorm I, rfl, fun _ h => Eq.symm h⟩)).mpr ⟨fun n => ?_, ha⟩
    have : Finite (F n) := (finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  refine ⟨hw, ?_⟩
  have hf : HasSum a (∑' I, wt K s I) := hw.hasSum.tsum_fiberwise absNorm
  have hz : dedekindZeta K s = ((∑' I, wt K s I : ℝ) : ℂ) := by
    rw [← hf.tsum_eq, Complex.ofReal_tsum, he]
    simp [dedekindZeta, LSeries, c]
  rw [hz, Complex.norm_of_nonneg (tsum_nonneg (wpos K s))]

private def sieve (s : ℝ) (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) :=
  if ∀ P ∈ S, ¬ P ∣ I then wt K s I else 0

private lemma primeWt {s : ℝ} (hs : 1 < s) {P : Ideal (𝓞 K)} (hp : Prime P) :
    wt K s P < 1 := by
  have h0 : absNorm P ≠ 0 := mt absNorm_eq_zero_iff.mp hp.ne_zero
  have h1 : absNorm P ≠ 1 := mt absNorm_eq_one_iff.mp (isPrime_of_prime hp).ne_top
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < absNorm P by omega))
    (by linarith)

private lemma finiteEuler {s : ℝ} (hs : 1 < s) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ P ∈ S, Prime P) :
    ∏ P ∈ S, (1 - wt K s P)⁻¹ ≤ ‖dedekindZeta K s‖ := by
  have hsum (T : Finset (Ideal (𝓞 K))) : Summable (sieve K s T) := by
    refine (zetaSum K hs).1.of_nonneg_of_le (fun I => ?_) (fun I => ?_)
    all_goals unfold sieve; split <;> simp [wpos]
  have formula (T : Finset (Ideal (𝓞 K))) (hT : ∀ P ∈ T, Prime P) :
      (∑' I, sieve K s T I) = (∏ P ∈ T, (1 - wt K s P)) * ‖dedekindZeta K s‖ := by
    induction T using Finset.induction_on with
    | empty => simpa [sieve] using (zetaSum K hs).2
    | @insert P T hP ih =>
      have hp := hT P (mem_insert_self ..)
      have ht := fun Q hQ => hT Q (mem_insert_of_mem hQ)
      let d := fun I => sieve K s T I - sieve K s (insert P T) I
      have hi : Function.Injective (fun I => P * I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
      have hr : Function.support d ⊆ Set.range (fun I => P * I) := by
        intro I hI
        by_contra h
        have hn : ¬ P ∣ I := fun ⟨J,hJ⟩ => h ⟨J,hJ.symm⟩
        exact hI (by simp [d, sieve, hn])
      have hm (I : Ideal (𝓞 K)) : d (P * I) = wt K s P * sieve K s T I := by
        have ht' : (∀ Q ∈ T, ¬ Q ∣ P*I) ↔ ∀ Q ∈ T, ¬ Q ∣ I := by
          constructor
          · exact fun h Q hQ hI => h Q hQ (dvd_mul_of_dvd_right hI _)
          intro h Q hQ hd
          rcases (ht Q hQ).dvd_or_dvd hd with hd|hd
          · have he := ((isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le
              (isPrime_of_prime (ht Q hQ)).ne_top (Ideal.le_of_dvd hd)
            exact hP (he.symm ▸ hQ)
          · exact h Q hQ hd
        simp only [d, sieve, Finset.forall_mem_insert, dvd_mul_right, not_true_eq_false,
          false_and, if_false, sub_zero, ht']
        split
        · simp [wt, Real.mul_rpow]
        · simp
      have hz : (∑' I, sieve K s T I) - (∑' I, sieve K s (insert P T) I) =
          wt K s P * ∑' I, sieve K s T I := by
        rw [← (hsum T).tsum_sub (hsum _), ← hi.tsum_eq hr, ← tsum_mul_left]
        exact tsum_congr hm
      rw [prod_insert hP, mul_assoc, ← ih ht]
      linarith
  have h := (hsum S).le_tsum 1 (fun I _ => by unfold sieve; split <;> simp [wpos])
  have h1 : sieve K s S 1 = 1 := by
    have h : ∀ P ∈ S, ¬ P ∣ (1 : Ideal (𝓞 K)) :=
      fun P hP hd => (hS P hP).not_isUnit (isUnit_of_dvd_one hd)
    simp only [sieve, if_pos h, wt]
    simp
  rw [h1, formula S hS] at h
  rw [prod_inv_distrib, inv_le_iff_one_le_mul₀'
    (prod_pos fun P hP => sub_pos.mpr (primeWt K hs (hS P hP)))]
  exact h

end Ideals


open Ideal
private abbrev J (q : ℕ) : Ideal ℤ := Ideal.span {(q : ℤ)}

private lemma jmax {q : ℕ} (hq : q.Prime) : (J q).IsMaximal :=
  (Nat.prime_iff_prime_int.mp hq).isMaximal_span_singleton

private lemma jne {q : ℕ} (hq : q.Prime) : J q ≠ ⊥ := by
  simp [J, hq.ne_zero]

private lemma jinj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : J p = J q) : p = q := by
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  rw [← Int.natCast_dvd_natCast]
  exact Ideal.mem_span_singleton.mp (show (q : ℤ) ∈ J p by rw [h]; exact subset_span rfl)

section Euler
open scoped ComplexConjugate
open Finset

private def factorAt (z : ℂ) (u : ℝ) :=
  ‖(1 - (u : ℂ))⁻¹‖ * ‖(1 - z * u)⁻¹‖ ^ 2

private lemma inertFactor {z : ℂ} (hz : z^3 = 1) (hne : z ≠ 1)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    factorAt z u = (1-u^3)⁻¹ := by
  have hn : ‖z‖ = 1 := by
    have hh : ‖z‖^3 = 1^3 := by rw [← norm_pow, hz, norm_one, one_pow]
    exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (by decide : 3 ≠ 0)).mp hh
  have hc : conj z = z^2 := by
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    apply mul_left_cancel₀ hz0
    calc
      z * conj z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
        norm_num
      _ = z^3 := hz.symm
      _ = z * z^2 := by ring
  have he : z^2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by linear_combination hz)).resolve_left
    exact sub_ne_zero.mpr hne
  have hmul : (1 - (u : ℂ)) * ((1 - z*u) * conj (1 - z*u)) = ↑(1-u^3 : ℝ) := by
    simp only [map_sub, map_mul, map_one, Complex.conj_ofReal, hc, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    linear_combination ((u : ℂ)^2 - (u : ℂ)^3) * hz + ((u : ℂ)^2 - u) * he
  have h3 : u^3 < 1 := pow_lt_one₀ hu.le hu' (by decide)
  unfold factorAt
  rw [norm_inv, norm_inv, inv_pow, ← mul_inv, ← Complex.normSq_eq_norm_sq]
  have h := congrArg (fun x : ℂ => ‖x‖) hmul
  rw [norm_mul, Complex.mul_conj, Complex.norm_of_nonneg (Complex.normSq_nonneg _),
    Complex.norm_of_nonneg (by linarith : 0 ≤ 1-u^3)] at h
  rw [h]

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

private def above (q : Nat.Primes) : Finset (Ideal (𝓞 K)) := by
  have : (J q.val).IsMaximal := jmax q.property
  exact (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (J q.val)).toFinset

omit [IsGalois ℚ K] in
private lemma memAbove (q : Nat.Primes) (P : Ideal (𝓞 K)) :
    P ∈ above K q ↔ P ∈ primesOver (J q.val) (𝓞 K) := by
  simp [above]

omit [IsGalois ℚ K] in
private lemma aboveCard (q : Nat.Primes) :
    (above K q).card = (primesOver (J q.val) (𝓞 K)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext P
  exact memAbove K q P

omit [IsGalois ℚ K] in
private lemma disjointAbove (T : Finset Nat.Primes) :
    (T : Set Nat.Primes).PairwiseDisjoint (above K) := by
  intro p _ q _ h
  apply Finset.disjoint_left.mpr
  intro P hp hq
  have := ((memAbove K p P).mp hp).2
  have := ((memAbove K q P).mp hq).2
  exact h (Subtype.ext (jinj p.property q.property
    ((over_def P (J p.val)).trans (over_def P (J q.val)).symm)))

private lemma ramified {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discr K) :
    (J p).ramificationIdxIn (𝓞 K) ≠ 1 := by
  intro h
  apply (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mpr _ hd
  intro P hP hL
  have := jmax hp
  rw [← ramificationIdx_eq_one_iff,
    ← ramificationIdxIn_eq_ramificationIdx (J p) P Gal(K/ℚ)]
  exact h

variable {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)

private lemma localBounds (rank : finrank ℚ K = 3) (hd : (p : ℤ) ∣ discr K)
    (hc : χ^3 = 1)
    (split : ∀ q : ℕ, q.Prime → q ≠ p → χ q = 1 →
      (primesOver (J q) (𝓞 K)).ncard = 3)
    {s : ℝ} (hs : 1 < s) (q : Nat.Primes) :
    1 ≤ factorAt (χ q.val) ((q.val : ℝ)^(-s)) ∧
    factorAt (χ q.val) ((q.val : ℝ)^(-s)) ≤ ∏ P ∈ above K q, (1-wt K s P)⁻¹ := by
  have := jmax q.property
  let g := (above K q).card
  let e := (J q.val).ramificationIdxIn (𝓞 K)
  let b := (J q.val).inertiaDegIn (𝓞 K)
  have eq : g * (e*b) = 3 := by
    unfold g e b
    rw [aboveCard, ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(K/ℚ),
      IsGalois.card_aut_eq_finrank, rank]
  let u := (q.val : ℝ)^(-s)
  have h0 : 0 < u := Real.rpow_pos_of_pos (by exact_mod_cast q.property.pos) _
  have h1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast q.property.one_lt) (by linarith)
  have hprod : (∏ P ∈ above K q, (1-wt K s P)⁻¹) = ((1-u^b)⁻¹)^g := by
    have hw (P : Ideal (𝓞 K)) (hP : P ∈ above K q) : wt K s P = u^b := by
      obtain ⟨hp,hl⟩ := (memAbove K q P).mp hP
      have hn : absNorm P = q.val ^ b := by
        unfold b
        rw [inertiaDegIn_eq_inertiaDeg (J q.val) P Gal(K/ℚ), pow_inertiaDeg q.val P]
      unfold wt u
      rw [hn, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm (b : ℝ)]
    calc
      _ = ∏ _P ∈ above K q, (1-u^b)⁻¹ := prod_congr rfl (fun P hP => by rw [hw P hP])
      _ = _ := prod_const _
  rw [hprod]
  change 1 ≤ factorAt (χ q.val) u ∧ factorAt (χ q.val) u ≤ _
  have he : (g = 3 ∧ e = 1 ∧ b = 1) ∨ (g = 1 ∧ e = 3 ∧ b = 1) ∨
      (g = 1 ∧ e = 1 ∧ b = 3) := by
    have hb : b ∣ 3 := eq ▸ dvd_mul_of_dvd_right (dvd_mul_left ..) _
    have hg : g ∣ 3 := ⟨_, eq.symm⟩
    have hv : e ∣ 3 := eq ▸ dvd_mul_of_dvd_right (dvd_mul_right ..) _
    have h3 : Nat.Prime 3 := by decide
    have h₁ := (Nat.dvd_prime h3).mp hb
    have h₂ := (Nat.dvd_prime h3).mp hg
    have h₃ := (Nat.dvd_prime h3).mp hv
    rcases h₁ with hb | hb
    · rcases h₂ with hg | hg
      · rcases h₃ with he | he
        · exact absurd eq (by norm_num [hb, hg, he])
        · exact Or.inr (Or.inl ⟨hg, he, hb⟩)
      · rcases h₃ with he | he
        · exact Or.inl ⟨hg, he, hb⟩
        · exact absurd eq (by norm_num [hb, hg, he])
    · rcases h₂ with hg | hg
      · rcases h₃ with he | he
        · exact Or.inr (Or.inr ⟨hg, he, hb⟩)
        · exact absurd eq (by norm_num [hb, hg, he])
      · rcases h₃ with he | he
        · exact absurd eq (by norm_num [hb, hg, he])
        · exact absurd eq (by norm_num [hb, hg, he])
  have hu : 1 ≤ (1-u)⁻¹ := (one_le_inv₀ (by linarith : 0 < 1-u)).mpr (by linarith)
  have hnorm : ‖(1 - (u : ℂ))⁻¹‖ = (1-u)⁻¹ := by
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (by linarith : 0 ≤ 1-u)]
  by_cases hqp : q.val = p
  · have hn : e ≠ 1 := by unfold e; rw [hqp]; exact ramified K Fact.out hd
    have hχ : χ q.val = 0 := by rw [hqp, ZMod.natCast_self, MulChar.map_zero]
    have hg : g = 1 := by omega
    have hb : b = 1 := by omega
    simp [factorAt, hχ, hnorm, hg, hb, hu]
  by_cases hq : χ q.val = 1
  · have hg : g = 3 := (aboveCard K q).trans (split _ q.property hqp hq)
    have hb : b = 1 := by omega
    unfold factorAt
    rw [hq, one_mul, hnorm, hg, hb, pow_one, ← pow_succ']
    exact ⟨one_le_pow₀ hu, le_rfl⟩
  have hz : χ q.val ^ 3 = 1 := by
    rw [← MulChar.pow_apply' _ (by decide : 3 ≠ 0), hc]
    exact MulChar.one_apply (ZMod.unitOfCoprime q.val
      ((Nat.coprime_primes q.property Fact.out).mpr hqp)).isUnit
  rw [inertFactor hz hq h0 h1]
  have h3 := pow_lt_one₀ h0.le h1 (by decide : 3 ≠ 0)
  have hv : (1-u^3)⁻¹ ≤ (1-u)⁻¹ := by
    apply (inv_le_inv₀ (by linarith) (by linarith)).mpr
    have := pow_le_of_le_one h0.le h1.le (by decide : (3 : ℕ) ≠ 0)
    linarith
  refine ⟨(one_le_inv₀ (by linarith : 0 < 1-u^3)).mpr (by linarith [pow_nonneg h0.le 3]), ?_⟩
  rcases he with ⟨hg,_,hb⟩|⟨hg,_,hb⟩|⟨hg,_,hb⟩
  · rw [hg,hb,pow_one]
    exact hv.trans (le_self_pow₀ hu (by decide))
  · simpa [hg,hb] using hv
  · simp [hg,hb]


private lemma compareSeries (rank : finrank ℚ K = 3) (hd : (p : ℤ) ∣ discr K)
    (hc : χ^3 = 1)
    (split : ∀ q : ℕ, q.Prime → q ≠ p → χ q = 1 →
      (primesOver (J q) (𝓞 K)).ncard = 3)
    (s : ℝ) (hs : 1 < s) :
    1 ≤ ‖riemannZeta s‖ * ‖χ.LFunction s‖^2 ∧
    ‖riemannZeta s‖ * ‖χ.LFunction s‖^2 ≤ ‖dedekindZeta K s‖ := by
  have hs' : 1 < (s : ℂ).re := hs
  let F (q : Nat.Primes) := factorAt (χ q.val) ((q.val : ℝ)^(-s))
  have ht : HasProd F (‖riemannZeta s‖ * ‖χ.LFunction s‖^2) := by
    have hl := (χ.LSeries_eulerProduct_hasProd hs').norm
    rw [χ.LFunction_eq_LSeries hs']
    simpa only [F, factorAt, sq, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_neg, Complex.ofReal_natCast, Pi.mul_apply] using
      (riemannZeta_eulerProduct_hasProd hs').norm.mul (hl.mul hl)
  have hloc := localBounds K χ rank hd hc split hs
  change Tendsto (fun S : Finset Nat.Primes => ∏ q ∈ S, F q) atTop _ at ht
  refine ⟨ge_of_tendsto ht (.of_forall fun S => Finset.one_le_prod (fun q _ => (hloc q).1)),
    le_of_tendsto ht (.of_forall fun S => ?_)⟩
  calc
    _ ≤ ∏ q ∈ S, ∏ P ∈ above K q, (1-wt K s P)⁻¹ :=
      prod_le_prod (fun q _ => zero_le_one.trans (hloc q).1) (fun q _ => (hloc q).2)
    _ ≤ _ := by
      rw [← prod_biUnion (disjointAbove K S)]
      apply finiteEuler K hs
      intro P hP
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp hP
      exact prime_of_mem_primesOver (jne q.property) ((memAbove K q P).mp hq)

private lemma residueBound (rank : finrank ℚ K = 3) (hd : (p : ℤ) ∣ discr K)
    (hc : χ^3 = 1) (hne : χ ≠ 1)
    (split : ∀ q : ℕ, q.Prime → q ≠ p → χ q = 1 →
      (primesOver (J q) (𝓞 K)).ncard = 3)
    {f : ℝ} (hf : (p : ℝ) ≤ f) :
    (1 / (5 * (128 * f ^ (1/8 : ℝ))))^2 ≤ dedekindZeta_residue K := by
  have h := compareSeries K χ rank hd hc split
  have hL := explicitLower χ hne hf (fun s hs => (h s hs).1)
  have hf0 : 0 < f := lt_of_lt_of_le (by exact_mod_cast (Fact.out : p.Prime).pos) hf
  refine (pow_le_pow_left₀ (by positivity) hL 2).trans ?_
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro he
      have hs' : (1 : ℝ) < s := Set.mem_Ioi.mp hs
      have hs1 : s = 1 := Complex.ofReal_injective (by simpa using he)
      rw [hs1] at hs'
      exact lt_irrefl 1 hs'
  have hl := (χ.differentiable_LFunction hne).continuous.continuousAt.tendsto.comp
    (ht.mono_right nhdsWithin_le_nhds)
  have hz := (riemannZeta_residue_one.comp ht).norm.mul (hl.norm.pow 2)
  have hk := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  rw [norm_one, one_mul] at hz
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos K).le] at hk
  refine le_of_tendsto_of_tendsto hz hk ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs).2 (norm_nonneg _)

end Euler


section Model
open Polynomial
private noncomputable def cub {R : Type*} [CommRing R] (m : R) : R[X] :=
  (⟨1, -m, -(m+3), -1⟩ : Cubic R).toPoly

private theorem cub_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : R) :
    (cub m).map φ = cub (φ m) := by simp [cub, Cubic.toPoly, map_ofNat]

private theorem eq_cub (m : ℤ) : shanksPoly m = cub (m : ℚ) := by
  simp [cub, Cubic.toPoly, shanksPoly, sub_eq_add_neg]
  ring

private theorem irr (m : ℤ) : Irreducible (shanksPoly m) := by
  have hm : (cub m).Monic := Cubic.monic_of_a_eq_one' ..
  rw [eq_cub, ← show (cub m).map (algebraMap ℤ ℚ) = cub (m : ℚ) from cub_map _ _]
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  rw [cub_map]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (cub ((Int.castRingHom (ZMod 2)) m)).natDegree = 3 from
        Cubic.natDegree_of_a_ne_zero' one_ne_zero]
    decide
  · generalize (Int.castRingHom (ZMod 2)) m = t
    intro x
    simp only [Polynomial.IsRoot, cub, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    revert x t
    decide

private theorem mapped (parameter : ℤ) (field : Type*) [Field field] [Algebra ℚ field] :
    (shanksPoly parameter).map (algebraMap ℚ field) =
      X ^ 3 - C (parameter : field) * X ^ 2 - C ((parameter : field) + 3) * X - 1 := by
  simp [shanksPoly]

private theorem has_root (parameter : ℤ) : ∃ root : L parameter,
    root ^ 3 - (parameter : L parameter) * root ^ 2 - ((parameter : L parameter) + 3) * root - 1 = 0 := by
  have degreeThree : (shanksPoly parameter).natDegree = 3 := by
    have form : shanksPoly parameter = (⟨1, -(parameter : ℚ), -((parameter : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
      simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
    rw [form]
    exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)
  have nonconstant : ((shanksPoly parameter).map (algebraMap ℚ (L parameter))).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ (L parameter)).injective, degreeThree]
    decide
  obtain ⟨root, found⟩ := (SplittingField.splits (shanksPoly parameter)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne nonconstant)
  rw [mapped] at found
  exact ⟨root, by simpa only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using found⟩

private theorem splits_from_root {field : Type*} [Field field] [Algebra ℚ field]
    (parameter : ℤ) (root : field)
    (relation : root ^ 3 - (parameter : field) * root ^ 2 - ((parameter : field) + 3) * root - 1 = 0) :
    ((shanksPoly parameter).map (algebraMap ℚ field)).Splits := by
  let next := -root ^ 2 + (parameter : field) * root + (parameter : field) + 2
  let last := root ^ 2 - ((parameter : field) + 1) * root - 2
  have trace : root + next + last = (parameter : field) := by dsimp [next, last]; ring
  have pairs : root * next + root * last + next * last = -((parameter : field) + 3) := by
    dsimp [next, last]; linear_combination ((parameter : field) + 1 - root) * relation
  have prod : root * next * last = 1 := by
    dsimp [next, last]; linear_combination (root * ((parameter : field) + 1 - root) + 1) * relation
  have factors : (shanksPoly parameter).map (algebraMap ℚ field) =
      (X - C root) * (X - C next) * (X - C last) := by
    calc
      _ = X ^ 3 - C (root + next + last) * X ^ 2 +
          C (root * next + root * last + next * last) * X - C (root * next * last) := by
            rw [trace, pairs, prod, mapped]; simp [sub_eq_add_neg]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [factors]
  exact ((Splits.X_sub_C root).mul (Splits.X_sub_C next)).mul (Splits.X_sub_C last)

private theorem model (m : ℤ) : finrank ℚ (L m) = 3 ∧ ∃ x : L m,
    x ^ 3 - (m : L m) * x ^ 2 - ((m : L m) + 3) * x - 1 = 0 ∧
    ∀ t : ℝ, t^3 - m*t^2 - ((m : ℝ)+3)*t - 1 = 0 →
      ∃ σ : L m →+* ℝ, σ x = t := by
  let f := shanksPoly m
  have : Polynomial.IsSplittingField ℚ (L m) f :=
    Polynomial.IsSplittingField.splittingField (shanksPoly m)
  have hi : Fact (Irreducible f) := ⟨irr m⟩
  have hd : f.natDegree = 3 := by
    change (shanksPoly m).natDegree = 3
    rw [eq_cub]
    exact Cubic.natDegree_of_a_ne_zero' one_ne_zero
  obtain ⟨x, hx⟩ := has_root m
  have hx' : aeval x f = 0 := by simpa [f, shanksPoly] using hx
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) x (by simpa [aeval_def] using hx')
  let r := AdjoinRoot.root f
  have hr : aeval r f = 0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  have hr' : r ^ 3 - (m : AdjoinRoot f) * r ^ 2 - ((m : AdjoinRoot f) + 3) * r - 1 = 0 := by
    change aeval r (shanksPoly m) = 0 at hr
    simp only [shanksPoly, map_sub, map_mul, map_pow, aeval_X, map_one, map_add, map_intCast, map_ofNat] at hr
    exact hr
  let ψ : L m →ₐ[ℚ] AdjoinRoot f :=
    Polynomial.IsSplittingField.lift (L := L m) f (splits_from_root m r hr')
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := (φ.comp ψ).toLinearMap)
      (φ.comp ψ).injective y
    exact ⟨ψ z, hz⟩
  let e := AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩
  let pb := AdjoinRoot.powerBasis (irr m).ne_zero
  refine ⟨?_, x, hx, ?_⟩
  · rw [finrank_eq_card_basis (pb.basis.map e.toLinearEquiv), Fintype.card_fin]
    exact hd
  intro t ht
  have he : aeval t f = 0 := by simpa [f, shanksPoly] using ht
  let ψt := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℝ) t (by simpa [aeval_def] using he)
  have hroot : e (AdjoinRoot.root f) = x := by
    dsimp [e]
    exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ (L m)) x
      (by simpa [aeval_def] using hx')
  refine ⟨(ψt.comp e.symm.toAlgHom).toRingHom, ?_⟩
  change ψt (e.symm x) = t
  rw [← hroot, e.symm_apply_apply]
  exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ ℝ) t
    (by simpa [aeval_def] using he)

private lemma unitsPair (m : ℤ) (x : L m)
    (hx : x^3 - (m : L m)*x^2 - ((m : L m)+3)*x - 1 = 0) :
    ∃ u v : (𝓞 (L m))ˣ, (u : L m) = x ∧ (v : L m) = x + 1 := by
  have hi : IsIntegral ℤ x := by
    refine ⟨cub m, Cubic.monic_of_a_eq_one' .., ?_⟩
    have hcub : cub m = X^3 - C m * X^2 - C (m + 3) * X - 1 := by
      simp [cub, Cubic.toPoly, sub_eq_add_neg]
      ring
    rw [hcub]
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_one, eval₂_X, eval₂_C]
    have h1 : (algebraMap ℤ (L m)) m = (m : L m) :=
      map_intCast (algebraMap ℤ (L m)) m
    have h2 : (algebraMap ℤ (L m)) (m + 3) = ((m : L m) + 3) := by
      rw [map_add, h1]
      norm_num
    rw [h1, h2]
    exact hx
  let z : 𝓞 (L m) := ⟨x,hi⟩
  have h : z^3 - (m : 𝓞 (L m))*z^2 - ((m : 𝓞 (L m))+3)*z - 1 = 0 := by
    apply RingOfIntegers.coe_injective
    simp only [map_sub, map_mul, map_one, map_zero, z]
    exact hx
  have hu : z * (z^2 - m*z - ((m : 𝓞 (L m))+3)) = 1 := by linear_combination h
  have hv : (z+1)*(-z^2 + ((m : 𝓞 (L m))+1)*z + 2) = 1 := by linear_combination -h
  exact ⟨⟨_,_,hu,(mul_comm ..).trans hu⟩, ⟨_,_,hv,(mul_comm ..).trans hv⟩, rfl, rfl⟩

end Model

section Reg
open NumberField.Units InfinitePlace

private lemma boundDet {K : Type} [Field K] [NumberField K] (hr : finrank ℚ K = 3)
    (u v : (𝓞 K)ˣ) (a b c : InfinitePlace K) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hyx : y < x)
    (hau : Real.log (a (u : K)) = x) (hav : Real.log (a (v : K)) = x+y)
    (hbu : Real.log (b (u : K)) = y) (hbv : Real.log (b (v : K)) = -x)
    (hcu : Real.log (c (u : K)) = -(x+y)) :
    nrComplexPlaces K = 0 ∧ regulator K ≤ (x+y)^2 := by
  have hab : a ≠ b := fun h => by subst b; linarith
  have hac : a ≠ c := fun h => by subst c; linarith
  have hbc : b ≠ c := fun h => by subst c; linarith
  let w : Fin 2 → {w : InfinitePlace K // w ≠ c} := ![⟨a,hac⟩,⟨b,hbc⟩]
  have hin : Function.Injective w := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [w, hab, Ne.symm hab]
  have hc : Fintype.card {w : InfinitePlace K // w ≠ c} =
      Fintype.card (InfinitePlace K) - 1 := by
    rw [Fintype.card_subtype_compl (fun w => w = c), Fintype.card_subtype_eq]
  have hle := Fintype.card_le_of_injective w hin
  rw [Fintype.card_fin, hc] at hle
  have he := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have he' := card_add_two_mul_card_eq_rank K
  have hn : nrComplexPlaces K = 0 := by omega
  have : IsTotallyReal K := nrComplexPlaces_eq_zero_iff.mp hn
  have h2 : NumberField.Units.rank K = 2 := by unfold NumberField.Units.rank; omega
  let j := finCongr h2
  let e := Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr
    ⟨hin, by rw [Fintype.card_fin, hc]; omega⟩)
  let U : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ := fun i => ![u,v] (j i)
  have hdet : regOfFamily U = x^2+x*y+y^2 := by
    rw [regOfFamily_eq_det U c (e.symm.trans j.symm), ← Matrix.det_reindex_self e.symm,
      Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_apply_apply, U, Equiv.apply_symm_apply,
      IsTotallyReal.mult_eq, Nat.cast_one, one_mul]
    change |Real.log (a (u : K)) * Real.log (b (v : K)) -
      Real.log (b (u : K)) * Real.log (a (v : K))| = _
    rw [hau,hbv,hbu,hav, abs_of_neg (show x * -x - y * (x+y) < 0 by nlinarith)]
    ring
  have hpos : 0 < regOfFamily U / regulator K := by
    rw [hdet]; exact div_pos (by positivity) (regulator_pos K)
  have hge : 1 ≤ regOfFamily U / regulator K := by
    rw [regOfFamily_div_regulator] at hpos ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
  rw [one_le_div (regulator_pos K), hdet] at hge
  exact ⟨hn, by nlinarith⟩

private lemma realRoot (m : ℤ) (hm : 10000000 < m) :
    ∃ r : ℝ, 2 < r ∧ r+1 ≤ 2*m ∧ r^3 - m*r^2 - ((m : ℝ)+3)*r - 1 = 0 := by
  let F (r : ℝ) := r^3 - m*r^2 - ((m : ℝ)+3)*r - 1
  have h : (10000000 : ℝ) < m := by exact_mod_cast hm
  have ha : F (m+1) ≤ 0 := by unfold F; linarith
  have hb : 0 ≤ F (m+2) := by unfold F; nlinarith
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := intermediate_value_Icc (show (m : ℝ)+1 ≤ m+2 by linarith)
    (show Continuous F by unfold F; fun_prop).continuousOn (show (0 : ℝ) ∈ _ from ⟨ha,hb⟩)
  exact ⟨r, by linarith, by linarith, he⟩

private def placeOf {K : Type} [Field K] (σ : K →+* ℝ) :=
  InfinitePlace.mk (Complex.ofRealHom.comp σ)

private lemma placeEval {K : Type} [Field K] (σ : K →+* ℝ) (a : K) :
    placeOf σ a = |σ a| := by
  change ‖(σ a : ℂ)‖ = _
  simp

private lemma regBound (m : ℤ) (hm : 10000000 < m) :
    finrank ℚ (L m) = 3 ∧ nrComplexPlaces (L m) = 0 ∧
    regulator (L m) ≤ 16 * (2 * (m : ℝ)) ^ (1/4 : ℝ) := by
  obtain ⟨hd,x,hx,hemb⟩ := model m
  obtain ⟨u,v,hu,hv⟩ := unitsPair m x hx
  obtain ⟨r,hr,hr',he⟩ := realRoot m hm
  have h0 : 0 < r := by linarith
  have h1 : 0 < r+1 := by linarith
  obtain ⟨a,ha⟩ := hemb r he
  obtain ⟨b,hb⟩ := hemb (-(r+1)/r) (by field_simp; linear_combination he)
  obtain ⟨c,hc⟩ := hemb (-1/(r+1)) (by field_simp; linear_combination -he)
  have hx' := Real.log_pos (show 1 < r by linarith)
  have hy := Real.log_pos (show 1 < (r+1)/r by rw [lt_div_iff₀ h0]; linarith)
  have hyx : Real.log ((r+1)/r) < Real.log r :=
    Real.log_lt_log (by positivity) ((div_lt_iff₀ h0).mpr (by nlinarith))
  have hxy : Real.log r + Real.log ((r+1)/r) = Real.log (r+1) := by
    rw [Real.log_div h1.ne' h0.ne']; ring
  have hdet := boundDet hd u v (placeOf a) (placeOf b) (placeOf c)
    _ _ hx' hy hyx
    (by rw [placeEval,hu,ha,abs_of_pos h0])
    (by rw [placeEval,hv,map_add,map_one,ha,abs_of_pos h1,hxy])
    (by rw [placeEval,hu,hb,neg_div,abs_neg,abs_of_pos (by positivity)])
    (by rw [placeEval,hv,map_add,map_one,hb,show -(r+1)/r+1 = -(r⁻¹) by field_simp; ring,
        abs_neg,abs_of_pos (by positivity),Real.log_inv])
    (by rw [placeEval,hu,hc,neg_div,one_div,abs_neg,abs_of_pos (by positivity),Real.log_inv,hxy])
  have hm' : 0 < 2 * (m : ℝ) := by linarith
  have hl : Real.log r + Real.log ((r+1)/r) ≤ 4 * (2*(m : ℝ)) ^ (1/8 : ℝ) := by
    rw [hxy]
    linarith [Real.log_le_log h1 hr', smallLog hm' (1/8)]
  refine ⟨hd,hdet.1,hdet.2.trans ((pow_le_pow_left₀ (by positivity) hl 2).trans ?_)⟩
  rw [mul_pow, ← Real.rpow_mul_natCast hm'.le]
  norm_num

end Reg


section Tame
variable {A G : Type} [CommRing A] [IsDedekindDomain A] [Group G]
  [MulSemiringAction G A] {P : Ideal A} [P.IsPrime]

omit [IsDedekindDomain A] [P.IsPrime] in
private lemma stablePow (g : G) (hg : g ∈ P.inertia G) (i : ℕ)
    {z : A} (hz : z ∈ P^i) : g • z ∈ P^i := by
  have he : g • P = P := inertia_le_stabilizer P hg
  simpa only [smul_pow', he] using smul_mem_pointwise_smul g z (P^i) hz

private lemma higher (hP : P ≠ ⊥) (g : G) (hg : g ∈ P.inertia G)
    (x : A) (hx : x ∈ P) (hx2 : x ∉ P^2) (hgx : g • x - x ∈ P^2)
    (i : ℕ) (y : A) (hy : y ∈ P^i) : g • y - y ∈ P^(i+1) := by
  have h1 (z : A) (hz : z ∈ P) : g • z - z ∈ P^2 := by
    obtain ⟨d,e,he,rfl⟩ := Ideal.exists_mul_add_mem_pow_succ hP (i := 1) x z
      (by simpa) hx2 (by simpa)
    rw [smul_add, smul_mul', show g • x * g • d + g • e - (x*d + e) =
      (g • x - x) * (g • d) + x * (g • d - d) + (g • e - e) by ring]
    apply Ideal.add_mem
    · apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ hgx
      · rw [sq]
        exact Ideal.mul_mem_mul hx (show g • d - d ∈ P from hg d)
    · exact Ideal.sub_mem _ (stablePow g hg 2 he) he
  induction i generalizing y with
  | zero => simpa using (show g • y - y ∈ P from hg y)
  | succ i ih =>
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [smul_mul', show g • a * g • b - a*b =
        (g • a - a) * b + g • a * (g • b - b) by ring]
      apply Ideal.add_mem
      · rw [pow_succ]; exact Ideal.mul_mem_mul (ih a ha) hb
      · rw [show i+1+1 = i+2 by omega, pow_add]
        exact Ideal.mul_mem_mul (stablePow g hg i ha) (h1 b hb)
    · intro a b ha hb
      rw [smul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

private lemma tameTrivial [Finite G] [FaithfulSMul G A]
    (hP : P ≠ ⊥) (ht : (Nat.card G : A) ∉ P) (g : G) (hg : g ∈ P.inertia G)
    (x : A) (hx : x ∈ P) (hx2 : x ∉ P^2) (hgx : g • x - x ∈ P^2) : g = 1 := by
  apply eq_of_smul_eq_smul (α := A)
  intro y
  rw [one_smul, ← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isDomain P (Ideal.IsPrime.ne_top (I := P) inferInstance)]
  apply (Submodule.mem_iInf _).mpr
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    let d := g • y - y
    have h (k : ℕ) : g^k • y - y - d * (k : A) ∈ P^(i+1) := by
      induction k with
      | zero => simp
      | succ k hk =>
        have ha : g^k • y - y ∈ P^i := by
          have hle : P^(i+1) ≤ P^i := Ideal.pow_le_pow_right (by omega)
          have hsum := Ideal.add_mem (P^i) (hle hk)
            (Ideal.mul_mem_right (k : A) (P^i) ih)
          convert hsum using 1
          dsimp [d]
          ring
        have hh := higher hP g hg x hx hx2 hgx i _ ha
        rw [smul_sub] at hh
        have hpow : g ^ (k + 1) • y = g • (g ^ k • y) := by
          rw [pow_succ', mul_smul]
        rw [hpow, Nat.cast_succ]
        convert Ideal.add_mem (P^(i+1)) hh hk using 1
        dsimp [d]
        ring
    by_contra hn
    apply ht
    apply Ideal.mem_prime_of_mul_mem_pow hP hn
    have hh := h (Nat.card G)
    rw [pow_card_eq_one', one_smul, sub_self, zero_sub] at hh
    exact neg_mem_iff.mp hh

private lemma tameCard [Finite G] [FaithfulSMul G A] [Finite (A ⧸ P)]
    (hP : P ≠ ⊥) (ht : (Nat.card G : A) ∉ P) (hi : ∀ g : G, g ∈ P.inertia G) :
    Nat.card G ≤ Nat.card (A ⧸ P) := by
  obtain ⟨x,hx,hx2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP
    (Ideal.IsPrime.ne_top inferInstance) 1
  have ha (g : G) := Ideal.exists_mul_add_mem_pow_succ hP x (g • x) hx hx2
    (stablePow g (hi g) 1 hx)
  choose d e he hd using ha
  apply Nat.card_le_card_of_injective (fun g => Ideal.Quotient.mk P (d g))
  intro g h hgh
  have hh : g • x - h • x ∈ P^2 := by
    rw [← hd g, ← hd h]
    exact Ideal.mul_add_mem_pow_succ_inj P x _ _ _ _ hx (he g) (he h)
      (Ideal.Quotient.eq.mp hgh)
  have hm := stablePow h⁻¹ (hi h⁻¹) 2 hh
  rw [smul_sub, inv_smul_smul, ← mul_smul] at hm
  exact (inv_mul_eq_one.mp (tameTrivial hP ht _ (hi _) x (by simpa using hx) hx2 hm)).symm

end Tame


section Total
open scoped IsMulCommutative
variable (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E] {p : ℕ}

private lemma inertiaTop (hp : p.Prime)
    (hu : ∀ q : ℕ, q.Prime → q ≠ p → (J q).ramificationIdxIn (𝓞 E) = 1)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (J p)] :
    P.inertia Gal(E/ℚ) = ⊤ := by
  let H := P.inertia Gal(E/ℚ)
  let F : IntermediateField ℚ E := FixedPoints.intermediateField H
  have : Subgroup.Normal H := inferInstance
  have : IsGalois ℚ F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  have : IsGaloisGroup H F E := IsGaloisGroup.subgroup Gal(E/ℚ) ℚ E H
  have : IsGaloisGroup H (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 E) F E
  have := jmax hp
  let Q := P.under (𝓞 F)
  have : Q.IsPrime := Ideal.IsPrime.under (𝓞 F) P
  have : Q.LiesOver (J p) := Ideal.LiesOver.tower_bot P Q (J p)
  have : P.LiesOver Q := ⟨rfl⟩
  have hrel : Q.ramificationIdxIn (𝓞 E) = (J p).ramificationIdxIn (𝓞 E) := by
    rw [← card_inertia_eq_ramificationIdxIn (G := H) Q P,
        ← card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) (J p) P]
    have ha : P.inertia H = ⊤ := top_unique (fun σ _ => σ.property)
    rw [ha, Subgroup.card_top]
  have htor := Ideal.ramificationIdxIn_mul_ramificationIdxIn
    (p := J p) (P := Q) (G := Gal(F/ℚ)) (C := 𝓞 E)
    (GAC := Gal(E/ℚ)) (GBC := H)
  rw [hrel] at htor
  have he : (J p).ramificationIdxIn (𝓞 F) = 1 := by
    apply mul_right_cancel₀ (ramificationIdxIn_ne_zero Gal(E/ℚ) (B := 𝓞 E) (p := J p))
    rw [htor, one_mul]
  have hF : finrank ℚ F = 1 := by
    have hpos : 0 < finrank ℚ F := finrank_pos
    by_contra hn
    obtain ⟨q,hq,hall⟩ := NumberField.exists_not_isUnramifiedAt_int_of_isGalois
      (K := F) (𝒪 := 𝓞 F) (by omega)
    have := jmax hq
    obtain ⟨R,hR,hL⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (J q)
    apply hall R hR.isPrime
    · simpa using (R.mem_of_liesOver (J q) (q : ℤ)).mp (mem_span_singleton_self _)
    rw [← ramificationIdx_eq_one_iff, ← ramificationIdxIn_eq_ramificationIdx (J q) R Gal(F/ℚ)]
    by_cases h : q = p
    · rw [h]; exact he
    have hmul := Ideal.ramificationIdxIn_mul_ramificationIdxIn
      (p := J q) (P := R) (G := Gal(F/ℚ)) (C := 𝓞 E)
      (GAC := Gal(E/ℚ)) (GBC := H)
    rw [hu q hq h] at hmul
    exact Nat.eq_one_of_dvd_one ⟨_,hmul.symm⟩
  apply Subgroup.eq_top_of_card_eq
  change Nat.card H = _
  rw [IsGaloisGroup.card_eq_finrank H F E, IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank ℚ F E, hF, one_mul]

private lemma degreeBound (hp : p.Prime)
    (hu : ∀ q : ℕ, q.Prime → q ≠ p → (J q).ramificationIdxIn (𝓞 E) = 1)
    (ht : ¬ p ∣ finrank ℚ E) : finrank ℚ E ≤ p := by
  have := jmax hp
  obtain ⟨P,hP,hL⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (J p)
  have htop := inertiaTop E hp hu P
  have h := ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(E/ℚ)) (J p) P
  rw [htop, Subgroup.card_top, mul_comm _ (Nat.card Gal(E/ℚ)), mul_assoc] at h
  have he : P.inertiaDeg ℤ = 1 := by
    have hh := mul_left_cancel₀ (Nat.card_pos (α := Gal(E/ℚ))).ne' (h.trans (mul_one _).symm)
    exact Nat.eq_one_of_dvd_one ⟨(primesOver (J p) (𝓞 E)).ncard, by rw [mul_comm]; exact hh.symm⟩
  have hn : Nat.card (𝓞 E ⧸ P) = p := by
    change P.absNorm = _
    rw [← pow_inertiaDeg p P, he, pow_one]
  have : Finite (𝓞 E ⧸ P) := Nat.finite_of_card_ne_zero (hn ▸ hp.ne_zero)
  have : FaithfulSMul Gal(E/ℚ) (𝓞 E) :=
    (inferInstance : IsGaloisGroup Gal(E/ℚ) ℤ (𝓞 E)).faithful
  have htm : (Nat.card Gal(E/ℚ) : 𝓞 E) ∉ P := by
    intro hh
    rw [IsGalois.card_aut_eq_finrank] at hh
    apply ht
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton]
    exact (P.mem_of_liesOver (J p) _).mpr (by simpa using hh)
  rw [← IsGalois.card_aut_eq_finrank, ← hn]
  exact tameCard (NeZero.ne P) htm (fun g => by rw [htop]; trivial)

end Total

section Restrictions
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois ℚ K] [IsGalois ℚ E]

omit [IsGalois ℚ E] in
private lemma trivialRest {q : ℕ} (hq : q.Prime)
    (h : (J q).ramificationIdxIn (𝓞 K) = 1)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (J q)]
    (σ : Gal(E/ℚ)) (hσ : σ ∈ P.inertia Gal(E/ℚ)) :
    σ.restrictNormal K = 1 := by
  let Q := P.under (𝓞 K)
  have := jmax hq
  have hQ : Q.inertia Gal(K/ℚ) = ⊥ := by
    apply Subgroup.card_eq_one.mp
    rwa [card_inertia_eq_ramificationIdxIn (J q)]
  have hm : σ.restrictNormal K ∈ Q.inertia Gal(K/ℚ) := by
    intro x
    change σ.restrictNormal K • x - x ∈ Q
    rw [show Q = P.under (𝓞 K) from rfl, Ideal.mem_under, map_sub]
    have he : algebraMap (𝓞 K) (𝓞 E) (σ.restrictNormal K • x) =
        σ • algebraMap (𝓞 K) (𝓞 E) x := by
      apply RingOfIntegers.ext
      exact σ.restrictNormal_commutes K (x : K)
    rw [he]
    exact hσ _
  rwa [hQ, Subgroup.mem_bot] at hm

private lemma unramOutside {p k q : ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hp : p.Prime) (hd : discr K = ((p^k : ℕ) : ℤ)^2) :
    (J q).ramificationIdxIn (𝓞 K) = 1 := by
  have hn : ¬ (q : ℤ) ∣ discr K := by
    rw [hd]
    intro h
    have h' := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')))
  have := jmax hq
  obtain ⟨P,hP,hL⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (J q)
  rw [ramificationIdxIn_eq_ramificationIdx (J q) P Gal(K/ℚ), ramificationIdx_eq_one_iff]
  exact (not_dvd_discr_iff_forall_liesOver K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hq)).mp hn _ hP hL

end Restrictions


section Compositum
open scoped IsMulCommutative
open IsCyclotomicExtension

variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois ℚ K] {p : ℕ} [Fact p.Prime]

omit [NumberField K] [NumberField E] [IsGalois ℚ K] in
private lemma generate (z : E) (hz : IsPrimitiveRoot z p)
    [IsCyclotomicExtension {p} K E] (x : E) :
    x ∈ Algebra.adjoin K ({z} : Set E) := by
  rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hz]
  trivial

private lemma normalComp (z : E) (hz : IsPrimitiveRoot z p)
    [IsCyclotomicExtension {p} K E] : IsGalois ℚ E := by
  let i := IsScalarTower.toAlgHom ℚ K E
  let A := i.fieldRange
  let F := IntermediateField.adjoin ℚ ({z} : Set E)
  have hA : Normal ℚ A := Normal.of_algEquiv i.equivFieldRange
  have : IsCyclotomicExtension {p} ℚ F := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {p} ℚ F
  have hF : Normal ℚ F := IsGalois.to_normal
  have he : A ⊔ F = ⊤ := by
    apply top_unique
    intro x _
    have hx := generate K E z hz x
    refine Algebra.adjoin_induction (p := fun y _ => y ∈ A ⊔ F) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact SetLike.le_def.mp le_sup_right (IntermediateField.subset_adjoin ℚ _ rfl)
    · intro k
      exact SetLike.le_def.mp le_sup_left (show algebraMap K E k ∈ A from ⟨k, rfl⟩)
    · intro y w _ _ hy hw
      exact add_mem hy hw
    · intro y w _ _ hy hw
      exact mul_mem hy hw
  have hNF : Normal ℚ (A ⊔ F : IntermediateField ℚ E) :=
    @IntermediateField.normal_sup ℚ E _ _ _ A F hA hF
  have hTop : Normal ℚ (⊤ : IntermediateField ℚ E) := by
    rw [← he]
    exact hNF
  have : Normal ℚ E :=
    @Normal.of_algEquiv ℚ _ ↥(⊤ : IntermediateField ℚ E) _ _ E _ _ hTop
      IntermediateField.topEquiv
  exact {}

private lemma compInj [IsGalois ℚ E] (z : E) (hz : IsPrimitiveRoot z p)
    [IsCyclotomicExtension {p} K E] (F : IntermediateField ℚ E) [IsGalois ℚ F]
    (hf : z ∈ F) :
    Function.Injective ((AlgEquiv.restrictNormalHom K : Gal(E/ℚ) →* Gal(K/ℚ)).prod
      (AlgEquiv.restrictNormalHom F : Gal(E/ℚ) →* Gal(F/ℚ))) := by
  intro σ τ h
  have ha : σ.restrictNormal K = τ.restrictNormal K := congrArg Prod.fst h
  have hb : σ.restrictNormal F = τ.restrictNormal F := congrArg Prod.snd h
  apply AlgEquiv.ext
  intro x
  have hx := generate K E z hz x
  refine Algebra.adjoin_induction (p := fun y _ => σ y = τ y) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact (σ.restrictNormal_commutes F ⟨z,hf⟩).symm.trans
      ((congrArg (fun g : Gal(F/ℚ) => algebraMap F E (g ⟨z,hf⟩)) hb).trans
        (τ.restrictNormal_commutes F ⟨z,hf⟩))
  · intro k
    rw [← σ.restrictNormal_commutes K, ← τ.restrictNormal_commutes K, ha]
  · intro y w _ _ hy hw
    rw [map_add, map_add, hy, hw]
  · intro y w _ _ hy hw
    rw [map_mul, map_mul, hy, hw]

private lemma cycloComp (hr : finrank ℚ K = 3) (hp : 3 < p)
    {k : ℕ} (hd : discr K = ((p^k : ℕ) : ℤ)^2)
    [IsCyclotomicExtension {p} K E] : IsCyclotomicExtension {p} ℚ E := by
  have hpr : p.Prime := Fact.out
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCyclic Gal(K/ℚ) := isCyclic_of_prime_card
    ((IsGalois.card_aut_eq_finrank ℚ K).trans hr)
  have : IsAbelianGalois ℚ K := IsAbelianGalois.of_isCyclic ℚ K
  let z := IsCyclotomicExtension.zeta p K E
  have hz : IsPrimitiveRoot z p := zeta_spec p K E
  have := normalComp K E z hz
  let F := IntermediateField.adjoin ℚ ({z} : Set E)
  have : IsCyclotomicExtension {p} ℚ F := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {p} ℚ F
  have hf : finrank ℚ F = p-1 := (IsCyclotomicExtension.Rat.finrank p F).trans
    (Nat.totient_prime hpr)
  let ρ := (AlgEquiv.restrictNormalHom K : Gal(E/ℚ) →* Gal(K/ℚ)).prod
    (AlgEquiv.restrictNormalHom F : Gal(E/ℚ) →* Gal(F/ℚ))
  have hin : Function.Injective ρ :=
    compInj K E z hz F (IntermediateField.subset_adjoin ℚ _ rfl)
  have : IsAbelianGalois ℚ E := {
    is_comm.comm := fun a b => hin (by rw [map_mul, map_mul, mul_comm]) }
  have ht : ¬ p ∣ finrank ℚ E := by
    have h := Subgroup.card_dvd_of_injective ρ hin
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, hr, hf] at h
    intro hdiv
    rcases hpr.dvd_mul.mp (hdiv.trans h) with h3|h1
    · exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) h3)
    · exact (not_le.mpr (show p-1 < p by omega)) (Nat.le_of_dvd (by omega) h1)
  have hu (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
      (J q).ramificationIdxIn (𝓞 E) = 1 := by
    have : Fact q.Prime := ⟨hq⟩
    have := jmax hq
    obtain ⟨P,hP,hL⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (J q)
    rw [← card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) (J q) P, Subgroup.card_eq_one]
    apply bot_unique
    intro σ hσ
    change σ = 1
    apply hin
    rw [map_one]
    have hF : (J q).ramificationIdxIn (𝓞 F) = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd (m := p) q F
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hpr).mp h))
    exact Prod.ext (trivialRest hq (unramOutside hq hne hpr hd) P σ hσ)
      (trivialRest hq hF P σ hσ)
  have hn := degreeBound E hpr hu ht
  have hm := Module.finrank_mul_finrank ℚ F E
  rw [hf] at hm
  have h1 : finrank F E = 1 := by
    have hpos : 0 < finrank F E := finrank_pos
    by_contra h
    have h2 : 2 ≤ finrank F E := by omega
    have hh := Nat.mul_le_mul_left (p-1) h2
    omega
  have he : F = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.finrank_top', ← Module.finrank_mul_finrank ℚ F E, h1, mul_one]
  apply (IsCyclotomicExtension.iff_singleton p ℚ E).mpr
  refine ⟨⟨z,hz⟩, fun x => ?_⟩
  have hx : x ∈ F := by rw [he]; trivial
  have hxF : x ∈ (IntermediateField.adjoin ℚ ({z} : Set E)).toSubalgebra := by
    change x ∈ F.toSubalgebra
    exact hx
  have hsub : (IntermediateField.adjoin ℚ ({z} : Set E)).toSubalgebra =
      Algebra.adjoin ℚ ({z} : Set E) :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic z)
  rw [hsub] at hxF
  refine SetLike.le_def.mp (Algebra.adjoin_le_iff.mpr ?_) hxF
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  exact Algebra.subset_adjoin (by simpa using hz.pow_eq_one)

end Compositum


section Character
open IsCyclotomicExtension.Rat
open scoped IsMulCommutative

private lemma passesToBase (K E : Type) [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] [IsGalois ℚ K] [IsGalois ℚ E]
    (H : Subgroup Gal(E/ℚ)) [IsGaloisGroup H K E]
    (hindex : H.index = 3)
    {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (J q)]
    (h : MulAction.stabilizer Gal(E/ℚ) P ≤ H) :
    (primesOver (J q) (𝓞 K)).ncard = 3 := by
  have := jmax hq
  let Q := P.under (𝓞 K)
  have : Q.IsPrime := Ideal.IsPrime.under (𝓞 K) P
  have : Q.LiesOver (J q) := Ideal.LiesOver.tower_bot P Q (J q)
  have : IsGaloisGroup H (𝓞 K) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 K) (𝓞 E) K E
  have : Algebra.IsInvariant (𝓞 K) (𝓞 E) H := inferInstance
  have h₁ : (primesOver (J q) (𝓞 E)).ncard *
      Nat.card (MulAction.stabilizer Gal(E/ℚ) P) = Nat.card Gal(E/ℚ) := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 E) Gal(E/ℚ) (J q) P]
    change Nat.card (MulAction.orbit Gal(E/ℚ) P) *
      Nat.card (MulAction.stabilizer Gal(E/ℚ) P) = Nat.card Gal(E/ℚ)
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gal(E/ℚ) P)
  have h₂ : (primesOver Q (𝓞 E)).ncard *
      Nat.card (MulAction.stabilizer H P) = Nat.card H := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver (𝓞 K) (𝓞 E) H Q P]
    change Nat.card (MulAction.orbit H P) *
      Nat.card (MulAction.stabilizer H P) = Nat.card H
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H P)
  have hs : Nat.card (MulAction.stabilizer H P) =
      Nat.card (MulAction.stabilizer Gal(E/ℚ) P) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
  have ht := ncard_primesOver_mul_ncard_primesOver (p := J q) Q Gal(K/ℚ) (𝓞 E) Gal(E/ℚ)
  rw [hs] at h₂
  rw [← ht, mul_assoc, h₂, ← H.index_mul_card, hindex] at h₁
  exact Nat.mul_right_cancel (Nat.card_pos (α := H)) h₁

private lemma cubicChar (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ E]
    (H : Subgroup Gal(E/ℚ)) (hi : H.index = 3) :
    ∃ χ : DirichletCharacter ℂ p, χ^3 = 1 ∧ χ ≠ 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ p → χ q = 1 →
        ∀ (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver (J q)],
          MulAction.stabilizer Gal(E/ℚ) P ≤ H := by
  let Y := (subgroupGalEquivSubgroupChar p E ℂ H).ofDual
  have hy : Nat.card Y = 3 := by
    unfold Y
    rw [card_subgroupGalEquivSubgroupChar, ← H.index_eq_card, hi]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by rw [hy]; decide)
  obtain ⟨χ,hχ⟩ := exists_ne (1 : Y)
  have hc : χ ^ 3 = 1 := by rw [← hy]; exact pow_card_eq_one'
  refine ⟨χ.val, congrArg Subtype.val hc, fun h => hχ (Subtype.ext h), ?_⟩
  intro q hq hne hval P hP hL
  have : Fact q.Prime := ⟨hq⟩
  have hcop := (Nat.coprime_primes hq (Fact.out : p.Prime)).mpr hne
  let a := ZMod.unitOfCoprime q hcop
  let σ := (galEquivZMod p E).symm a
  have hs : σ ∈ H := by
    have hh : (subgroupGalEquivSubgroupChar p E ℂ).symm (OrderDual.toDual Y) = H :=
      OrderIso.symm_apply_apply _ _
    rw [← hh, mem_subgroupGalEquivSubgroupChar_symm_iff]
    intro ψ hψ
    obtain ⟨n,hn⟩ := mem_powers_of_prime_card hy (g' := (⟨ψ,hψ⟩ : Y)) hχ
    have hpow : χ.val ^ n = ψ := congrArg Subtype.val hn
    rw [← hpow, MulChar.pow_apply_coe, show galEquivZMod p E σ = a from
      (galEquivZMod p E).apply_symm_apply _, show (a : ZMod p) = q from
      ZMod.coe_unitOfCoprime q hcop, hval, one_pow]
  intro τ hτ
  have hh := mem_zpowers_galEquivZMod_of_mem_stabilizer p E q P hcop hτ
  obtain ⟨k,hk⟩ := hh
  have he : σ ^ (k : ℤ) = τ := by
    apply (galEquivZMod p E).injective
    rw [map_zpow, show galEquivZMod p E σ = a from (galEquivZMod p E).apply_symm_apply _]
    exact hk
  rw [← he]
  exact H.zpow_mem hs k

private lemma characterFor (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hr : finrank ℚ K = 3) {p k : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hd : discr K = ((p^k : ℕ) : ℤ)^2) :
    ∃ χ : DirichletCharacter ℂ p, χ^3 = 1 ∧ χ ≠ 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ p → χ q = 1 →
        (primesOver (J q) (𝓞 K)).ncard = 3 := by
  let E := CyclotomicField p K
  have : IsCyclotomicExtension {p} ℚ E := cycloComp K E hr hp hd
  have : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {p} ℚ E
  let H := fixingSubgroup Gal(E/ℚ) (Set.range (algebraMap K E))
  have : IsGaloisGroup H K E := IsGaloisGroup.of_isScalarTower Gal(E/ℚ) ℚ E K
  have hi : H.index = 3 := by
    have he := H.index_mul_card
    rw [IsGaloisGroup.card_eq_finrank H K E, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank ℚ K E, hr] at he
    exact Nat.mul_right_cancel finrank_pos he
  obtain ⟨χ,hc,hne,hs⟩ := cubicChar E (p := p) H hi
  refine ⟨χ,hc,hne,fun q hq hqp hval => ?_⟩
  have := jmax hq
  obtain ⟨P,hP,hL⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (J q)
  exact passesToBase K E H hi hq P (hs q hq hqp hval P)

end Character


private lemma threshold {m f : ℝ} (hm : 10000000 < m) (hf : m^2 < 27*f)
    (h : (1 / (5 * (128 * f ^ (1/8 : ℝ))))^2 ≤
      4 * (16 * (2*m) ^ (1/4 : ℝ)) / f) : False := by
  have hm0 : 0 < m := by linarith
  have hf0 : 0 < f := by nlinarith
  let u := f ^ (1/8 : ℝ)
  let v := (2*m) ^ (1/4 : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hu8 : u^8 = f := by dsimp [u]; rw [← Real.rpow_mul_natCast hf0.le]; norm_num
  have hv4 : v^4 = 2*m := by
    dsimp [v]; rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*m)]; norm_num
  change (1 / (5 * (128 * u)))^2 ≤ 4 * (16 * v) / f at h
  rw [div_pow, div_le_div_iff₀ (by positivity) hf0, ← hu8] at h
  have hu6 : u^6 ≤ 26214400 * v := by
    apply le_of_mul_le_mul_right _ (show 0 < u^2 by positivity)
    linarith
  have hf3 : f^3 ≤ 26214400^4 * (2*m) := by
    rw [← hu8, ← hv4]
    calc
      (u^8)^3 = (u^6)^4 := by ring
      _ ≤ (26214400 * v)^4 := pow_le_pow_left₀ (by positivity) hu6 4
      _ = 26214400^4 * v^4 := by rw [mul_pow]
  have hm6 := pow_lt_pow_left₀ hf (sq_nonneg m) (by decide : 3 ≠ 0)
  have hm5 : (10000000 : ℝ)^5 < m^5 :=
    pow_lt_pow_left₀ hm (by norm_num) (by decide)
  linarith [mul_lt_mul_of_pos_right hm5 hm0]

private lemma largePrime {m : ℤ} {p k d : ℕ} (hm : 10000000 < m)
    (hp : p.Prime) (hk : 0 < k) (hd : d ≤ 27)
    (he : m^2 + 3*m + 9 = (d : ℤ) * ((p^k : ℕ) : ℤ)) : 3 < p := by
  have ha : 100 < p^k := by
    by_contra! hn
    have hb := Nat.mul_le_mul hd hn
    have hc : (d : ℤ) * ((p^k : ℕ) : ℤ) ≤ 27 * 100 := by exact_mod_cast hb
    nlinarith
  have ht := hp.two_le
  by_contra! hn
  have hh : p = 2 ∨ p = 3 := by omega
  rcases hh with rfl|rfl
  · have h2 : (2 : ℤ) ∣ m^2 + 3*m + 9 := by
      rw [he]
      apply dvd_mul_of_dvd_right
      exact_mod_cast dvd_pow_self 2 hk.ne'
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    push_cast at hz
    exact (show ∀ x : ZMod 2, x^2+3*x+9 ≠ 0 by decide) _ hz
  · have hk4 : 4 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at ha
    have h3 : ((81 : ℕ) : ℤ) ∣ m^2 + 3*m + 9 := by
      rw [he]
      apply dvd_mul_of_dvd_right
      exact Int.natCast_dvd_natCast.mpr (show 3^4 ∣ 3^k from pow_dvd_pow 3 hk4)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 81).mpr h3
    push_cast at hz
    exact (show ∀ x : ZMod 81, x^2+3*x+9 ≠ 0 by decide) _ hz

private lemma upperResidue (K : Type) [Field K] [NumberField K]
    (hr : finrank ℚ K = 3) (hc : InfinitePlace.nrComplexPlaces K = 0)
    {f : ℕ} (hd : discr K = (f : ℤ)^2) (h1 : classNumber K = 1) :
    dedekindZeta_residue K = 4 * NumberField.Units.regulator K / (f : ℝ) := by
  have hR := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hc,hr] at hR
  have hr' : InfinitePlace.nrRealPlaces K = 3 := by omega
  have ht := NumberField.Units.torsionOrder_eq_two_of_odd_finrank
    (K := K) (by rw [hr]; decide)
  rw [dedekindZeta_residue_def, hr', hc, hd, ht, h1]
  push_cast
  rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

theorem solve : OMA.R_arxiv_2603_18802_R1_H3_R1.H2 := by
  intro m hm p k d hp hk hd hdisc he
  have h27 : d ≤ 27 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  have hp3 := largePrime hm hp hk h27 he
  have : Fact p.Prime := ⟨hp⟩
  have : Polynomial.IsSplittingField ℚ (L m) (shanksPoly m) :=
    Polynomial.IsSplittingField.splittingField (shanksPoly m)
  have : IsGalois ℚ (L m) := IsGalois.of_separable_splitting_field (irr m).separable
  obtain ⟨hr,hc,hR⟩ := regBound m hm
  obtain ⟨χ,hpow,hne,hs⟩ := characterFor (L m) hr hp3 hdisc
  have hdvd : (p : ℤ) ∣ discr (L m) := by
    rw [hdisc]
    exact dvd_pow (Int.natCast_dvd_natCast.mpr (dvd_pow_self p hk.ne')) (by decide)
  let f := p^k
  have hpf : p ≤ f := Nat.le_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne')
  have hlow := residueBound (L m) χ hr hdvd hpow hne hs
    (show (p : ℝ) ≤ (f : ℝ) by exact_mod_cast hpf)
  by_contra! h
  have hpos := classNumber_pos (L m)
  have ho : classNumber (L m) = 1 := by omega
  rw [upperResidue (L m) hr hc hdisc ho] at hlow
  have hfm : (m : ℝ)^2 < 27 * (f : ℝ) := by
    have hdf : (d : ℤ) * (f : ℤ) ≤ 27 * (f : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h27) (by positivity)
    have hlt : m^2 < 27 * (f : ℤ) := by
      change m^2 + 3*m + 9 = (d : ℤ) * (f : ℤ) at he
      linarith
    exact_mod_cast hlt
  apply threshold (by exact_mod_cast hm : (10000000 : ℝ) < m) hfm
  exact hlow.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (by norm_num)) (Nat.cast_nonneg _))

end ShanksLarge
end

theorem OMA.solution : OMA.R_arxiv_2603_18802_R1_H3_R1.H2 := by
  exact ShanksLarge.solve
