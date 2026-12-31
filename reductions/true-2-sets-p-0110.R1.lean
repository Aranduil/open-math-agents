import OMAStatements.S_true_2_sets_p_0110

/-
True Lambda(2) sets, finite cyclic blocks and difference counts
Mathematics and formalization by Astra (OpenAI Codex).
Computing resources by JohnnyHBomb.

Question proposed by @GuillaumeBAUD-coder. Statement by @SkylerIreland.
See Bourgain (Acta Math., 1989) and Queffelec and Queffelec (2024),
Section 3.2.1. I thank @Harry-Jing for the finite-block suggestion
and @AI-Simulations for the cube obstruction and energy argument in
their desk notes. The independent four-phase proofs here do not need
Littlewood-Paley theory or any assumption on the sizes of the blocks.

The original existence question is open here. Both steps are finite
matrix questions. Write F for the N-row Fourier matrix with frequencies
T strictly between -N/2 and N/2. Give the rows probability measure.
Moments are tested on the Euclidean unit ball of coefficients.
Call a block good with constant R when the mean absolute value of
Fa is at least R times the Euclidean norm of a for every a.

H1 is necessary. Can every subset U pass the same difference test
  sum_t |U intersect (U-t)|^q <= (3 |U|)^q
for some fixed q while the higher moments on the blocks are unbounded
for each exponent p_j = 2 + 1/(j+1)? Equivalently, use a fixed forbidden
dimension of proper affine binary cube (H1_iff_depth). Equivalently,
require a uniform p_l moment for all overlaps of T with nontrivial
integer translates, for some fixed l (H1_iff_overlap). Take the least
cube dimension at which improvement fails and split each overlap along
alternating points of translation chains.

H2 asks for a sufficient selection principle. Given the uniform overlap
hypothesis, every nonnegative weighting should have a good subsystem
carrying some fixed fraction delta of its weight. Both constants may
depend on the exponent and bound for the overlaps. Necessity of H2 is
not asserted. The lemma retain_moment applies the principle to the
positive coordinates of a norming functional. The selected subsystem
keeps at least (delta/2)^3 of the offending moment. A negative answer
to H1 would refute the upstream existence assertion and imply H2.

Further unconditional results in LBlock.

* finite_criterion and cyclic_criterion are equivalences. The lower
  estimate transfers by averaging grid offsets, the upper estimate
  by following a near maximizer under short translations. No gap
  from the Nyquist limit is needed. The lemma glue embeds independent
  continuous blocks by n |-> N(4n+1) and loses a bounded factor in the
  lower estimate for the entire union, however many blocks there are.
* critical_criterion strengthens the equivalence. One may require the
  same higher moment bound on every nonzero translation overlap.
  Duplicating a disjoint subblock with four phases strictly improves
  its lower estimate. Cross the threshold for unbounded higher moments.
* Mixed correlations of nonnegative coefficients on two sets without
  proper (d+1)-cubes have ell^Q norm at most three times the product
  of their Euclidean norms, Q = 2^d. See mixed_correlation. Square,
  separate by common displacement and apply Minkowski to four pairs
  of shallower supports. For m points and Q >= 2, cube_energy gives
  E^(Q-1) <= 3^Q m^(3Q-4). Also m^Q <= 3^Q |T-T|^(Q-1).
* difference_bound concerns space instead of frequency. On any Lambda(2)
  set there is a fixed d such that the fraction of squared mass captured
  by a periodic set is bounded by three times the measure of its d-fold
  iterated difference set to the power 1/(2^d). Use measurable supersets
  at each stage. The lemma power_saving has the weighted version.
-/

namespace OMA.R_true_2_sets_p_0110_R1

open MeasureTheory hiding Lp
open Finset
open OMA.S_true_2_sets_p_0110
open scoped ComplexConjugate

namespace LBlock

theorem char_norm {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n x) : ‖e n x‖ = 1 := by
  rw [he,Complex.norm_exp]
  simp

theorem char_cont {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n) : Continuous (e n) := by
  simp_rw [funext (he n)]
  fun_prop

theorem char_add {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n m x) : e (n+m) x = e n x * e m x := by
  simp only [he,Int.cast_add,← Complex.exp_add]
  congr 1
  ring

theorem char_shift {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n x y) : e n (x+y) = e n x * e n y := by
  simp only [he,Complex.ofReal_add,← Complex.exp_add]
  congr 1
  ring

theorem char_diff {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n m x) :
    e n x * conj (e m x) = e (n-m) x := by
  simp only [he,← Complex.exp_conj,← Complex.exp_add,map_mul,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,map_intCast,Int.cast_sub]
  congr 1
  ring

theorem trig_expand {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (T : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    trig T a x = ∑ n ∈ T, a n * e n x := by simp only [he,trig]

theorem trig_cont (T : Finset ℤ) (a : ℤ → ℂ) : Continuous (trig T a) := by
  unfold trig
  fun_prop

theorem char_integral {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n : ℤ) :
    ∫ x in (0 : ℝ)..1, e n x = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [he]
  let c := (n : ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have h₁ : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    unfold c
    exact mul_ne_zero h₁ (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hh : e n = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    rw [he]
    unfold c
    congr 1
    ring
  rw [hh,integral_exp_mul_complex hc,if_neg hn]
  simp [c,Complex.exp_int_mul_two_pi_mul_I]

end LBlock

namespace LBlock

theorem coeff_extract {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (T : Finset ℤ) (a : ℤ → ℂ)
    (m : ℤ) (hm : m ∈ T) :
    (∫ x in (0 : ℝ)..1, trig T a x * conj (e m x)) = a m := by
  have hx (x : ℝ) : trig T a x * conj (e m x) = ∑ n ∈ T, a n * e (n-m) x := by
    simp only [trig_expand he,sum_mul,mul_assoc,char_diff he]
  simp_rw [hx]
  rw [intervalIntegral.integral_finsetSum (f := fun n x => a n * e (n-m) x)
    (fun i _ => (continuous_const.mul (char_cont he _)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,char_integral he,sub_eq_zero,mul_ite,mul_one,
    mul_zero]
  simp [hm]

theorem norm_sq_c (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = z * conj z := by
  rw [Complex.sq_norm,Complex.mul_conj]

theorem parseval (T : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ 2) = (∑ n ∈ T, ‖a n‖ ^ 2) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_sum]
  have hx (x : ℝ) : (↑(‖trig T a x‖ ^ 2) : ℂ) =
      ∑ n ∈ T, conj (a n) * (trig T a x * conj (e n x)) := by
    rw [norm_sq_c]
    conv_lhs => rhs; rw [trig_expand he]
    simp only [map_sum,map_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [hx]
  rw [intervalIntegral.integral_finsetSum
    (f := fun n x => conj (a n) * (trig T a x * conj (e n x)))]
  · refine sum_congr rfl (fun i hi => ?_)
    rw [intervalIntegral.integral_const_mul,coeff_extract he T a i hi,norm_sq_c,mul_comm]
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((trig_cont T a).mul (char_cont he i).star)

theorem lp_two (T : Finset ℤ) (a : ℤ → ℂ) :
    Lp 2 (trig T a) = (∑ n ∈ T, ‖a n‖ ^ 2) ^ ((1:ℝ)/2) := by
  unfold Lp
  simp_rw [Real.rpow_two,parseval]

end LBlock

namespace LBlock

theorem norm_shift (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1+z‖^2 = 2+2*z.re ∧ ‖1-z‖^2 = 2-2*z.re := by
  have h : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]; norm_num
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.add_im,Complex.sub_im,Complex.one_im]
  constructor <;> nlinarith

theorem phase_pair {p : ℝ} (hp : 0 < p) (hp' : p < 2) (z : ℂ) (hz : ‖z‖ = 1) :
    (‖1+z‖^p+‖1-z‖^p ≤ 2*(2:ℝ)^(p/2)) ∧
    (z.re ≠ 0 → ‖1+z‖^p+‖1-z‖^p < 2*(2:ℝ)^(p/2)) := by
  obtain ⟨h₁,h₂⟩ := norm_shift z hz
  have he (r : ℝ) (hr : 0 ≤ r) : r^p = (r^2)^(p/2) := by
    rw [← Real.rpow_natCast_mul hr]
    congr 1
    push_cast
    ring
  rw [he _ (norm_nonneg _),he ‖1-z‖ (norm_nonneg _)]
  by_cases h : z.re = 0
  · rw [h₁,h₂,h]
    simp
    exact (two_mul _).ge
  have h₃ := (Real.strictConcaveOn_rpow (p := p/2) (by linarith) (by linarith)).2
    (show ‖1+z‖^2 ∈ Set.Ici (0:ℝ) by exact Set.mem_Ici.mpr (sq_nonneg _))
    (show ‖1-z‖^2 ∈ Set.Ici (0:ℝ) by exact Set.mem_Ici.mpr (sq_nonneg _)) (by intro hx; apply h; linarith)
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h₃
  rw [show (1:ℝ)/2*‖1+z‖^2+1/2*‖1-z‖^2 = 2 by linarith] at h₃
  exact ⟨by linarith,fun _ => by linarith⟩

theorem phase_strict {p : ℝ} (hp : 0 < p) (hp' : p < 2) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p) < 4*(2:ℝ)^(p/2) := by
  have h := phase_pair hp hp' z hz
  have h' := phase_pair hp hp' (Complex.I*z) (by rw [norm_mul,Complex.norm_I,hz,one_mul])
  by_cases h₀ : z.re = 0
  · have h₁ : (Complex.I*z).re ≠ 0 := by
      rw [Complex.I_mul_re,neg_ne_zero]
      intro he
      have hz₀ : z = 0 := Complex.ext h₀ he
      simp [hz₀] at hz
    linarith [h.1,h'.2 h₁]
  linarith [h.2 h₀,h'.1]

theorem phase_gain {p : ℝ} (hp : 0 < p) (hp' : p < 2) :
    ∃ D : ℝ, 1 < D ∧ (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)) ≤ 4*(2:ℝ)^(p/2)) := by
  let F := fun z : ℂ => ‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)
  have hF : Continuous F := by
    unfold F
    fun_prop (disch := positivity)
  have hx : (1 : ℂ) ∈ Metric.sphere 0 1 := by simp
  obtain ⟨x,hx',hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1,hx⟩ hF.continuousOn
  have hmp : 0 < F x := by
    apply lt_of_lt_of_le _ (hmax hx)
    have h₀ : 0 < ‖1 + (1:ℂ)‖ := norm_pos_iff.mpr (by norm_num)
    unfold F
    positivity
  have hn := phase_strict hp hp' x (by simpa using hx')
  refine ⟨4*(2:ℝ)^(p/2)/F x,(one_lt_div hmp).mpr hn,?_⟩
  intro z hz
  have hm : F z ≤ F x := hmax (by simpa using hz)
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*(2:ℝ)^(p/2)/F x by positivity)).trans
    (div_mul_cancel₀ _ hmp.ne').le

end LBlock

namespace LBlock

theorem positive_lower {S : Set ℤ} (hS : IsLambda 2 S) :
    ∃ p : ℝ, 0 < p ∧ p < 2 ∧ ∃ R : ℝ, 0 < R ∧ ∀ T : Finset ℤ, (T : Set ℤ) ⊆ S →
      (∀ a : ℤ → ℂ, R*(∑ n ∈ T, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ p) := by
  obtain ⟨p,hp,hp',C,hC,h⟩ := hS
  refine ⟨p,hp,hp',(C^p)⁻¹,by positivity,?_⟩
  intro T hT a
  have hh := h T hT a
  rw [lp_two] at hh
  have hI : 0 ≤ ∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => by positivity)
  have hg := Real.rpow_le_rpow (by positivity) hh hp.le
  unfold Lp at hg
  rw [← Real.rpow_mul (by positivity),show (1:ℝ)/2*p=p/2 by ring,
    Real.mul_rpow hC.le (by positivity),one_div,Real.rpow_inv_rpow hI hp.ne'] at hg
  exact (inv_mul_le_iff₀ (by positivity)).mpr hg

theorem test_singleton {p R : ℝ} {T : Finset ℤ}
    (h : (∀ a : ℤ → ℂ, R*(∑ n ∈ T, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ p)) (ht : T.Nonempty) : R ≤ 1 := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  obtain ⟨n,hn⟩ := ht
  let a : ℤ → ℂ := fun j => if j = n then 1 else 0
  have hm : (∑ n ∈ T, ‖a n‖ ^ 2) = 1 := by
    rw [sum_eq_single_of_mem n hn (fun j _ hj => by simp [a,hj])]
    simp [a]
  have hx (x) : ‖trig T a x‖ = 1 := by
    rw [trig_expand he,sum_eq_single_of_mem n hn (fun j _ hj => by simp [a,hj])]
    simp [a,char_norm he]
  simpa only [hm,hx,Real.one_rpow,mul_one,intervalIntegral.integral_const,sub_zero,
    one_smul] using h a

theorem duplicate {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) {T U : Finset ℤ} {h : ℤ}
    (hu : ∀ n ∈ U, n ∈ T ∧ n+h ∈ T) (hs : ∀ n ∈ U, n+h ∉ U)
    (a : ℤ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) = 2*(∑ n ∈ U, ‖a n‖ ^ 2) ∧
      ∀ x, trig T b x = (1+z*e h x)*trig U a x := by
  let V := U.image (fun n => n+h)
  let b : ℤ → ℂ := fun n => if n ∈ U then a n else if n-h ∈ U then z*a (n-h) else 0
  have hb (n) (hn : n ∈ U) : b n = a n := if_pos hn
  have hv (n) (hn : n ∈ U) : b (n+h) = z*a n := by simp [b,hs _ hn,hn]
  have hd : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro j hj he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp he
    exact hs _ hn hj
  have hsub : U ∪ V ⊆ T := by
    intro j hj
    rcases mem_union.mp hj with hm|hm
    · exact (hu _ hm).1
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    exact (hu _ hn).2
  have hb₀ (n) (hn : n ∉ U ∪ V) : b n = 0 := by
    have h₁ : n ∉ U := fun h => hn (mem_union_left _ h)
    have h₂ : n-h ∉ U := fun h' => hn (mem_union_right _ (mem_image.mpr
      ⟨n-h,h',by ring⟩))
    simp [b,h₁,h₂]
  have hi : Set.InjOn (fun n : ℤ => n+h) U := fun _ _ _ _ h => add_right_cancel h
  refine ⟨b,?_,?_⟩
  · rw [← sum_subset hsub (fun n _ hn => by rw [hb₀ n hn]; simp),sum_union hd,
      sum_image hi,two_mul]
    congr 1
    · exact sum_congr rfl (fun n hn => by rw [hb n hn])
    · exact sum_congr rfl (fun n hn => by rw [hv n hn,norm_mul,hz,one_mul])
  · intro x
    rw [trig_expand he,trig_expand he,← sum_subset hsub (fun n _ hn => by rw [hb₀ n hn,zero_mul]),
      sum_union hd,sum_image hi,add_mul,one_mul,mul_sum]
    congr 1
    · exact sum_congr rfl (fun n hn => by rw [hb n hn])
    · exact sum_congr rfl (fun n hn => by rw [hv n hn,char_add he]; ring)

end LBlock

namespace LBlock

theorem lower_transfer {p : ℝ} (hp : 0 < p) {R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)) ≤ 4*(2:ℝ)^(p/2))) {T U : Finset ℤ} {h : ℤ}
    (hu : ∀ n ∈ U, n ∈ T ∧ n+h ∈ T) (hs : ∀ n ∈ U, n+h ∉ U)
    (hT : (∀ a : ℤ → ℂ, R*(∑ n ∈ T, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ p)) :
    (∀ a : ℤ → ℂ, (D*R)*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig U a x‖ ^ p) := by
  intro a
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  let F (z : ℂ) (x : ℝ) := ‖1+z*e h x‖^p * ‖trig U a x‖^p
  let G (x : ℝ) := ‖trig U a x‖^p
  have hi (z : ℂ) : IntervalIntegrable (F z) volume 0 1 := by
    have hc := char_cont he h
    have ht := trig_cont U a
    apply Continuous.intervalIntegrable
    unfold F
    fun_prop (disch := positivity)
  have hg : IntervalIntegrable G volume 0 1 :=
    ((trig_cont U a).norm.rpow_const (fun _ => .inr hp.le)).intervalIntegrable _ _
  have h₀ (z : ℂ) (hz : ‖z‖ = 1) :
      R*((2:ℝ)^(p/2)*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2)) ≤ ∫ x in (0:ℝ)..1, F z x := by
    obtain ⟨b,hb,hb'⟩ := duplicate he hu hs a hz
    have hh := hT b
    rw [hb,Real.mul_rpow (by positivity) (by positivity)] at hh
    simp_rw [hb',norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hh
    exact hh
  let Z (x) := F 1 x + F (-1) x + (F Complex.I x + F (-Complex.I) x)
  have hi' : IntervalIntegrable Z volume 0 1 :=
    ((hi _).add (hi _)).add ((hi _).add (hi _))
  have h₁ : D*(∫ x in (0:ℝ)..1, Z x) ≤ 4*(2:ℝ)^(p/2)*(∫ x in (0:ℝ)..1, G x) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hi'.const_mul _)
      (hg.const_mul _) ?_
    intro x _
    have hh := mul_le_mul_of_nonneg_right (hd _ (char_norm he h x))
      (show 0 ≤ G x by unfold G; positivity)
    simp only [Z,F,G,one_mul,neg_mul,← sub_eq_add_neg] at hh ⊢
    linarith only [hh]
  unfold Z at h₁
  rw [intervalIntegral.integral_add ((hi _).add (hi _)) ((hi _).add (hi _)),
    intervalIntegral.integral_add (hi _) (hi _),
    intervalIntegral.integral_add (hi _) (hi _)] at h₁
  have h₂ := add_le_add (add_le_add (h₀ 1 (by simp)) (h₀ (-1) (by simp)))
    (add_le_add (h₀ Complex.I (by simp)) (h₀ (-Complex.I) (by simp)))
  apply le_of_mul_le_mul_left _ (show 0 < 4*(2:ℝ)^(p/2) by positivity)
  change _ ≤ _*(∫ x in (0:ℝ)..1, G x)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D by linarith)]

end LBlock

namespace LBlock

theorem sum_by_shift {V : Type} [AddCommMonoid V] {T H : Finset ℤ} (hh : ∀ m ∈ T, ∀ n ∈ T, m-n ∈ H)
    {B : ℤ → Finset ℤ} (hb : ∀ h n, n ∈ B h ↔ n ∈ T ∧ n+h ∈ T)
    (F : ℤ → ℤ → V) :
    ∑ h ∈ H, ∑ n ∈ B h, F (n+h) n = ∑ n ∈ T, ∑ m ∈ T, F m n := by
  have he (h) : B h = T.filter fun n => n+h ∈ T := by ext; simp [hb]
  simp_rw [he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun n hn => ?_)
  rw [← sum_filter]
  apply sum_bij (fun h _ => n+h)
  · exact fun h ht => (mem_filter.mp ht).2
  · exact fun h _ k _ hk => add_left_cancel hk
  · exact fun m hm => ⟨m-n,mem_filter.mpr ⟨hh _ hm _ hn,by simpa using hm⟩,by ring⟩
  · exact fun _ _ => rfl

theorem coeff_mass {T H : Finset ℤ} (hh : ∀ m ∈ T, ∀ n ∈ T, m-n ∈ H)
    {B : ℤ → Finset ℤ} (hb : ∀ h n, n ∈ B h ↔ n ∈ T ∧ n+h ∈ T)
    (a : ℤ → ℂ) {c : ℤ → ℤ → ℂ} (hc : ∀ h n, c h n = a (n+h) * conj (a n)) :
    ∑ h ∈ H, ∑ n ∈ B h, ‖c h n‖ ^ 2 = (∑ n ∈ T, ‖a n‖ ^ 2)^2 := by
  simp_rw [hc,norm_mul,mul_pow,Complex.norm_conj]
  rw [sum_by_shift hh hb (fun m n => ‖a m‖^2 * ‖a n‖^2)]
  rw [sq,mul_sum]
  simp_rw [sum_mul]

theorem product_char {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (n : ℤ) (x t : ℝ) :
    e n x * conj (e n (x-t)) = e n t := by
  have hh := char_diff he n n (x-t)
  rw [sub_self,he 0] at hh
  simp only [Int.cast_zero,zero_mul,mul_zero,Complex.exp_zero] at hh
  have hx : e n x = e n t * e n (x-t) := by
    rw [← char_shift he,show t+(x-t)=x by ring]
  rw [hx,mul_assoc,hh,mul_one]

theorem derivative_product {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) {T H : Finset ℤ} (hh : ∀ m ∈ T, ∀ n ∈ T, m-n ∈ H)
    {B : ℤ → Finset ℤ} (hb : ∀ h n, n ∈ B h ↔ n ∈ T ∧ n+h ∈ T)
    (a : ℤ → ℂ) {c : ℤ → ℤ → ℂ} (hc : ∀ h n, c h n = a (n+h) * conj (a n)) (x t : ℝ) :
    trig T a x * conj (trig T a (x-t)) =
      trig H (fun h => trig (B h) (c h) t) x := by
  have h₀ (n h : ℤ) :
      c h n * e n t * e h x = a (n+h)*e (n+h) x * conj (a n * e n (x-t)) := by
    rw [hc,← product_char he n x t,char_add he,map_mul]
    ring
  have heq := sum_by_shift hh hb (fun m n => a m*e m x*conj (a n * e n (x-t)))
  simp only [trig_expand he,map_sum,mul_sum,sum_mul,h₀]
  exact heq.symm

theorem autocorrelation {T H : Finset ℤ} (hh : ∀ m ∈ T, ∀ n ∈ T, m-n ∈ H)
    {B : ℤ → Finset ℤ} (hb : ∀ h n, n ∈ B h ↔ n ∈ T ∧ n+h ∈ T)
    (a : ℤ → ℂ) {c : ℤ → ℤ → ℂ} (hc : ∀ h n, c h n = a (n+h) * conj (a n)) (t : ℝ) :
    (∫ x in (0:ℝ)..1, ‖trig T a x‖^2 * ‖trig T a (x-t)‖^2) =
      ∑ h ∈ H, ‖trig (B h) (c h) t‖^2 := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  have heq := parseval H (fun h => trig (B h) (c h) t)
  simp_rw [← derivative_product he hh hb a hc,norm_mul,Complex.norm_conj,mul_pow] at heq
  exact heq

end LBlock

namespace LBlock

theorem trig_periodic (T : Finset ℤ) (a : ℤ → ℂ) : Function.Periodic (trig T a) 1 := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  have hh (n) : e n 1 = 1 := by
    rw [he,Complex.ofReal_one,mul_one,mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  intro x
  simp only [trig_expand he,char_shift he,hh,mul_one]

theorem weighted_int {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => w x * f x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
    (hf.norm.intervalIntegrable 0 1 (μ := volume))
  refine Integrable.mono' hi ((hw.mul hf.measurable).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [norm_mul,Real.norm_of_nonneg (hwb x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hwb x).2

theorem weighted_trig {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (T : Finset ℤ) (a : ℤ → ℂ) :
    IntervalIntegrable (fun x => w x * ‖trig T a x‖^2) volume 0 1 :=
  weighted_int hw hwb ((trig_cont T a).norm.pow 2)

theorem reflect_period {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    (∫ t in (0:ℝ)..1, f (x-t)) = ∫ t in (0:ℝ)..1, f t := by
  have he := hf.intervalIntegral_add_eq (x-1) 0
  rw [intervalIntegral.integral_comp_sub_left,sub_zero]
  simpa using he

theorem weighted_prod {v : ℝ → ℝ} (hv : Measurable v) (hvb : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (Function.uncurry fun (x t : ℝ) => v t * (f x * f (x-t)))
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
  let g (y : ℝ × ℝ) := f y.1 * f (y.1-y.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hsub : Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1 ⊆
      Set.Icc ((0:ℝ), (0:ℝ)) (1,1) := by
    intro y hy
    exact ⟨⟨hy.1.1.le,hy.2.1.le⟩,hy.1.2,hy.2.2⟩
  have hi : IntegrableOn (fun y => ‖g y‖) (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1)
      (volume.prod volume) := hg.norm.integrableOn_Icc.mono_set hsub
  rw [Measure.prod_restrict]
  refine Integrable.mono' hi (((hv.comp measurable_snd).mul hg.measurable).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall ?_
  intro y
  change ‖v y.2 * g y‖ ≤ ‖g y‖
  rw [norm_mul,Real.norm_of_nonneg (hvb _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hvb _).2

end LBlock

namespace LBlock

theorem square_weight {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hp : Function.Periodic w 1)
    {v : ℝ → ℝ} (hv : Measurable v) (hvb : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ x y, w x * w y ≤ v (x-y))
    {f : ℝ → ℝ} (hf : Continuous f) (hfp : Function.Periodic f 1) (hfn : ∀ x, 0 ≤ f x) :
    (∫ x in (0:ℝ)..1, w x * f x)^2 ≤
      ∫ t in (0:ℝ)..1, v t * (∫ x in (0:ℝ)..1, f x * f (x-t)) := by
  let g (x : ℝ) := w x * f x
  have hg : IntervalIntegrable g volume 0 1 := weighted_int hw hwb hf
  have hgp : Function.Periodic g 1 := hp.mul hfp
  let P (x t : ℝ) := v t * (f x * f (x-t))
  have hi := weighted_prod hv hvb hf
  have hI : IntervalIntegrable (fun x => ∫ t in (0:ℝ)..1, P x t) volume 0 1 := by
    simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hi.integral_prod_left
  have he : (∫ x in (0:ℝ)..1, ∫ t in (0:ℝ)..1, P x t) =
      ∫ t in (0:ℝ)..1, v t * (∫ x in (0:ℝ)..1, f x * f (x-t)) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact integral_integral_swap (f := P) hi
  rw [← he,sq,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num) (hg.mul_const _) hI ?_
  intro x _
  change g x * (∫ t in (0:ℝ)..1, g t) ≤ _
  rw [← reflect_period hgp x,← intervalIntegral.integral_const_mul]
  have hleft : IntervalIntegrable (fun t => g (x-t)) volume 0 1 := by
    exact weighted_int (w := fun t => w (x-t))
      (hw.comp (measurable_const.sub measurable_id)) (fun t => hwb _) (f := fun t => f (x-t))
      (hf.comp (continuous_const.sub continuous_id))
  have hright : IntervalIntegrable (P x) volume 0 1 := by
    apply weighted_int hv hvb
    fun_prop
  refine intervalIntegral.integral_mono_on (by norm_num) (hleft.const_mul _) hright ?_
  intro t _
  have h := hd x (x-t)
  rw [sub_sub_cancel] at h
  unfold g P
  calc
    _ = w x * w (x-t) * (f x * f (x-t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_nonneg (hfn _) (hfn _))

theorem correlation_bound {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hp : Function.Periodic w 1)
    {v : ℝ → ℝ} (hv : Measurable v) (hvb : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ x y, w x * w y ≤ v (x-y))
    {T H : Finset ℤ} (hh : ∀ m ∈ T, ∀ n ∈ T, m-n ∈ H)
    {B : ℤ → Finset ℤ} (hb : ∀ h n, n ∈ B h ↔ n ∈ T ∧ n+h ∈ T)
    (a : ℤ → ℂ) {c : ℤ → ℤ → ℂ} (hc : ∀ h n, c h n = a (n+h) * conj (a n)) :
    (∫ x in (0:ℝ)..1, w x * ‖trig T a x‖^2)^2 ≤
      ∑ h ∈ H, (∫ x in (0:ℝ)..1, v x * ‖trig (B h) (c h) x‖^2) := by
  have hs := square_weight hw hwb hp hv hvb hd (f := fun x => ‖trig T a x‖^2)
    ((trig_cont T a).norm.pow 2) (fun x => by dsimp; rw [trig_periodic T a x]) (fun _ => sq_nonneg _)
  simp_rw [autocorrelation hh hb a hc,mul_sum] at hs
  rw [intervalIntegral.integral_finsetSum
    (f := fun h t => v t * ‖trig (B h) (c h) t‖^2)
    (fun h _ => weighted_trig hv hvb _ _)] at hs
  exact hs

end LBlock

namespace LBlock

theorem union_int {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) {U V : Finset ℤ} (h : Disjoint U V)
    (a : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, w x * ‖trig (U ∪ V) a x‖^2) ≤
      2*((∫ x in (0:ℝ)..1, w x * ‖trig U a x‖^2)+(∫ x in (0:ℝ)..1, w x * ‖trig V a x‖^2)) := by
  rw [← intervalIntegral.integral_add (weighted_trig hw hwb _ _) (weighted_trig hw hwb _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (weighted_trig hw hwb _ _)
    (((weighted_trig hw hwb _ _).add (weighted_trig hw hwb _ _)).const_mul _)
  intro x _
  have he : trig (U ∪ V) a x = trig U a x + trig V a x := by unfold trig; rw [sum_union h]
  rw [he,← mul_add,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (hwb _).1
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖trig U a x‖-‖trig V a x‖)]

theorem split_bound {p : ℝ} (hp : 0 < p) {R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)) ≤ 4*(2:ℝ)^(p/2)))
    {v : ℝ → ℝ} (hv : Measurable v) (hvb : ∀ x, v x ∈ Set.Icc (0:ℝ) 1) {K : ℝ}
    (ih : (∀ U : Finset ℤ, (∀ a : ℤ → ℂ, (D*R)*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig U a x‖ ^ p) → ∀ a : ℤ → ℂ,
      (∫ x in (0:ℝ)..1, v x * ‖trig U a x‖^2) ≤ K*(∑ n ∈ U, ‖a n‖ ^ 2)))
    {T : Finset ℤ} (hT : (∀ a : ℤ → ℂ, R*(∑ n ∈ T, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ p)) {h : ℤ} (hh : h ≠ 0)
    {B : Finset ℤ} (hb : ∀ n ∈ B, n ∈ T ∧ n+h ∈ T) (a : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, v x * ‖trig B a x‖^2) ≤ 2*K*(∑ n ∈ B, ‖a n‖ ^ 2) := by
  let P (n : ℤ) := (n/h)%2 = 0
  let U := B.filter P
  let V := B.filter fun n => ¬P n
  have hdj : Disjoint U V := disjoint_left.mpr fun n hn hn' =>
    (mem_filter.mp hn').2 (mem_filter.mp hn).2
  have he : U ∪ V = B := filter_union_filter_not_eq _ _
  have heq (n : ℤ) : (n+h)/h = n/h + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hh]
  have hu : ∀ n ∈ U, n+h ∉ U := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold P at h₁ h₂
    rw [heq n] at h₂
    omega
  have hu' : ∀ n ∈ V, n+h ∉ V := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold P at h₁ h₂
    rw [heq n] at h₂
    omega
  have h₁ := ih U (lower_transfer hp hD hd (fun n hn => hb _ (mem_filter.mp hn).1) hu hT) a
  have h₂ := ih V (lower_transfer hp hD hd (fun n hn => hb _ (mem_filter.mp hn).1) hu' hT) a
  rw [← he,sum_union hdj]
  refine (union_int hv hvb hdj a).trans ?_
  linarith only [h₁,h₂]

theorem diagonal {v : ℝ → ℝ} (hv : Measurable v) (hvb : ∀ x, v x ∈ Set.Icc (0:ℝ) 1) (T : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, v x * ‖trig T (fun n => a n * conj (a n)) x‖^2) ≤
      (∫ x in (0:ℝ)..1, v x)*(∑ n ∈ T, ‖a n‖ ^ 2)^2 := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  have hi : IntervalIntegrable v volume 0 1 := by
    simpa using weighted_int hv hvb (continuous_const (y := (1:ℝ)))
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (weighted_trig hv hvb _ _) (hi.mul_const _)
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hvb _).1
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [trig_expand he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj,char_norm he,mul_one,sq]
  exact le_rfl

end LBlock

namespace LBlock

theorem step_bound {p : ℝ} (hp : 0 < p) {R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)) ≤ 4*(2:ℝ)^(p/2)))
    {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hwper : Function.Periodic w 1)
    {v : ℝ → ℝ} (hv : Measurable v) (hvb : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hdom : ∀ x y, w x * w y ≤ v (x-y))
    {K : ℝ} (hk : 0 ≤ K)
    (ih : (∀ U : Finset ℤ, (∀ a : ℤ → ℂ, (D*R)*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig U a x‖ ^ p) → ∀ a : ℤ → ℂ,
      (∫ x in (0:ℝ)..1, v x * ‖trig U a x‖^2) ≤ K*(∑ n ∈ U, ‖a n‖ ^ 2)))
    {T : Finset ℤ} (hT : (∀ a : ℤ → ℂ, R*(∑ n ∈ T, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig T a x‖ ^ p)) (a : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, w x * ‖trig T a x‖^2)^2 ≤
      ((∫ x in (0:ℝ)..1, v x)+2*K)*(∑ n ∈ T, ‖a n‖ ^ 2)^2 := by
  let H := insert (0:ℤ) (image₂ (·-·) T T)
  let B := fun h : ℤ => T.filter (fun n => n+h ∈ T)
  let c := fun h n => a (n+h)*conj (a n)
  have hh (m) (hm : m ∈ T) (n) (hn : n ∈ T) : m-n ∈ H :=
    mem_insert_of_mem (mem_image₂.mpr ⟨m,hm,n,hn,rfl⟩)
  have hb (h n) : n ∈ B h ↔ n ∈ T ∧ n+h ∈ T := by simp [B]
  have hc (h n) : c h n = a (n+h)*conj (a n) := rfl
  have h₀ : 0 ∈ H := mem_insert_self _ _
  have he : B 0 = T := by ext; simp [hb]
  have hec : c 0 = fun n => a n * conj (a n) := by ext; simp [hc]
  have hi := correlation_bound hw hwb hwper hv hvb hdom hh hb a hc
  rw [← sum_erase_add _ _ h₀,he,hec,add_comm] at hi
  refine hi.trans ?_
  rw [add_mul]
  apply add_le_add (diagonal hv hvb T a)
  have h₁ := sum_le_sum (s := H.erase 0) fun h h' =>
    split_bound hp hD hd hv hvb ih hT (mem_erase.mp h').1 (fun n hn => (hb h n).mp hn) (c h)
  rw [← mul_sum] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← coeff_mass hh hb a hc]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)

end LBlock

namespace LBlock

theorem iteration {p : ℝ} (hp : 0 < p) {R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)) ≤ 4*(2:ℝ)^(p/2)))
    (d : ℕ) (hR : 1 < D^d*R)
    {W : ℕ → ℝ → ℝ}
    (hw : ∀ i, Measurable (W i))
    (hwb : ∀ i x, W i x ∈ Set.Icc (0:ℝ) 1)
    (hwper : ∀ i, Function.Periodic (W i) 1)
    (hdom : ∀ i x y, W i x * W i y ≤ W (i+1) (x-y))
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : ∀ i : ℕ, 1 ≤ i → i ≤ d → (∫ x in (0:ℝ)..1, W i x) ≤ u^(2^d : ℕ)) :
    (∀ U : Finset ℤ, (∀ a : ℤ → ℂ, R*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2) ≤
      ∫ x in (0 : ℝ)..1, ‖trig U a x‖ ^ p) → ∀ a : ℤ → ℂ,
      (∫ x in (0:ℝ)..1, (W 0) x * ‖trig U a x‖^2) ≤ (3*u)*(∑ n ∈ U, ‖a n‖ ^ 2)) := by
  induction d generalizing R W u with
  | zero =>
    intro T hT a
    rw [pow_zero,one_mul] at hR
    have h : T = ∅ := not_nonempty_iff_eq_empty.mp (fun ht => hR.not_ge (test_singleton hT ht))
    simp [h,trig]
  | succ d ih =>
    have h₀ : 1 < D^d*(D*R) := by rw [← mul_assoc,← pow_succ]; exact hR
    have h₁ := ih (R := D*R) h₀ (W := fun i => W (i+1)) (fun i => hw _)
      (fun i => hwb _) (fun i => hwper _) (fun i => hdom _)
      (u := u^2) (sq_nonneg u) (pow_le_one₀ hu hu') (by
        intro i hi hi'
        rw [← pow_mul,mul_comm 2,← pow_succ]
        exact hm (i+1) (by omega) (by omega))
    intro T hT a
    have h₂ := step_bound hp hD hd (hw 0) (hwb 0) (hwper 0) (hw 1) (hwb 1)
      (hdom 0) (by positivity : 0 ≤ 3*u^2) h₁ hT a
    have h₃ : (∫ x in (0:ℝ)..1, W 1 x) ≤ u^2 :=
      (hm 1 le_rfl (by omega)).trans (pow_le_pow_of_le_one hu hu'
        (show 2 ≤ 2^(d+1) from Nat.le_self_pow (by omega) _))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact h₂.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (sq_nonneg _))

theorem power_saving {S : Set ℤ} (hS : IsLambda 2 S) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ W : ℕ → ℝ → ℝ,
    (∀ i, Measurable (W i)) → (∀ i x, W i x ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, Function.Periodic (W i) 1) →
    (∀ i x y, W i x * W i y ≤ W (i+1) (x-y)) →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ d → (∫ x in (0:ℝ)..1, W i x) ≤ u^(2^d : ℕ)) →
    ∀ T : Finset ℤ, (T : Set ℤ) ⊆ S → ∀ a : ℤ → ℂ,
      (∫ x in (0:ℝ)..1, (W 0) x * ‖trig T a x‖^2) ≤ 3*u*(∑ n ∈ T, ‖a n‖ ^ 2) := by
  obtain ⟨p,hp,hp',R,hR,h⟩ := positive_lower hS
  obtain ⟨D,hD,hd⟩ := phase_gain hp hp'
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/R) hD
  have hk' : 1 < D^(k+1)*R := (div_lt_iff₀ hR).mp
    (hk.trans_le (pow_le_pow_right₀ hD.le (by omega)))
  refine ⟨k+1,by omega,?_⟩
  intro W hw hwb hwper hdom u hu hu' hm T ht a
  exact iteration hp hD hd _ hk' hw hwb hwper hdom hu hu' hm T (h T ht) a

end LBlock

namespace LBlock

theorem difference_bound {S : Set ℤ} (hS : IsLambda 2 S) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ E : ℕ → Set ℝ, (∀ i, MeasurableSet (E i)) →
    (∀ i x, x+1 ∈ E i ↔ x ∈ E i) →
    (∀ i, ∀ x ∈ E i, ∀ y ∈ E i, x-y ∈ E (i+1)) →
    (∀ i : ℕ, 1 ≤ i → (0:ℝ) ∈ E i) →
      ∀ T : Finset ℤ, (T : Set ℤ) ⊆ S → ∀ a : ℤ → ℂ,
      (∫ x in E 0, ‖trig T a x‖^2 ∂(volume.restrict (Set.Ioc (0:ℝ) 1))) ≤
        3*(volume.restrict (Set.Ioc (0:ℝ) 1)).real (E d)^((↑(2^d : ℕ) : ℝ)⁻¹)*(∑ n ∈ T, ‖a n‖ ^ 2) := by
  classical
  obtain ⟨d,hp',hh⟩ := power_saving hS
  refine ⟨d,hp',?_⟩
  intro E he hp hd hz T ht a
  let W := fun i => (E i).indicator (1 : ℝ → ℝ)
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let u := (μ.real (E d))^((↑(2^d : ℕ) : ℝ)⁻¹)
  have hw (i) : Measurable (W i) := measurable_const.indicator (he i)
  have hwb (i x) : W i x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ E i <;> simp [W,hx]
  have hwper (i) : Function.Periodic (W i) 1 := by
    intro x
    by_cases hx : x ∈ E i <;> simp [W,hp,hx]
  have hdom (i x y) : W i x * W i y ≤ W (i+1) (x-y) := by
    by_cases hx : x ∈ E i
    · by_cases hy : y ∈ E i
      · simp [W,hx,hy,hd i x hx y hy]
      rw [show W i y = 0 from Set.indicator_of_notMem hy _,mul_zero]
      exact (hwb _ _).1
    rw [show W i x = 0 from Set.indicator_of_notMem hx _,zero_mul]
    exact (hwb _ _).1
  have hmn (i : ℕ) : 0 ≤ μ.real (E i) := ENNReal.toReal_nonneg
  have hu : 0 ≤ u := Real.rpow_nonneg (hmn d) _
  have huc : u ≤ 1 := by
    apply Real.rpow_le_one (hmn d) _ (by positivity)
    have hm : μ.real Set.univ = 1 := by
      simp [μ,measureReal_def,Real.volume_Ioc]
    rw [← hm]
    exact measureReal_mono (Set.subset_univ _)
  have hm (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ d) : (∫ x in (0:ℝ)..1, W i x) ≤ u^(2^d : ℕ) := by
    unfold u W
    rw [Real.rpow_inv_natCast_pow (hmn _) (by positivity),
      intervalIntegral.integral_of_le (by norm_num),integral_indicator_one (he i)]
    refine measureReal_mono ?_
    have hmono : ∀ j : ℕ, i ≤ j → E i ⊆ E j := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact Set.Subset.rfl
      | succ j hj ih =>
        intro x hx
        simpa using hd j x (ih hx) 0 (hz j (by omega))
    exact hmono d hi'
  have h := hh W hw hwb hwper hdom u hu huc hm T ht a
  have heq (x) : W 0 x * ‖trig T a x‖^2 =
      (E 0).indicator (fun y => ‖trig T a y‖^2) x := by
    by_cases hx : x ∈ E 0 <;> simp [W,hx]
  simp_rw [heq] at h
  rw [intervalIntegral.integral_of_le (by norm_num),integral_indicator (he 0)] at h
  exact h

end LBlock

namespace LBlock

theorem plane {A B M : ℝ} (hm : 0 ≤ M) (he : M^2 = A^2+B^2) (z : ℂ) :
    A*z.re+B*|z.im| ≤ M*‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,he,Complex.sq_norm,Complex.normSq_apply]
  have h₀ : z.im*z.im = |z.im|^2 := by rw [sq_abs,sq]
  rw [h₀]
  nlinarith only [sq_nonneg (A*|z.im|-B*z.re)]

theorem two_signs {A B M : ℝ} (hm : 0 ≤ M) (he : M^2 = A^2+B^2) (w : ℂ) :
    2*A+2*B*|w.im| ≤ M*(‖1+w‖+‖1-w‖) := by
  have h₁ := plane hm he (1+w)
  have h₂ := plane hm he (1-w)
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,zero_add,zero_sub,abs_neg] at h₁ h₂
  linarith

theorem four_signs_unit {A B M : ℝ} (hm : 0 ≤ M) (he : M^2 = A^2+B^2) (hb : 0 ≤ B) (w : ℂ) :
    4*A+2*B*‖w‖ ≤ M*(‖1+w‖+‖1-w‖+(‖1+Complex.I*w‖+‖1-Complex.I*w‖)) := by
  have h₁ := two_signs hm he w
  have h₂ := two_signs hm he (Complex.I*w)
  rw [Complex.I_mul_im] at h₂
  have hh : ‖w‖ ≤ |w.im|+|w.re| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm,Complex.normSq_apply,add_sq,sq_abs,sq_abs]
    nlinarith [mul_nonneg (abs_nonneg w.im) (abs_nonneg w.re)]
  linarith [mul_le_mul_of_nonneg_left hh hb]

theorem four_signs {A B M : ℝ} (hm : 0 ≤ M) (he : M^2 = A^2+B^2) (hb : 0 ≤ B) (z w : ℂ) :
    4*A*‖z‖+2*B*‖w‖ ≤ M*(‖z+w‖+‖z-w‖+(‖z+Complex.I*w‖+‖z-Complex.I*w‖)) := by
  by_cases hz : z = 0
  · have h : B ≤ M := le_of_sq_le_sq (by nlinarith [sq_nonneg A]) hm
    simp only [hz,norm_zero,zero_add,zero_sub,norm_neg,norm_mul,Complex.norm_I,one_mul,mul_zero]
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg w),mul_nonneg hm (norm_nonneg w)]
  obtain ⟨v,rfl⟩ : ∃ v, w = z*v := ⟨w/z,(mul_div_cancel₀ w hz).symm⟩
  have h := mul_le_mul_of_nonneg_left (four_signs_unit hm he hb v) (norm_nonneg z)
  rw [show z+z*v = z*(1+v) by ring,show z-z*v=z*(1-v) by ring,
    show z+Complex.I*(z*v)=z*(1+Complex.I*v) by ring,
    show z-Complex.I*(z*v)=z*(1-Complex.I*v) by ring]
  simp only [norm_mul]
  linarith only [h]

theorem four_integrals {A B M : ℝ} (hm : 0 ≤ M) (he : M^2 = A^2+B^2) (hb : 0 ≤ B)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {X : ℝ}
    (h₀ : (∫ x in (0:ℝ)..1, ‖f x + g x‖) ≤ X)
    (h₁ : (∫ x in (0:ℝ)..1, ‖f x - g x‖) ≤ X)
    (h₂ : (∫ x in (0:ℝ)..1, ‖f x + Complex.I*g x‖) ≤ X)
    (h₃ : (∫ x in (0:ℝ)..1, ‖f x - Complex.I*g x‖) ≤ X) :
    4*A*(∫ x in (0:ℝ)..1, ‖f x‖)+2*B*(∫ x in (0:ℝ)..1, ‖g x‖) ≤ M*(4*X) := by
  have i₀ := (hf.add hg).norm.intervalIntegrable 0 1 (μ := volume)
  have i₁ := (hf.sub hg).norm.intervalIntegrable 0 1 (μ := volume)
  have i₂ := (hf.add (hg.const_mul Complex.I)).norm.intervalIntegrable 0 1 (μ := volume)
  have i₃ := (hf.sub (hg.const_mul Complex.I)).norm.intervalIntegrable 0 1 (μ := volume)
  have u := (hf.norm.intervalIntegrable 0 1 (μ := volume)).const_mul (4*A)
  have v := (hg.norm.intervalIntegrable 0 1 (μ := volume)).const_mul (2*B)
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (u.add v)
    (((i₀.add i₁).add (i₂.add i₃)).const_mul M) (fun x _ => four_signs hm he hb (f x) (g x))
  rw [intervalIntegral.integral_add u v,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (i₀.add i₁) (i₂.add i₃),
    intervalIntegral.integral_add i₀ i₁,intervalIntegral.integral_add i₂ i₃] at h
  simp only [Pi.add_apply,Pi.sub_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [h₀,h₁,h₂,h₃]) hm)

end LBlock

namespace LBlock

theorem scale_average {g : ℝ → ℝ} (hg : Continuous g)
    (hp : Function.Periodic g 1) {M : ℕ} (hm : 0 < M) :
    (∫ x in (0:ℝ)..1, g (M*x)) = ∫ x in (0:ℝ)..1, g x := by
  have h : (M:ℝ) ≠ 0 := by positivity
  have he := hp.intervalIntegral_add_zsmul_eq (M:ℤ) 0 fun a b => hg.intervalIntegrable a b
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,mul_one] at he
  rw [intervalIntegral.integral_comp_mul_left g h,mul_zero,mul_one,he,smul_eq_mul,
    inv_mul_cancel_left₀ h]

theorem affine_inj {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1)) :
    Function.Injective σ := by
  intro i j hij
  rw [hσ,hσ] at hij
  have := mul_left_cancel₀ (by positivity : (N:ℤ) ≠ 0) hij
  omega

theorem affine_trig {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1))
    (T : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    trig (T.image σ) a x = e N x * trig T (a ∘ σ) ((↑(4*N : ℕ) : ℝ)*x) := by
  have heq (n) : e (σ n) x = e N x * e n ((↑(4*N : ℕ) : ℝ)*x) := by
    rw [he,he,he,← Complex.exp_add,hσ]
    push_cast
    congr 1
    ring
  rw [trig_expand he,sum_image (affine_inj hN hσ).injOn,trig_expand he,mul_sum]
  exact sum_congr rfl (fun i _ => by rw [heq,Function.comp_apply]; ring)

theorem affine_moment {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1)) (T : Finset ℤ) (a : ℤ → ℂ)
    {p : ℝ} (hp : 0 < p) :
    (∫ x in (0:ℝ)..1, ‖trig (T.image σ) a x‖^p) =
    ∫ x in (0:ℝ)..1, ‖trig T (a ∘ σ) x‖^p := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  simp_rw [affine_trig he hN hσ,norm_mul,char_norm he,one_mul]
  exact scale_average (g := fun x => ‖trig T (a ∘ σ) x‖^p)
    ((trig_cont _ _).norm.rpow_const (fun _ => .inr hp.le))
    (fun x => by dsimp; rw [trig_periodic T (a ∘ σ) x]) (M := 4*N) (by positivity)

theorem affine_good {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1)) {T : Finset ℤ} {α : ℝ}
    (h : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖))) :
    (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ (T.image σ), ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig (T.image σ) a x‖)) := by
  intro a
  have h₁ := affine_moment hN hσ T a (by norm_num : (0:ℝ) < 1)
  simp only [Real.rpow_one] at h₁
  rw [h₁,sum_image (affine_inj hN hσ).injOn]
  exact h (a ∘ σ)

theorem quarter {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1))
    (n : ℤ) (k : ℕ) :
    e (σ n) ((k:ℝ)/(4*N)) = Complex.I ^ k := by
  rw [he,hσ]
  push_cast
  have heq : 2*(Real.pi : ℂ)*Complex.I*((N:ℂ)*(4*n+1)*(k/(4*N))) =
      (n*(k:ℤ) : ℤ) * (2*(Real.pi:ℂ)*Complex.I) + (k:ℂ)*((Real.pi:ℂ)/2*Complex.I) := by
    push_cast
    have h₀ : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring
  rw [heq,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_nat_mul,
    Complex.exp_pi_div_two_mul_I,one_mul]

theorem quarter_turn {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1)) (T : Finset ℤ) (a : ℤ → ℂ)
    (x : ℝ) (k : ℕ) :
    trig (T.image σ) a (x+((k:ℝ)/(4*N))) = Complex.I^k * trig (T.image σ) a x := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  rw [trig_expand he,trig_expand he,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨n,_,rfl⟩ := mem_image.mp hj
  rw [char_shift he,quarter he hN hσ n k]
  ring

end LBlock

namespace LBlock

theorem displacement {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (T : Finset ℤ) (a : ℤ → ℂ) (x t : ℝ) :
    ‖trig T a x - trig T a (x+t)‖ ≤ (∑ n ∈ T, ‖1-e n t‖)*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) := by
  rw [trig_expand he,trig_expand he,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  have ha : ‖a n‖ ≤ Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (single_le_sum (fun j _ => sq_nonneg ‖a j‖) hn)
  rw [char_shift he,show a n * e n x - a n * (e n x * e n t) =
    (1-e n t)*(a n*e n x) by ring,norm_mul,norm_mul,char_norm he,mul_one]
  exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

theorem scale_choice (T U : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (σ : ℤ → ℤ), 0 < N ∧ (∀ n, σ n = (N:ℤ)*(4*n+1)) ∧
      Disjoint T (U.image σ) ∧
      (∀ k : ℕ, k < 4 → ∀ (a : ℤ → ℂ) (x : ℝ),
        ‖trig T a x - trig T a (x+((k:ℝ)/(4*N)))‖ ≤ ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  let G (x) := ∑ n ∈ T, ‖1-e n x‖
  have hc : Continuous G :=
    continuous_finsetSum _ (fun n _ => (continuous_const.sub (char_cont he n)).norm)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ + ↑(∑ n ∈ T, n.natAbs))
  have hN' : (1:ℝ)/δ < N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have hn : 0 < N := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/δ) hN')
  let σ := fun n : ℤ => (N:ℤ)*(4*n+1)
  refine ⟨N,σ,hn,fun _ => rfl,?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro j hj he
    obtain ⟨n,_,rfl⟩ := mem_image.mp he
    have h₀ : (∑ i ∈ T, i.natAbs) < N := by
      exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left
        (by positivity : (0:ℝ) ≤ 1/δ)) hN
    have h := (single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hj).trans_lt h₀
    unfold σ at h
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have h₁ : 1 ≤ (4*n+1).natAbs := by omega
    nlinarith
  · intro k hk a x
    apply (displacement he T a x _).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hk' : (k:ℝ) < 4 := by exact_mod_cast hk
    have hs : (k:ℝ)/(4*N) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hN'
      linarith
    have h := hsmall (x := (k:ℝ)/(4*N)) (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
      exact hs)
    have hz : G 0 = 0 := by simp [G,he]
    rw [hz,Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans h.le

end LBlock

namespace LBlock

theorem turn_int {T U : Finset ℤ} {ε : ℝ} {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1))
    (hd : Disjoint T (U.image σ))
    (hs : (∀ k : ℕ, k < 4 → ∀ (a : ℤ → ℂ) (x : ℝ),
        ‖trig T a x - trig T a (x+((k:ℝ)/(4*N)))‖ ≤ ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)))
    (a : ℤ → ℂ) (k : ℕ) (hk : k < 4) :
    (∫ x in (0:ℝ)..1, ‖trig T a x + Complex.I^k*trig (U.image σ) a x‖) ≤
      (∫ x in (0:ℝ)..1, ‖trig (T ∪ U.image σ) a x‖)+ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) := by
  let t := ((k:ℝ)/(4*N))
  let F := fun x => ‖trig (T ∪ U.image σ) a x‖
  have hf : Continuous F := (trig_cont _ _).norm
  have hp : Function.Periodic F 1 :=
    fun x => congrArg norm (trig_periodic _ _ x)
  have ht : (∫ x in (0:ℝ)..1, F (x+t)) = ∫ x in (0:ℝ)..1, F x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1]
    simpa using hp.intervalIntegral_add_eq t 0
  have hi : IntervalIntegrable (fun x => F (x+t)) volume 0 1 :=
    (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hj := (continuous_const (y := ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2))).intervalIntegrable
    0 1 (μ := volume)
  have h₀ (x : ℝ) : ‖trig T a x + Complex.I^k*trig (U.image σ) a x‖ ≤
      F (x+t)+ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) := by
    have he : trig (T ∪ U.image σ) a (x+t) =
        trig T a (x+t)+Complex.I^k*trig (U.image σ) a x := by
      rw [← quarter_turn hN hσ U a x k]
      unfold trig t
      rw [sum_union hd]
    have h := norm_add_le (trig (T ∪ U.image σ) a (x+t)) (trig T a x-trig T a (x+t))
    rw [show trig (T ∪ U.image σ) a (x+t)+(trig T a x-trig T a (x+t)) =
      trig T a x + Complex.I^k*trig (U.image σ) a x by rw [he]; ring] at h
    exact h.trans (add_le_add le_rfl (hs k hk a x))
  have h₁ := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (((trig_cont T a).add ((trig_cont (U.image σ) a).const_mul (Complex.I^k))).norm.intervalIntegrable
      0 1 (μ := volume)) (hi.add hj) (fun x _ => h₀ x)
  rw [intervalIntegral.integral_add hi hj,ht,intervalIntegral.integral_const,sub_zero,one_smul] at h₁
  exact h₁

theorem mix_int {T U : Finset ℤ} {ε : ℝ} {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1))
    (hd : Disjoint T (U.image σ))
    (hs : (∀ k : ℕ, k < 4 → ∀ (a : ℤ → ℂ) (x : ℝ),
        ‖trig T a x - trig T a (x+((k:ℝ)/(4*N)))‖ ≤ ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)))
    (a : ℤ → ℂ) {A B M : ℝ} (hm : 0 ≤ M) (he : M^2 = A^2+B^2) (hb : 0 ≤ B) :
    4*A*(∫ x in (0:ℝ)..1, ‖trig T a x‖)+2*B*(∫ x in (0:ℝ)..1, ‖trig (U.image σ) a x‖) ≤
      M*(4*((∫ x in (0:ℝ)..1, ‖trig (T ∪ U.image σ) a x‖)+ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2))) := by
  refine four_integrals hm he hb (trig_cont _ _) (trig_cont _ _) ?_ ?_ ?_ ?_
  · simpa only [pow_zero,one_mul] using turn_int hN hσ hd hs a 0 (by decide)
  · simpa only [Complex.I_sq,neg_one_mul,sub_eq_add_neg] using turn_int hN hσ hd hs a 2 (by decide)
  · simpa only [pow_one] using turn_int hN hσ hd hs a 1 (by decide)
  · have hi : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
    simpa only [hi,neg_mul,sub_eq_add_neg] using turn_int hN hσ hd hs a 3 (by decide)

end LBlock

namespace LBlock

theorem combine {A B M U V W α ε : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (he : M^2=A^2+B^2) (hε : 0 ≤ ε) (hu : α*A ≤ U) (hv : 2*α*B ≤ V) (hw : 0 ≤ W)
    (h : 4*A*U+2*B*V ≤ M*(4*(W+ε*A))) :
    (α-ε)*M ≤ W := by
  rcases hm.eq_or_lt with hm|hm
  · simpa [← hm] using hw
  have h₀ : A ≤ M := le_of_sq_le_sq (by nlinarith [sq_nonneg B]) hm.le
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb,
    mul_le_mul_of_nonneg_left h₀ (mul_nonneg hm.le hε),congrArg (α*·) he,h]

theorem attach_block {T U : Finset ℤ} {ε : ℝ} {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1))
    (hd : Disjoint T (U.image σ))
    (hs : (∀ k : ℕ, k < 4 → ∀ (a : ℤ → ℂ) (x : ℝ),
        ‖trig T a x - trig T a (x+((k:ℝ)/(4*N)))‖ ≤ ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)))
    {α : ℝ} (hε : 0 ≤ ε) (ht : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)))
    (hu : (∀ a : ℤ → ℂ, (2*α)*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig U a x‖))) :
    (∀ a : ℤ → ℂ, (α-ε)*Real.sqrt (∑ n ∈ (T ∪ U.image σ), ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig (T ∪ U.image σ) a x‖)) := by
  intro a
  have hm : Real.sqrt (∑ n ∈ (T ∪ U.image σ), ‖a n‖ ^ 2)^2 =
      Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)^2 + Real.sqrt (∑ n ∈ (U.image σ), ‖a n‖ ^ 2)^2 := by
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      sum_union hd]
  have hh := mix_int hN hσ hd hs a (Real.sqrt_nonneg _) hm (Real.sqrt_nonneg _)
  exact combine (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hm hε
    (ht a) (affine_good hN hσ hu a)
    (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)) hh

theorem weaken_good {T : Finset ℤ} {α β : ℝ}
    (h : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖))) (hle : β ≤ α) :
    (∀ a : ℤ → ℂ, β*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)) :=
  fun a => (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans (h a)

theorem extend {T U : Finset ℤ} {α β : ℝ} (hβ : β < α)
    (ht : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖))) (hu : (∀ a : ℤ → ℂ, (2*α)*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig U a x‖))) :
    ∃ N : ℕ, 0 < N ∧ ∃ V : Finset ℤ, T ⊆ V ∧
      U.image (fun n => (N:ℤ)*(4*n+1)) ⊆ V ∧
      (∀ a : ℤ → ℂ, β*Real.sqrt (∑ n ∈ V, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig V a x‖)) := by
  obtain ⟨N,σ,hN,hσ,hd,hs⟩ := scale_choice T U (sub_pos.mpr hβ)
  refine ⟨N,hN,T ∪ U.image σ,subset_union_left,?_,?_⟩
  · rw [← funext hσ]
    exact subset_union_right
  exact weaken_good (attach_block hN hσ hd hs (by linarith) ht hu) (by linarith)

end LBlock

namespace LBlock

theorem hereditary {U T : Finset ℤ} {α : ℝ} (h : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)))
    (hu : U ⊆ T) : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig U a x‖)) := by
  intro a
  let b : ℤ → ℂ := fun n => if n ∈ U then a n else 0
  have he : (∑ n ∈ T, ‖b n‖ ^ 2) = ∑ n ∈ U, ‖a n‖ ^ 2 := by
    rw [← sum_subset hu (fun n _ hn => by simp [b,hn])]
    exact sum_congr rfl (fun n hn => by simp [b,hn])
  have he' : trig T b = trig U a := by
    funext x
    unfold trig
    rw [← sum_subset hu (fun n _ hn => by simp [b,hn])]
    exact sum_congr rfl (fun n hn => by simp [b,hn])
  simpa only [he,he'] using h b

theorem chain {T : ℕ → Finset ℤ} {α β : ℝ} (hb : 2*β < α)
    (h : (∀ i, (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ (T i), ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig (T i) a x‖)))) :
    ∃ V : ℕ → Finset ℤ, Monotone V ∧
      (∀ i, (∀ a : ℤ → ℂ, β*Real.sqrt (∑ n ∈ (V i), ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig (V i) a x‖))) ∧
      (∀ i, ∃ N : ℕ, 0 < N ∧ (T i).image (fun n => (N:ℤ)*(4*n+1)) ⊆ V (i+1)) := by
  let P := fun U : Finset ℤ => ∃ b : ℝ, β < b ∧ 2*b ≤ α ∧ (∀ a : ℤ → ℂ, b*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig U a x‖))
  have h₀ : P ∅ := by
    refine ⟨α/2,by linarith,by linarith,?_⟩
    intro a
    simp [trig]
  have hn (i : ℕ) (U : Subtype P) :
      ∃ V : Subtype P, U.val ⊆ V.val ∧ ∃ N : ℕ, 0 < N ∧
        (T i).image (fun n => (N:ℤ)*(4*n+1)) ⊆ V.val := by
    obtain ⟨b,hb',hb'',hu⟩ := U.property
    obtain ⟨N,hN,V,hv,hv',hg⟩ :=
      extend (show (b+β)/2 < b by linarith) hu (weaken_good (h i) hb'')
    exact ⟨⟨V,(b+β)/2,by linarith,by linarith,hg⟩,hv,N,hN,hv'⟩
  choose F hF using hn
  let V : ℕ → Subtype P := Nat.rec (motive := fun _ => Subtype P) ⟨∅,h₀⟩ F
  refine ⟨fun i => (V i).val,monotone_nat_of_le_succ ?_,?_,?_⟩
  · intro i
    exact (hF i (V i)).1
  · intro i
    obtain ⟨b,hb',_,hv⟩ := (V i).property
    exact weaken_good hv hb'.le
  · exact fun i => (hF i (V i)).2

theorem glue {T : ℕ → Finset ℤ} {α β : ℝ} (hb : 2*β < α)
    (h : (∀ i, (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ (T i), ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig (T i) a x‖)))) :
    ∃ S : Set ℤ, (∀ U : Finset ℤ, (U : Set ℤ) ⊆ S → (∀ a : ℤ → ℂ, β*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig U a x‖))) ∧
      (∀ i, ∃ N : ℕ, 0 < N ∧ (↑((T i).image (fun n => (N:ℤ)*(4*n+1))) : Set ℤ) ⊆ S) := by
  obtain ⟨V,hm,hg,hi⟩ := chain hb h
  let S := ⋃ i : ℕ, (V i : Set ℤ)
  refine ⟨S,?_,?_⟩
  · intro U hu
    obtain ⟨I,hI,hsub⟩ := Set.finite_subset_iUnion (t := fun i => (V i : Set ℤ)) U.finite_toSet hu
    obtain ⟨m,hmax⟩ := hI.toFinset.exists_le
    apply hereditary (hg m)
    intro x hx
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp (hsub hx)
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hx
    exact hm (hmax i (hI.mem_toFinset.mpr hi)) hx
  intro i
  obtain ⟨N,hN,hsub⟩ := hi i
  exact ⟨N,hN,fun _ hx => Set.mem_iUnion.mpr ⟨i+1,hsub hx⟩⟩

end LBlock

namespace LBlock

theorem moment_int {p : ℝ} (hp : 0 < p) (T : Finset ℤ) (a : ℤ → ℂ) :
    IntervalIntegrable (fun x => ‖trig T a x‖^p) volume 0 1 :=
  ((trig_cont T a).norm.rpow_const (fun _ => .inr hp.le)).intervalIntegrable _ _

theorem moment_nonneg (p : ℝ) (T : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖^p) :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => by positivity)

theorem lp_nonneg (p : ℝ) (T : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ Lp p (trig T a) :=
  Real.rpow_nonneg (moment_nonneg p T a) _

theorem lp_power {p : ℝ} (hp : 0 < p) (T : Finset ℤ) (a : ℤ → ℂ) :
    Lp p (trig T a)^p = (∫ x in (0:ℝ)..1, ‖trig T a x‖^p) := by
  unfold Lp
  rw [one_div,Real.rpow_inv_rpow (moment_nonneg p T a) hp.ne']

theorem lp_energy (T : Finset ℤ) (a : ℤ → ℂ) :
    Lp 2 (trig T a) = Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) := by
  rw [lp_two,Real.sqrt_eq_rpow]

theorem lp_one (T : Finset ℤ) (a : ℤ → ℂ) :
    Lp 1 (trig T a) = (∫ x in (0:ℝ)..1, ‖trig T a x‖) := by simp [Lp]

theorem lp_scale {p : ℝ} (hp : 0 < p) (T : Finset ℤ) (a : ℤ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    Lp p (trig T (fun n => r*a n)) = r*Lp p (trig T a) := by
  have he (x) : trig T (fun n => r*a n) x = r*trig T a x := by
    unfold trig
    simp only [mul_sum,mul_assoc]
  unfold Lp
  simp_rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)]
  rw [intervalIntegral.integral_const_mul,
    Real.mul_rpow (by positivity) (moment_nonneg p T a),
    one_div,Real.rpow_rpow_inv hr hp.ne']

theorem cutoff {p q t : ℝ} (hq : 0 < q) (hqp : q < p) (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x^q ≤ ε + ε*x^p + K*x^t := by
  let a := ε^q⁻¹
  let b := (1/ε)^((p-q)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hp := hq.trans hqp
  have ha' : a^q = ε := Real.rpow_inv_rpow he.le hq.ne'
  have hb' : b^(p-q) = 1/ε :=
    Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hqp.ne')
  refine ⟨b^q/a^t,by positivity,?_⟩
  intro x hx
  by_cases h₁ : x ≤ a
  · exact (Real.rpow_le_rpow hx h₁ hq.le).trans (by rw [ha']; exact
      (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  by_cases h₂ : b ≤ x
  · have h₃ := Real.rpow_le_rpow hb.le h₂ (by linarith : 0 ≤ p-q)
    rw [hb'] at h₃
    have h₄ : 0 < x := lt_of_not_ge (by linarith)
    have h₅ : x^q ≤ ε*x^p := by
      rw [div_le_iff₀ he] at h₃
      have h := mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hx q)
      rw [← mul_assoc,← Real.rpow_add h₄,add_sub_cancel] at h
      linarith
    exact h₅.trans ((le_add_of_nonneg_left he.le).trans (le_add_of_nonneg_right (by positivity)))
  · have h₃ := Real.rpow_le_rpow hx (le_of_not_ge h₂) hq.le
    have h₄ := Real.rpow_le_rpow ha.le (le_of_not_ge h₁) ht.le
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ b^q/a^t by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h₅
    exact (h₃.trans h₅).trans (le_add_of_nonneg_left (by positivity))

end LBlock

namespace LBlock

theorem change_lower_norm {S : Set ℤ} {p : ℝ} (hS : IsLambda p S)
    {t : ℝ} (ht : 0 < t) :
    ∃ β : ℝ, 0 < β ∧ ∀ T : Finset ℤ, (T : Set ℤ) ⊆ S → ∀ a : ℤ → ℂ,
      β*Lp p (trig T a) ≤ Lp t (trig T a) := by
  obtain ⟨q,hq,hqp,C,hC,h⟩ := hS
  have hp := hq.trans hqp
  let ε := (1/C)^q/4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hcut⟩ := cutoff hq hqp ht he
  let β := (ε/K)^t⁻¹
  have hb : 0 < β := by unfold β; positivity
  refine ⟨β,hb,?_⟩
  intro T hT
  have h₀ (a) (ha : Lp p (trig T a) = 1) : β ≤ Lp t (trig T a) := by
    have h₁ : (1/C)^q ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖^q) := by
      rw [← lp_power hq T a]
      apply Real.rpow_le_rpow (by positivity) _ hq.le
      rw [div_le_iff₀ hC,mul_comm,← ha]
      exact h T hT a
    have h₂ := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (moment_int hq T a) (((continuous_const (y := ε)).intervalIntegrable _ _).add
        ((moment_int hp T a).const_mul ε) |>.add ((moment_int ht T a).const_mul K))
      (fun x _ => hcut _ (norm_nonneg _))
    rw [intervalIntegral.integral_add (((continuous_const (y := ε)).intervalIntegrable _ _).add
          ((moment_int hp T a).const_mul ε)) ((moment_int ht T a).const_mul K),
        intervalIntegral.integral_add ((continuous_const (y := ε)).intervalIntegrable _ _)
          ((moment_int hp T a).const_mul ε),intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,sub_zero,one_smul,
        ← lp_power hp T a,ha,Real.one_rpow,mul_one] at h₂
    apply (Real.rpow_le_rpow_iff hb.le (lp_nonneg _ _ _) ht).mp
    rw [lp_power ht T a]
    unfold β
    rw [Real.rpow_inv_rpow (by positivity) ht.ne',div_le_iff₀ hK]
    have h₃ : 4*ε = (1/C)^q := by unfold ε; ring
    linarith
  intro a
  rcases (lp_nonneg p T a).eq_or_lt with h₁|h₁
  · rw [← h₁,mul_zero]
    exact lp_nonneg _ _ _
  have hi : 0 ≤ (Lp p (trig T a))⁻¹ := (inv_pos.mpr h₁).le
  have h₂ := h₀ (fun n => ((Lp p (trig T a))⁻¹ : ℝ)*a n) (by
    rw [lp_scale hp T a hi,inv_mul_cancel₀ h₁.ne'])
  rw [lp_scale ht T a hi,le_inv_mul_iff₀ h₁,mul_comm] at h₂
  exact h₂

theorem lambda_iff {S : Set ℤ} :
    IsLambda 2 S ↔ ∃ α : ℝ, 0 < α ∧ ∀ T : Finset ℤ, (T : Set ℤ) ⊆ S →
      (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)) := by
  constructor
  · intro h
    obtain ⟨α,hα,hh⟩ := change_lower_norm h (by norm_num : (0:ℝ) < 1)
    exact ⟨α,hα,fun T ht a => by simpa only [lp_energy,lp_one] using hh T ht a⟩
  rintro ⟨α,hα,hh⟩
  refine ⟨1,by norm_num,by norm_num,α⁻¹,by positivity,?_⟩
  intro T ht a
  rw [le_inv_mul_iff₀ hα,lp_energy,lp_one]
  exact hh T ht a

end LBlock

namespace LBlock

theorem test_exponent (j : ℕ) : 2 < (2+1/((j:ℝ)+1)) := by
  exact lt_add_of_pos_right _ (by positivity)

theorem normalise_witness {S : Set ℤ} {r : ℝ} (hr : 2 < r)
    (hn : ¬IsLambda r S) (M : ℝ) (hm : 1 ≤ M) :
    ∃ T : Finset ℤ, (T : Set ℤ) ⊆ S ∧ ∃ a : ℤ → ℂ,
      (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ M < (∫ x in (0:ℝ)..1, ‖trig T a x‖^r) := by
  have hm' : 0 < M := by linarith
  have hr' : 0 < r := by linarith
  have hf : ¬∀ T : Finset ℤ, (T : Set ℤ) ⊆ S → ∀ a : ℤ → ℂ,
      Lp r (trig T a) ≤ M * Lp 2 (trig T a) :=
    fun h => hn ⟨2,by norm_num,hr,M,hm',h⟩
  push Not at hf
  obtain ⟨T,ht,a,ha⟩ := hf
  have h₀ : 0 < Lp 2 (trig T a) := by
    by_contra! h
    have hz := le_antisymm h (lp_nonneg _ _ _)
    have he : (∑ n ∈ T, ‖a n‖ ^ 2) = 0 := by
      have h₁ := lp_power (by norm_num : (0:ℝ) < 2) T a
      rw [hz,Real.zero_rpow (by norm_num)] at h₁
      simpa only [Real.rpow_two,parseval] using h₁.symm
    have h₂ : trig T a = fun _ => 0 := by
      funext x
      unfold trig
      refine sum_eq_zero ?_
      intro n hn
      have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖a j‖)).mp he n hn
      have heq : a n = 0 := norm_eq_zero.mp (by nlinarith)
      rw [heq,zero_mul]
    rw [hz,h₂,mul_zero] at ha
    simp [Lp,Real.zero_rpow hr'.ne',Real.zero_rpow (inv_ne_zero hr'.ne')] at ha
  let b := fun n => ((Lp 2 (trig T a))⁻¹ : ℝ)*a n
  have h₁ : Lp 2 (trig T b) = 1 := by
    unfold b
    rw [lp_scale (by norm_num : (0:ℝ) < 2) T a (inv_pos.mpr h₀).le,
      inv_mul_cancel₀ h₀.ne']
  have h₂ : M < Lp r (trig T b) := by
    unfold b
    rw [lp_scale hr' T a (inv_pos.mpr h₀).le,lt_inv_mul_iff₀ h₀,mul_comm]
    exact ha
  refine ⟨T,ht,b,?_,?_⟩
  · have h₃ := lp_power (by norm_num : (0:ℝ) < 2) T b
    rw [h₁,Real.one_rpow] at h₃
    simpa only [Real.rpow_two,parseval] using h₃.symm
  rw [← lp_power hr' T b]
  exact h₂.trans_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (hm.trans h₂.le) (by linarith : (1:ℝ) ≤ r))

theorem finite_necessary {S : Set ℤ} (hS : IsTrueLambda 2 S) :
    ∃ α : ℝ, 0 < α ∧ ∀ j : ℕ, ∃ T : Finset ℤ,
    (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)) ∧
    ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ (j : ℝ) <
        (∫ x in (0:ℝ)..1, ‖trig T a x‖^(2+1/((j:ℝ)+1))) := by
  obtain ⟨α,hα,h⟩ := lambda_iff.mp hS.1
  refine ⟨α,hα,?_⟩
  intro j
  have hp := test_exponent j
  obtain ⟨T,ht,a,ha,h₀⟩ := normalise_witness hp (hS.2 _ hp) (j+1) (by simp)
  exact ⟨T,h T ht,a,ha,lt_trans (by linarith : (j:ℝ) < j+1) h₀⟩

end LBlock

namespace LBlock

theorem compare_moment {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    (T : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖trig T a x‖^p) ≤ 1 + (∫ x in (0:ℝ)..1, ‖trig T a x‖^r) := by
  have h₀ (x : ℝ) (hx : 0 ≤ x) : x^p ≤ 1 + x^r := by
    rcases le_total x 1 with h|h
    · exact (Real.rpow_le_one hx h hp.le).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h hpr).trans (le_add_of_nonneg_left zero_le_one)
  have hi := (continuous_const (y := (1:ℝ))).intervalIntegrable 0 1 (μ := volume)
  have hj := moment_int (hp.trans_le hpr) T a
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (moment_int hp T a)
    (hi.add hj) (fun _ _ => h₀ _ (norm_nonneg _))
  rwa [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const,sub_zero,one_smul] at hh

theorem all_fail {S : Set ℤ}
    (h : ∀ j : ℕ, ∃ T : Finset ℤ, (T : Set ℤ) ⊆ S ∧ ∃ a : ℤ → ℂ,
      (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ (j : ℝ) <
        (∫ x in (0:ℝ)..1, ‖trig T a x‖^(2+1/((j:ℝ)+1)))) :
    ∀ r : ℝ, 2 < r → ¬ IsLambda r S := by
  intro r hr hS
  obtain ⟨β,hb,hh⟩ := change_lower_norm hS (by norm_num : (0:ℝ) < 2)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (by linarith : 0 < r-2)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 + (1/β)^r)
  let j := max n m
  have h₀ : (2+1/((j:ℝ)+1)) ≤ r := by
    have h₁ : (n:ℝ) ≤ j := by exact_mod_cast le_max_left n m
    have hi : (1:ℝ)/(j+1) ≤ 1/(n+1) := by gcongr
    linarith
  have hj : 1 + (1/β)^r < (j:ℝ) := hm.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨T,hT,a,ha,hj'⟩ := h j
  have h₁ := hh T hT a
  rw [lp_energy,ha,Real.sqrt_one] at h₁
  have h₂ : Lp r (trig T a) ≤ 1/β := by
    rw [le_div_iff₀ hb,mul_comm]; exact h₁
  have h₃ : 0 < r := by linarith
  have h₄ := Real.rpow_le_rpow (lp_nonneg _ _ _) h₂ h₃.le
  rw [lp_power h₃] at h₄
  have hp : 0 < (2+1/((j:ℝ)+1)) := by positivity
  exact (hj.trans hj').not_ge ((compare_moment hp h₀ T a).trans (by linarith))

theorem transport {N : ℕ} (hN : 0 < N)
    {σ : ℤ → ℤ} (hσ : ∀ n, σ n = (N:ℤ)*(4*n+1)) (T : Finset ℤ) (a : ℤ → ℂ)
    {j : ℕ} (h : (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ (j : ℝ) <
        (∫ x in (0:ℝ)..1, ‖trig T a x‖^(2+1/((j:ℝ)+1)))) :
    ∃ b : ℤ → ℂ, (∑ n ∈ (T.image σ), ‖b n‖ ^ 2) = 1 ∧ (j : ℝ) <
        (∫ x in (0:ℝ)..1, ‖trig (T.image σ) b x‖^(2+1/((j:ℝ)+1))) := by
  let b := a ∘ Function.invFun σ
  have hi := affine_inj hN hσ
  have hb : b ∘ σ = a := funext fun i => congrArg a (Function.leftInverse_invFun hi i)
  have he (n) : b (σ n) = a n := congrFun hb n
  refine ⟨b,?_,?_⟩
  · rw [sum_image hi.injOn]
    simp_rw [he]
    exact h.1
  rw [affine_moment hN hσ _ _ (by positivity),hb]
  exact h.2

theorem finite_criterion :
    (∃ S : Set ℤ, IsTrueLambda 2 S) ↔
    (∃ α : ℝ, 0 < α ∧ ∀ j : ℕ, ∃ T : Finset ℤ,
    (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)) ∧
    ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ (j : ℝ) <
        (∫ x in (0:ℝ)..1, ‖trig T a x‖^(2+1/((j:ℝ)+1)))) := by
  constructor
  · rintro ⟨S,hS⟩
    exact finite_necessary hS
  rintro ⟨α,hα,h⟩
  choose T ht hw using h
  obtain ⟨S,hS,hi⟩ := glue (show 2*(α/4) < α by linarith) ht
  refine ⟨S,lambda_iff.mpr ⟨α/4,by positivity,hS⟩,all_fail ?_⟩
  intro j
  obtain ⟨N,hN,hn⟩ := hi j
  obtain ⟨a,ha⟩ := hw j
  exact ⟨_,hn,transport hN (fun _ => rfl) _ a ha⟩

end LBlock

namespace LBlock

theorem sample_integral {N : ℕ} (hn : 0 < N)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0:ℝ)..1/N, (∑ k ∈ range N, g ((k:ℝ)/N+t))) =
      ∫ x in (0:ℝ)..1, g x := by
  have h : (N:ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℕ) t => g ((k:ℝ)/N+t))
    (fun k _ => (hg.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)]
  have he := intervalIntegral.sum_integral_adjacent_intervals (n := N)
    (a := fun k => (k:ℝ)/N) (f := g) (μ := volume)
    (fun k _ => hg.intervalIntegrable _ _)
  rw [Nat.cast_zero,zero_div,div_self h] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_comp_add_left,add_zero,Nat.cast_add,Nat.cast_one,add_div]

theorem rotate {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))) (T : Finset ℤ) (a : ℤ → ℂ) (x t : ℝ) :
    trig T a (x+t) = trig T (fun n => a n * e n t) x := by
  rw [trig_expand he,trig_expand he]
  exact sum_congr rfl fun n _ => by rw [char_shift he]; ring

theorem grid_to_continuous {N : ℕ} (hn : 0 < N) {T : Finset ℤ} {α : ℝ}
    (h : (∀ a : ℤ → ℂ, N*(α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖))) :
    (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖)) := by
  intro a
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  have ht (t : ℝ) : N*(α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N+t)‖) := by
    have hh := h (fun n => a n * e n t)
    simp only [norm_mul,char_norm he,mul_one] at hh
    simp_rw [rotate he T a _ t]
    exact hh
  rw [← sample_integral hn (g := fun x => ‖trig T a x‖) (trig_cont T a).norm]
  have hi : Continuous (fun t : ℝ => (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N+t)‖)) :=
    continuous_finsetSum _ fun _ _ => (trig_cont T a).norm.comp (continuous_const.add continuous_id)
  have hh := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 1/N)
    (continuous_const.intervalIntegrable 0 (1/(N:ℝ)) (μ := volume))
    (hi.intervalIntegrable _ _) (fun t _ => ht t)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_div,
    inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)] at hh
  simpa only [one_div] using hh

end LBlock

namespace LBlock

theorem phase_short {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))))
    {N : ℕ} (hn : 0 < N) {n : ℤ} (hn' : 2*|(n:ℝ)| < N) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1/(64*(N:ℝ)))) : ‖1-e n t‖ ≤ 1/16 := by
  rw [norm_sub_rev,he,show 2 * Real.pi * Complex.I * ((n : ℂ) * (t : ℂ)) =
    Complex.I * ((2*Real.pi*(n:ℝ)*t:ℝ):ℂ) by push_cast; ring]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),
    abs_of_nonneg ht.1]
  have h₁ : 2*Real.pi*|(n:ℝ)| ≤ 4*N := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (n:ℝ))]
  have h₂ := (le_div_iff₀ (by positivity : (0:ℝ) < 64*N)).mp ht.2
  have h₃ := mul_le_mul_of_nonneg_right h₁ ht.1
  linarith

theorem triangle_rpow {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3) (z w : ℂ) :
    ‖z‖^p ≤ 8 * (‖w‖^p + ‖z-w‖^p) := by
  have hp₀ : 0 ≤ p := by linarith
  have hh : (2:ℝ)^p ≤ 8 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp'
    norm_num at h
    exact h
  have h := norm_le_insert' z w
  rcases le_total ‖z-w‖ ‖w‖ with h₁|h₁
  · have h₂ := Real.rpow_le_rpow (norm_nonneg z)
      (by linarith : ‖z‖ ≤ 2*‖w‖) hp₀
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h₂
    exact h₂.trans (mul_le_mul hh (le_add_of_nonneg_right (by positivity))
      (by positivity) (by norm_num))
  · have h₂ := Real.rpow_le_rpow (norm_nonneg z)
      (by linarith : ‖z‖ ≤ 2*‖z-w‖) hp₀
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h₂
    exact h₂.trans (mul_le_mul hh (le_add_of_nonneg_left (by positivity))
      (by positivity) (by norm_num))

theorem bounded_grid {N : ℕ} {p : ℝ} (hp : 0 < p) (T : Finset ℤ) (a : ℤ → ℂ)
    (ha : (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1) :
    (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) ≤ N*((T.card:ℝ)^p) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  suffices h : (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) ≤ ∑ _k ∈ range N, (T.card:ℝ)^p by
    simpa only [sum_const,card_range,nsmul_eq_mul] using h
  refine sum_le_sum fun k _ => Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
  rw [trig_expand he]
  refine (norm_sum_le _ _).trans ?_
  have hh (n) (hn : n ∈ T) : ‖a n * e n ((k:ℝ)/N)‖ ≤ 1 := by
    rw [norm_mul,char_norm he,mul_one]
    have h := (single_le_sum (fun i _ => sq_nonneg ‖a i‖) hn).trans ha
    nlinarith
  simpa using sum_le_sum hh

end LBlock

namespace LBlock

theorem near_maximum {p : ℝ} (hp : 0 < p) {N : ℕ} {T : Finset ℤ} {A : ℝ}
    (hA : 0 ≤ A) {b : ℤ → ℂ} (hb : (∑ n ∈ T, ‖b n‖ ^ 2) ≤ 1)
    (h : 2*A < (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p)) :
    ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧ ∃ W : ℝ, A < W ∧
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) = W ∧ (∀ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) ≤ 1 → (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p) ≤ 2*W) := by
  let V := {y : ℝ | ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) = y}
  have hu : BddAbove V := by
    refine ⟨N*((T.card:ℝ)^p),?_⟩
    rintro y ⟨a,ha,rfl⟩
    exact bounded_grid hp T a ha
  have h₀ : (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p) ∈ V := ⟨b,hb,rfl⟩
  have h₁ := h.trans_le (le_csSup hu h₀)
  obtain ⟨W,⟨a,ha,he⟩,hw⟩ := exists_lt_of_lt_csSup (s := V)
    ⟨_,h₀⟩ (by linarith : sSup V/2 < sSup V)
  refine ⟨a,ha,W,by linarith,he,?_⟩
  intro c hc
  exact (le_csSup hu (show (∑ k ∈ range N, ‖trig T c ((k:ℝ)/N)‖^p) ∈ V from ⟨c,hc,rfl⟩)).trans (by linarith)

theorem grid_error {p : ℝ} (hp : 2 ≤ p) {N : ℕ} (hn : 0 < N)
    {T : Finset ℤ} (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N) {W : ℝ}
    (hh : (∀ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) ≤ 1 → (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p) ≤ 2*W)) {a : ℤ → ℂ} (ha : (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1)
    {t : ℝ} (hs : t ∈ Set.Icc 0 (1/(64*(N:ℝ)))) :
    256*(∑ k ∈ range N, ‖trig T a ((k:ℝ)/N) - trig T a ((k:ℝ)/N+t)‖^p) ≤ 2*W := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  let b (n) := (16:ℂ)*(a n*(1-e n t))
  have hb : (∑ n ∈ T, ‖b n‖ ^ 2) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) ha
    intro n h
    have h₀ := phase_short he hn (ht n h) hs
    have h₁ : ‖b n‖ ≤ ‖a n‖ := by
      unfold b
      rw [norm_mul,norm_mul,show ‖(16:ℂ)‖ = 16 by norm_num]
      nlinarith [mul_le_mul_of_nonneg_left h₀ (norm_nonneg (a n))]
    exact pow_le_pow_left₀ (norm_nonneg _) h₁ _
  have hbt (x : ℝ) : trig T b x = 16 * (trig T a x - trig T a (x+t)) := by
    rw [trig_expand he,trig_expand he,trig_expand he,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun n _ => by unfold b; rw [char_shift he]; ring
  refine le_trans ?_ (hh b hb)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro k _
  rw [hbt,norm_mul,show ‖(16:ℂ)‖ = 16 by norm_num,
    Real.mul_rpow (by norm_num) (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (show (256:ℝ) = 16^(2:ℝ) by norm_num).le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)

end LBlock

namespace LBlock

theorem grid_cont {p : ℝ} (hp : 0 < p) (N : ℕ) (T : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (fun t : ℝ => (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N+t)‖^p)) :=
  continuous_finsetSum _ fun _ _ =>
    ((trig_cont T a).norm.rpow_const fun _ => .inr hp.le).comp
      (continuous_const.add continuous_id)

theorem grid_near {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ} (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N)
    {W : ℝ} (hh : (∀ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) ≤ 1 → (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p) ≤ 2*W)) {a : ℤ → ℂ} (ha : (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1)
    (he : (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) = W)
    {t : ℝ} (hs : t ∈ Set.Icc 0 (1/(64*(N:ℝ)))) :
    W/16 ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N+t)‖^p) := by
  have h₀ := grid_error hp hn ht hh ha hs
  have h₁ : 0 ≤ W := he ▸ show 0 ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) by positivity
  have h₂ := sum_le_sum (s := range N) fun k _ =>
    triangle_rpow hp hp' (trig T a ((k:ℝ)/N)) (trig T a ((k:ℝ)/N+t))
  rw [he,← mul_sum,sum_add_distrib] at h₂
  linarith

theorem sample_upper {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ} (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N)
    {W : ℝ} (hh : (∀ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) ≤ 1 → (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p) ≤ 2*W)) {a : ℤ → ℂ} (ha : (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1)
    (he : (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) = W) :
    W ≤ 1024*N*(∫ x in (0:ℝ)..1, ‖trig T a x‖^p) := by
  have hp₀ : 0 < p := by linarith
  have hi := grid_cont hp₀ N T a
  have h₁ := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 1/(64*N))
    (continuous_const.intervalIntegrable _ _ (μ := volume)) (hi.intervalIntegrable _ _)
    (fun _ hs => grid_near hp hp' hn ht hh ha he hs)
  have h₂ := intervalIntegral.integral_mono_interval (le_refl (0:ℝ))
    (by positivity : (0:ℝ) ≤ 1/(64*N))
    (show (1:ℝ)/(64*N) ≤ 1/N by
      apply one_div_le_one_div_of_le (by positivity); linarith)
    (Filter.Eventually.of_forall (fun _ => by change 0 ≤ _; positivity))
    (hi.intervalIntegrable 0 (1/N) (μ := volume))
  have h₃ := h₁.trans h₂
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_div,inv_mul_le_iff₀
    (by positivity : (0:ℝ) < 64*N)] at h₃
  rw [← sample_integral hn (g := fun x => ‖trig T a x‖^p)
    ((trig_cont T a).norm.rpow_const (fun _ => .inr hp₀.le))]
  linarith

end LBlock

namespace LBlock

theorem rescale {p : ℝ} (hp : 0 < p) {A : ℝ} (hA : 0 ≤ A)
    {T : Finset ℤ} {a : ℤ → ℂ} (ha : (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1)
    (h : A < (∫ x in (0:ℝ)..1, ‖trig T a x‖^p)) :
    ∃ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) = 1 ∧ A < (∫ x in (0:ℝ)..1, ‖trig T b x‖^p) := by
  have hm : 0 < (∑ n ∈ T, ‖a n‖ ^ 2) := by
    have hm₀ : 0 ≤ (∑ n ∈ T, ‖a n‖ ^ 2) := by positivity
    by_contra! he
    have hz : trig T a = fun _ => 0 := by
      funext x
      unfold trig
      refine sum_eq_zero ?_
      intro n hn
      have hh := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖a i‖)).mp
        (le_antisymm he hm₀) n hn
      have h₁ : a n = 0 := norm_eq_zero.mp (by nlinarith)
      rw [h₁,zero_mul]
    rw [hz] at h
    simp [Real.zero_rpow hp.ne'] at h
    linarith
  have h₀ : 0 < Lp 2 (trig T a) := by rw [lp_energy]; positivity
  have h₁ : 1 ≤ (Lp 2 (trig T a))⁻¹ := by
    apply one_le_inv₀ h₀ |>.mpr
    rw [lp_energy]
    exact Real.sqrt_le_one.mpr ha
  let b := fun n => ((Lp 2 (trig T a))⁻¹ : ℝ)*a n
  have h₂ : Lp 2 (trig T b) = 1 := by
    unfold b
    rw [lp_scale (by norm_num : (0:ℝ) < 2) T a (inv_pos.mpr h₀).le,
      inv_mul_cancel₀ h₀.ne']
  refine ⟨b,?_,?_⟩
  · have h₃ := lp_power (by norm_num : (0:ℝ) < 2) T b
    rw [h₂,Real.one_rpow] at h₃
    simpa only [Real.rpow_two,parseval] using h₃.symm
  · refine h.trans_le ?_
    rw [← lp_power hp,← lp_power hp T b,show Lp p (trig T b) =
      (Lp 2 (trig T a))⁻¹ * Lp p (trig T a) from
        lp_scale hp T a (inv_pos.mpr h₀).le]
    exact Real.rpow_le_rpow (lp_nonneg _ _ _)
      (le_mul_of_one_le_left (lp_nonneg _ _ _) h₁) hp.le

theorem test_upper (j : ℕ) : (2+1/((j:ℝ)+1)) ≤ 3 := by
  have hh : (1:ℝ)/(j+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; simp
  linarith

theorem cyclic_sufficient (h : ∃ α : ℝ, 0 < α ∧ ∀ j : ℕ, ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
    (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
    (∀ a : ℤ → ℂ, N*(α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
    ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ 2048*(N:ℝ)*(j:ℝ) <
        (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :
    ∃ S : Set ℤ, IsTrueLambda 2 S := by
  obtain ⟨α,hα,h⟩ := h
  refine finite_criterion.mpr ⟨α,hα,?_⟩
  intro j
  obtain ⟨N,hn,T,hT,ht,b,hb,hb'⟩ := h j
  refine ⟨T,grid_to_continuous hn ht,?_⟩
  have hp := test_exponent j
  have hp' := test_upper j
  have hp₀ : 0 < (2+1/((j:ℝ)+1)) := by linarith
  obtain ⟨a,ha,W,hw,he,hh⟩ := near_maximum (N := N) hp₀
    (by positivity : (0:ℝ) ≤ 1024*N*j) hb.le
    (by linarith : 2*(1024*(N:ℝ)*j) < (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))))
  have h₀ := sample_upper hp.le hp' hn hT hh ha he
  exact rescale hp₀ (by positivity) ha
    (lt_of_mul_lt_mul_left (hw.trans_le h₀) (by positivity))

end LBlock

namespace LBlock

theorem fine_grid (T : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ N : ℕ, R ≤ N → 0 < N ∧ (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      ∀ t ∈ Set.Icc (0:ℝ) (1/N), ∀ (a : ℤ → ℂ) (x : ℝ),
        ‖trig T a x - trig T a (x+t)‖ ≤ ε*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  let G (x) := ∑ n ∈ T, ‖1-e n x‖
  have hc : Continuous G :=
    continuous_finsetSum _ (fun n _ => (continuous_const.sub (char_cont he n)).norm)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  obtain ⟨R,hR⟩ := exists_nat_gt (1/δ + 2*(∑ n ∈ T, |(n:ℝ)|))
  refine ⟨R,?_⟩
  intro N hn
  have hN := hR.trans_le (Nat.cast_le (α := ℝ) |>.mpr hn)
  have hN' : (1:ℝ)/δ < N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have hp : 0 < N := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/δ) hN')
  refine ⟨hp,?_,?_⟩
  · intro n ht
    have hh := single_le_sum (f := fun i : ℤ => |(i:ℝ)|) (fun i _ => abs_nonneg _) ht
    linarith [show 0 < 1/δ by positivity]
  · intro t ht a x
    apply (displacement he T a x _).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hs : t < δ := ht.2.trans_lt (by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hN'
      linarith)
    have h := hsmall (x := t) (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact hs)
    have hz : G 0 = 0 := by simp [G,he]
    rw [hz,Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans h.le

theorem cell_ceiling {N : ℕ} (hn : 0 < N) {g : ℝ → ℝ} (hg : Continuous g)
    {A : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) (1/N), (∑ k ∈ range N, g ((k:ℝ)/N+t)) ≤ A) :
    N*(∫ x in (0:ℝ)..1, g x) ≤ A := by
  have hi : Continuous (fun t : ℝ => (∑ k ∈ range N, g ((k:ℝ)/N+t))) :=
    continuous_finsetSum _ fun _ _ => hg.comp (continuous_const.add continuous_id)
  have hh := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 1/N)
    (hi.intervalIntegrable _ _ (μ := volume)) (continuous_const.intervalIntegrable _ _) h
  rwa [sample_integral hn hg,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_div,
    le_inv_mul_iff₀ (by positivity : (0:ℝ) < N)] at hh

theorem continuous_to_grid {T : Finset ℤ} {α : ℝ} (hα : 0 < α)
    (h : (∀ a : ℤ → ℂ, α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) ≤ (∫ x in (0:ℝ)..1, ‖trig T a x‖))) :
    ∃ R : ℕ, ∀ N : ℕ, R ≤ N → 0 < N ∧ (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*((α/2)*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) := by
  obtain ⟨R,hR⟩ := fine_grid T (half_pos hα)
  refine ⟨R,?_⟩
  intro N hn
  obtain ⟨hp,hT,hh⟩ := hR N hn
  refine ⟨hp,hT,?_⟩
  intro a
  have h₀ : N*(∫ x in (0:ℝ)..1, ‖trig T a x‖) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖) + N*(α/2*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) := by
    apply cell_ceiling hp (g := fun x => ‖trig T a x‖) (trig_cont T a).norm
    intro t ht
    have h₁ (k : ℕ) (_ : k ∈ range N) :
        ‖trig T a ((k:ℝ)/N+t)‖ ≤ ‖trig T a ((k:ℝ)/N)‖ + α/2*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2) := by
      have h₂ := hh t ht a ((k:ℝ)/N)
      rw [norm_sub_rev] at h₂
      exact (norm_le_insert' _ _).trans (add_le_add_right h₂ _)
    simpa only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] using sum_le_sum h₁
  have h₁ := mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg (α := ℝ) N)
  linarith

end LBlock

namespace LBlock

theorem large_grid {N : ℕ} (hn : 0 < N) {p : ℝ} (hp : 0 < p)
    {T : Finset ℤ} {a : ℤ → ℂ} (ha : (∑ n ∈ T, ‖a n‖ ^ 2) = 1) {A : ℝ}
    (h : A < (∫ x in (0:ℝ)..1, ‖trig T a x‖^p)) :
    ∃ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) = 1 ∧ N*A < (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^p) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  by_contra! hh
  apply (mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < N)).not_ge
  apply cell_ceiling hn (g := fun x => ‖trig T a x‖^p)
    ((trig_cont T a).norm.rpow_const fun _ => .inr hp.le)
  intro t _
  simp_rw [rotate he T a _ t]
  apply hh
  simpa only [norm_mul,char_norm he,mul_one] using ha

theorem cyclic_necessary {S : Set ℤ} (hS : IsTrueLambda 2 S) :
    ∃ α : ℝ, 0 < α ∧ ∀ j : ℕ, ∃ T : Finset ℤ, ∃ R : ℕ,
    ∀ N : ℕ, R ≤ N → 0 < N ∧ (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
    (∀ a : ℤ → ℂ, N*(α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
    ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ 2048*(N:ℝ)*(j:ℝ) <
        (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))) := by
  obtain ⟨α,hα,h⟩ := lambda_iff.mp hS.1
  refine ⟨α/2,half_pos hα,?_⟩
  intro j
  have hp := test_exponent j
  obtain ⟨T,ht,a,ha,h₀⟩ := normalise_witness hp (hS.2 _ hp) (2048*j+1)
    (by linarith [show (0:ℝ) ≤ 2048*j by positivity])
  obtain ⟨R,hR⟩ := continuous_to_grid hα (h T ht)
  refine ⟨T,R,?_⟩
  intro N hn
  obtain ⟨hn',hT,hh⟩ := hR N hn
  refine ⟨hn',hT,hh,?_⟩
  obtain ⟨b,hb,hb'⟩ := large_grid hn' (by linarith : 0 < (2+1/((j:ℝ)+1))) ha
    ((show (2048:ℝ)*j < 2048*j+1 by linarith).trans h₀)
  exact ⟨b,hb,by linarith⟩

theorem cyclic_criterion :
    (∃ S : Set ℤ, IsTrueLambda 2 S) ↔
    (∃ α : ℝ, 0 < α ∧ ∀ j : ℕ, ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
    (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
    (∀ a : ℤ → ℂ, N*(α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
    ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 ∧ 2048*(N:ℝ)*(j:ℝ) <
        (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) := by
  refine ⟨?_,cyclic_sufficient⟩
  rintro ⟨S,hS⟩
  obtain ⟨α,hα,h⟩ := cyclic_necessary hS
  refine ⟨α,hα,?_⟩
  intro j
  obtain ⟨T,R,hR⟩ := h j
  obtain ⟨hn,hh⟩ := hR R le_rfl
  exact ⟨R,hn,T,hh⟩

end LBlock

namespace LBlock

theorem phase_grid {p : ℝ} {R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^p + ‖1-z‖^p + (‖1+Complex.I*z‖^p + ‖1-Complex.I*z‖^p)) ≤ 4*(2:ℝ)^(p/2)))
    {T U : Finset ℤ} {h : ℤ} {N : ℕ}
    (hu : ∀ n ∈ U, n ∈ T ∧ n+h ∈ T) (hs : ∀ n ∈ U, n+h ∉ U)
    (hT : (∀ a : ℤ → ℂ, N*(R*(∑ n ∈ T, ‖a n‖ ^ 2)^(p/2)) ≤
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p))) : (∀ a : ℤ → ℂ, N*(D*R*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2)) ≤
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p)) := by
  intro a
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  let F (z : ℂ) (k : ℕ) := ‖1+z*e h ((k:ℝ)/N)‖^p * ‖trig U a ((k:ℝ)/N)‖^p
  have h₀ (z : ℂ) (hz : ‖z‖ = 1) :
      N*(R*((2:ℝ)^(p/2)*(∑ n ∈ U, ‖a n‖ ^ 2)^(p/2))) ≤ ∑ k ∈ range N, F z k := by
    obtain ⟨b,hb,hb'⟩ := duplicate he hu hs a hz
    have hh := hT b
    rw [hb,Real.mul_rpow (by positivity) (by positivity)] at hh
    simp_rw [hb',norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hh
    exact hh
  have h₁ : D*((∑ k ∈ range N, F 1 k)+(∑ k ∈ range N, F (-1) k)+
      ((∑ k ∈ range N, F Complex.I k)+(∑ k ∈ range N, F (-Complex.I) k))) ≤
      4*(2:ℝ)^(p/2)*(∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p) := by
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro k _
    have hh := mul_le_mul_of_nonneg_right (hd _ (char_norm he h ((k:ℝ)/N)))
      (show 0 ≤ ‖trig U a ((k:ℝ)/N)‖^p by positivity)
    simp only [F,one_mul,neg_mul,← sub_eq_add_neg] at hh ⊢
    linarith only [hh]
  have h₂ := add_le_add (add_le_add (h₀ 1 (by simp)) (h₀ (-1) (by simp)))
    (add_le_add (h₀ Complex.I (by simp)) (h₀ (-Complex.I) (by simp)))
  apply le_of_mul_le_mul_left _ (show 0 < 4*(2:ℝ)^(p/2) by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D by linarith)]

theorem grow_grid {R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^(1:ℝ) + ‖1-z‖^(1:ℝ) + (‖1+Complex.I*z‖^(1:ℝ) + ‖1-Complex.I*z‖^(1:ℝ))) ≤ 4*(2:ℝ)^((1:ℝ)/2)))
    {T U : Finset ℤ} {h : ℤ} {N : ℕ}
    (hu : ∀ n ∈ U, n ∈ T ∧ n+h ∈ T) (hs : ∀ n ∈ U, n+h ∉ U)
    (hT : (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖))) : (∀ a : ℤ → ℂ, N*(D*R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖)) := by
  have h₀ : (∀ a : ℤ → ℂ, N*(R*(∑ n ∈ T, ‖a n‖ ^ 2)^((1:ℝ)/2)) ≤
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(1:ℝ))) := by
    simpa only [Real.rpow_one,← Real.sqrt_eq_rpow] using hT
  simpa only [Real.rpow_one,← Real.sqrt_eq_rpow] using phase_grid (p := 1) hD hd hu hs h₀

end LBlock

namespace LBlock

theorem higher_tests {S : Set ℤ} (hS : IsTrueLambda 2 S) :
    ∃ R : ℝ, 0 < R ∧ (∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) := by
  obtain ⟨α,hα,h⟩ := lambda_iff.mp hS.1
  refine ⟨α/2,half_pos hα,?_⟩
  intro j A hA
  have hp := test_exponent j
  obtain ⟨T,ht,a,ha,h₀⟩ := normalise_witness hp (hS.2 _ hp) A hA
  obtain ⟨N,hN⟩ := continuous_to_grid hα (h T ht)
  obtain ⟨hn,hT,hh⟩ := hN N le_rfl
  obtain ⟨b,hb,hb'⟩ := large_grid hn (by linarith : 0 < (2+1/((j:ℝ)+1))) ha h₀
  exact ⟨N,hn,T,hT,hh,b,hb.le,hb'⟩

theorem grid_singleton {N : ℕ} (hn : 0 < N) {R : ℝ} {T : Finset ℤ}
    (h : (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖))) (ht : T.Nonempty) : R ≤ 1 := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  obtain ⟨n,hn'⟩ := ht
  let a : ℤ → ℂ := fun j => if j = n then 1 else 0
  have hm : (∑ n ∈ T, ‖a n‖ ^ 2) = 1 := by
    rw [sum_eq_single_of_mem n hn' (fun j _ hj => by simp [a,hj])]
    simp [a]
  have hx (x) : ‖trig T a x‖ = 1 := by
    rw [trig_expand he,sum_eq_single_of_mem n hn' (fun j _ hj => by simp [a,hj])]
    simp [a,char_norm he]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
  simpa only [hm,hx,Real.sqrt_one,mul_one,sum_const,card_range,nsmul_eq_mul] using h a

theorem threshold {D : ℝ} (hD : 1 < D) {α : ℝ} (hα : 0 < α)
    (h : ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*(α*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :
    ∃ R : ℝ, 0 < R ∧ (∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) ∧
      ¬(∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*(D*R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) := by
  by_contra hf
  have hD₀ : 0 < D := by linarith
  have hi (n : ℕ) : ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*((D^n*α)*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using h
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact not_not.mp (fun hh => hf ⟨D^n*α,by positivity,ih,hh⟩)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/α) hD
  obtain ⟨N,hN,T,_,hT,a,_,ha⟩ := hi n 0 1 le_rfl
  apply ((div_lt_iff₀ hα).mp hn).not_ge (grid_singleton hN hT ?_)
  by_contra! hem
  norm_num [hem,trig] at ha
  exact ha.not_ge (Nat.cast_nonneg _)

end LBlock

namespace LBlock

theorem two_parts {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    {N : ℕ} {K : ℝ} {X Y : Finset ℤ} (hd : Disjoint X Y)
    (hX : (∀ a : ℤ → ℂ, (∑ n ∈ X, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig X a ((k:ℝ)/N)‖^p) ≤ (N:ℝ)*(K))) (hY : (∀ a : ℤ → ℂ, (∑ n ∈ Y, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig Y a ((k:ℝ)/N)‖^p) ≤ (N:ℝ)*(K))) :
    (∀ a : ℤ → ℂ, (∑ n ∈ (X ∪ Y), ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig (X ∪ Y) a ((k:ℝ)/N)‖^p) ≤ (N:ℝ)*(16*K)) := by
  intro a ha
  rw [sum_union hd] at ha
  have h₁ := hX a ((le_add_of_nonneg_right (by positivity)).trans ha)
  have h₂ := hY a ((le_add_of_nonneg_left (by positivity)).trans ha)
  have he (x : ℝ) : trig (X ∪ Y) a x - trig X a x = trig Y a x := by
    unfold trig
    rw [sum_union hd,add_sub_cancel_left]
  have h₃ := sum_le_sum (s := range N) fun k _ =>
    triangle_rpow hp hp' (trig (X ∪ Y) a ((k:ℝ)/N)) (trig X a ((k:ℝ)/N))
  simp_rw [he] at h₃
  rw [← mul_sum,sum_add_distrib] at h₃
  linarith

theorem regular_overlap {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3) {K R D : ℝ}
    (hD : 1 < D) (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^(1:ℝ) + ‖1-z‖^(1:ℝ) + (‖1+Complex.I*z‖^(1:ℝ) + ‖1-Complex.I*z‖^(1:ℝ))) ≤ 4*(2:ℝ)^((1:ℝ)/2)))
    (hc : (∀ N : ℕ, 0 < N → ∀ U : Finset ℤ,
      (∀ n ∈ U, 2*|(n:ℝ)| < N) →
      (∀ a : ℤ → ℂ, N*(D*R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖)) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p) ≤ (N:ℝ)*(K))))
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ} (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N)
    (hT : (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖))) :
    (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p) ≤ (N:ℝ)*(16*K))) := by
  intro h hh U hb
  let P (n : ℤ) := (n/h)%2 = 0
  let X := U.filter P
  let Y := U.filter fun n => ¬P n
  have hdj : Disjoint X Y := disjoint_left.mpr fun n hn hn' =>
    (mem_filter.mp hn').2 (mem_filter.mp hn).2
  have he : X ∪ Y = U := filter_union_filter_not_eq _ _
  have heq (n : ℤ) : (n+h)/h = n/h + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hh]
  have hu : ∀ n ∈ X, n+h ∉ X := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold P at h₁ h₂
    rw [heq n] at h₂
    omega
  have hu' : ∀ n ∈ Y, n+h ∉ Y := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold P at h₁ h₂
    rw [heq n] at h₂
    omega
  have h₁ := hc N hn X (fun n hm => ht n (hb n (mem_filter.mp hm).1).1)
    (grow_grid hD hd (fun n hm => hb n (mem_filter.mp hm).1) hu hT)
  have h₂ := hc N hn Y (fun n hm => ht n (hb n (mem_filter.mp hm).1).1)
    (grow_grid hD hd (fun n hm => hb n (mem_filter.mp hm).1) hu' hT)
  rw [← he]
  exact two_parts hp hp' hdj h₁ h₂

end LBlock

namespace LBlock

theorem one_ceiling {R : ℝ} (h : ¬(∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))))) :
    ∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    (∀ N : ℕ, 0 < N → ∀ U : Finset ℤ,
      (∀ n ∈ U, 2*|(n:ℝ)| < N) →
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖)) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) := by
  push Not at h
  obtain ⟨l,K,hK,hb⟩ := h
  exact ⟨l,K,hK,fun _ hn _ hU hT a ha => hb _ hn _ hU hT a ha⟩

theorem critical_blocks {S : Set ℤ} (hS : IsTrueLambda 2 S) :
    ∃ R : ℝ, 0 < R ∧ ∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))) := by
  obtain ⟨D,hD,hd⟩ := phase_gain (by norm_num : (0:ℝ) < 1) (by norm_num)
  obtain ⟨α,hα,h⟩ := higher_tests hS
  obtain ⟨R,hR,h₁,h₂⟩ := threshold hD hα h
  obtain ⟨l,K,hK,hc⟩ := one_ceiling h₂
  refine ⟨R,hR,l,16*K,by linarith,?_⟩
  intro j A hA
  obtain ⟨N,hn,T,ht,hT,a,ha,hh⟩ := h₁ j A hA
  exact ⟨N,hn,T,ht,regular_overlap (test_exponent l).le (test_upper l)
    hD hd hc hn ht hT,hT,a,ha,hh⟩

theorem arbitrarily_large_suffices {R : ℝ} (hR : 0 < R)
    (h : ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :
    ∃ S : Set ℤ, IsTrueLambda 2 S := by
  refine finite_criterion.mpr ⟨R,hR,?_⟩
  intro j
  have hp := test_exponent j
  have hp' := test_upper j
  have hp₀ : 0 < (2+1/((j:ℝ)+1)) := by linarith
  obtain ⟨N,hn,T,hT,ht,b,hb,hb'⟩ := h j (2048*j+1)
    (by linarith [show (0:ℝ) ≤ 2048*j by positivity])
  refine ⟨T,grid_to_continuous hn ht,?_⟩
  obtain ⟨a,ha,W,hw,he,hh⟩ := near_maximum (N := N) hp₀
    (by positivity : (0:ℝ) ≤ 1024*N*j) hb
    (by linarith [show (0:ℝ) ≤ N by positivity] : 2*(1024*(N:ℝ)*j) < (∑ k ∈ range N, ‖trig T b ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))))
  have h₀ := sample_upper hp.le hp' hn hT hh ha he
  exact rescale hp₀ (by positivity) ha
    (lt_of_mul_lt_mul_left (hw.trans_le h₀) (by positivity))

theorem critical_criterion :
    (∃ S : Set ℤ, IsTrueLambda 2 S) ↔
    (∃ R : ℝ, 0 < R ∧ ∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) := by
  constructor
  · rintro ⟨S,hS⟩
    exact critical_blocks hS
  rintro ⟨R,hR,_,_,_,h⟩
  apply arbitrarily_large_suffices hR
  intro j A hA
  obtain ⟨N,hn,T,ht,_,hh⟩ := h j A hA
  exact ⟨N,hn,T,ht,hh⟩

end LBlock

namespace LBlock

theorem char_sum {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))))
    {N : ℕ} (hn : 0 < N) {m : ℤ} (hm : |(m:ℝ)| < N) :
    (∑ k ∈ range N, e m ((k:ℝ)/N)) = if m = 0 then (N:ℂ) else 0 := by
  by_cases hm₀ : m = 0
  · simp [hm₀,he]
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let c := 2*Real.pi*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let z := Complex.exp (c*((m:ℂ)/N))
  have heq (k : ℕ) : e m ((k:ℝ)/N) = z^k := by
    unfold z c
    rw [he,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hz : z ≠ 1 := by
    intro h
    obtain ⟨i,hi⟩ := Complex.exp_eq_one_iff.mp h
    change c*((m:ℂ)/N) = (i:ℂ)*c at hi
    rw [mul_comm] at hi
    have hi' : m = i*(N:ℤ) := by exact_mod_cast (div_eq_iff hN).mp (mul_right_cancel₀ hc hi)
    have hi₀ : i ≠ 0 := by rintro rfl; simp [hm₀] at hi'
    have h₀ : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    rw [hi',Int.cast_mul,Int.cast_natCast,abs_mul,show |(N:ℝ)| = N by exact abs_of_nonneg (Nat.cast_nonneg N)] at hm
    exact hm.not_ge (le_mul_of_one_le_left (Nat.cast_nonneg _) h₀)
  have hzN : z^N = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul,
      show (N:ℂ) * (c * ((m:ℂ)/N)) = (m:ℂ)*c by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp_rw [heq]
  rw [geom_sum_eq hz,hzN,sub_self,zero_div,if_neg hm₀]

theorem coeff_grid {e : ℤ → ℝ → ℂ}
    (he : ∀ n x, e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))))
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ} (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N)
    (a : ℤ → ℂ) {m : ℤ} (hm : m ∈ T) :
    (∑ k ∈ range N, trig T a ((k:ℝ)/N)*conj (e m ((k:ℝ)/N))) = N*a m := by
  have hx (x : ℝ) : trig T a x * conj (e m x) = ∑ n ∈ T, a n * e (n-m) x := by
    simp only [trig_expand he,sum_mul,mul_assoc,char_diff he]
  simp_rw [hx]
  rw [sum_comm]
  have hh (n : ℤ) (hn' : n ∈ T) :
      (∑ k ∈ range N, a n * e (n-m) ((k:ℝ)/N)) =
        if n = m then (N:ℂ)*a n else 0 := by
    have hb : |((n-m:ℤ):ℝ)| < N := by
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans_lt (by linarith [ht n hn',ht m hm])
    rw [← mul_sum,char_sum he hn hb]
    simp only [sub_eq_zero,mul_ite,mul_zero,mul_comm]
  rw [sum_congr rfl hh]
  simp [hm]

theorem grid_parseval {N : ℕ} (hn : 0 < N) {T : Finset ℤ}
    (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N) (a : ℤ → ℂ) :
    (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^2) = (N:ℝ)*(∑ n ∈ T, ‖a n‖ ^ 2) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  have hx (x : ℝ) : (↑(‖trig T a x‖ ^ 2) : ℂ) =
      ∑ n ∈ T, conj (a n) * (trig T a x * conj (e n x)) := by
    rw [norm_sq_c]
    conv_lhs => rhs; rw [trig_expand he]
    simp only [map_sum,map_mul,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [hx]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun n hn' => by
    rw [← mul_sum,coeff_grid he hn ht a hn',norm_sq_c]
    ring

end LBlock

namespace LBlock

theorem grid_normalize (T : Finset ℤ) (a : ℤ → ℂ) (hr : 0 < Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) :
    ∃ b : ℤ → ℂ, (∑ n ∈ T, ‖b n‖ ^ 2) = 1 ∧
      ∀ x, ‖trig T b x‖ = (Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2))⁻¹ * ‖trig T a x‖ := by
  let r := (Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2))⁻¹
  have hr₀ : 0 < r := inv_pos.mpr hr
  let b (n) := (r:ℂ)*a n
  have he : Lp 2 (trig T b) = 1 := by
    unfold b
    rw [lp_scale (by norm_num : (0:ℝ) < 2) T a hr₀.le,lp_energy]
    exact inv_mul_cancel₀ hr.ne'
  refine ⟨b,?_,?_⟩
  · have h₃ := lp_power (by norm_num : (0:ℝ) < 2) T b
    rw [he,Real.one_rpow] at h₃
    simpa only [Real.rpow_two,parseval] using h₃.symm
  intro x
  have hh : trig T b x = (r:ℂ)*trig T a x := by simp [b,trig,mul_sum,mul_assoc]
  rw [hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr₀.le]

theorem unit_lower {N : ℕ} {T : Finset ℤ} {R : ℝ}
    (h : ∀ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) = 1 → (N:ℝ)*R ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) :
    (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) := by
  intro a
  rcases (Real.sqrt_nonneg (∑ n ∈ T, ‖a n‖ ^ 2)).eq_or_lt with hz|hr
  · rw [← hz,mul_zero,mul_zero]
    positivity
  obtain ⟨b,hb,he⟩ := grid_normalize T a hr
  have hh := h b hb
  simp_rw [he] at hh
  rw [← mul_sum,le_inv_mul_iff₀ hr] at hh
  linarith

theorem ceiling_lower {p K : ℝ} (hp : 2 < p) (hK : 1 ≤ K) :
    ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) → (∀ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) ≤ (N:ℝ)*(K)) → (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) := by
  let ε := 1/(2*(1+K))
  have hK₀ : 0 < K := by linarith
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA,h⟩ := cutoff (by norm_num : (0:ℝ) < 2) hp
    (by norm_num : (0:ℝ) < 1) he
  refine ⟨1/(2*A),by positivity,?_⟩
  intro N hn T ht hh
  apply unit_lower
  intro a ha
  have h₀ := sum_le_sum (s := range N) (fun k _ =>
    h _ (norm_nonneg (trig T a ((k:ℝ)/N))))
  simp only [Real.rpow_two,Real.rpow_one,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,← mul_sum,grid_parseval hn ht a,ha,mul_one] at h₀
  have h₁ := mul_le_mul_of_nonneg_left (hh a ha.le) he.le
  have h₂ : ε*(1+K) = 1/2 := by
    unfold ε
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  rw [mul_left_comm,← mul_div_assoc,mul_one,div_self (by positivity : (2:ℝ)*A ≠ 0),mul_one]
  linarith only [h₀,h₁,congrArg (fun x : ℝ => N*x) h₂]

end LBlock

namespace LBlock

theorem depth_step {d : ℕ} {T U : Finset ℤ}
    (hT : (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) {h : ℤ} (hh : h ≠ 0)
    (hu : (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) ∧ (∀ n ∈ U, n+h ∉ U)) :
    (∀ V : ℕ → Finset ℤ, V 0 = U →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) := by
  intro V he hd
  let W : ℕ → Finset ℤ := fun i => Nat.casesOn i T V
  have hw (i) : W (i+1) = V i := rfl
  rw [← hw d]
  apply hT W rfl
  rintro (_|i) hi
  · refine ⟨h,hh,?_⟩
    rw [hw,he]
    exact hu
  · simpa only [hw] using hd i (by omega)

theorem depth_limit {D : ℝ} (hD : 1 < D)
    (hd : (∀ z : ℂ, ‖z‖ = 1 →
      D*(‖1+z‖^(1:ℝ) + ‖1-z‖^(1:ℝ) + (‖1+Complex.I*z‖^(1:ℝ) + ‖1-Complex.I*z‖^(1:ℝ))) ≤ 4*(2:ℝ)^((1:ℝ)/2))) {R : ℝ}
    {d : ℕ} (hdr : 1 < D^d*R) {N : ℕ} (hn : 0 < N)
    {T : Finset ℤ} (hT : (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖))) :
    (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) := by
  intro V he hh
  have hi (i : ℕ) (hi' : i ≤ d) :
      (∀ a : ℤ → ℂ, N*((D^i*R)*Real.sqrt (∑ n ∈ (V i), ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig (V i) a ((k:ℝ)/N)‖)) := by
    induction i with
    | zero =>
      simpa only [pow_zero,one_mul,he] using hT
    | succ i ih =>
      obtain ⟨h,_,hu,hs⟩ := hh i (by omega)
      rw [pow_succ',mul_assoc]
      exact grow_grid hD hd hu hs (ih (by omega))
  exact not_nonempty_iff_eq_empty.mp (fun hv =>
    hdr.not_ge (grid_singleton hn (hi d le_rfl) hv))

theorem lower_depth {R : ℝ} (hR : 0 < R) :
    ∃ d : ℕ, ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ,
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ T, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖)) → (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) := by
  obtain ⟨D,hD,hd⟩ := phase_gain (by norm_num : (0:ℝ) < 1) (by norm_num)
  obtain ⟨d,h⟩ := pow_unbounded_of_one_lt (1/R) hD
  exact ⟨d,fun _ hn _ hT => depth_limit hD hd ((div_lt_iff₀ hR).mp h) hn hT⟩

end LBlock

namespace LBlock

theorem shallower {d l : ℕ} {K : ℝ}
    (hc : (∀ N : ℕ, 0 < N → ∀ U : Finset ℤ,
      (∀ n ∈ U, 2*|(n:ℝ)| < N) →
      (∀ V : ℕ → Finset ℤ, V 0 = U →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))))
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ} (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N)
    (hT : (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) :
    (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(16*K))) := by
  intro h hh U hb
  let P (n : ℤ) := (n/h)%2 = 0
  let X := U.filter P
  let Y := U.filter fun n => ¬P n
  have hdj : Disjoint X Y := disjoint_left.mpr fun n hn hn' =>
    (mem_filter.mp hn').2 (mem_filter.mp hn).2
  have he : X ∪ Y = U := filter_union_filter_not_eq _ _
  have heq (n : ℤ) : (n+h)/h = n/h + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hh]
  have hu : ∀ n ∈ X, n+h ∉ X := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold P at h₁ h₂
    rw [heq n] at h₂
    omega
  have hu' : ∀ n ∈ Y, n+h ∉ Y := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold P at h₁ h₂
    rw [heq n] at h₂
    omega
  have h₁ := hc N hn X (fun n hm => ht n (hb n (mem_filter.mp hm).1).1)
    (depth_step hT hh ⟨fun n hm => hb n (mem_filter.mp hm).1,hu⟩)
  have h₂ := hc N hn Y (fun n hm => ht n (hb n (mem_filter.mp hm).1).1)
    (depth_step hT hh ⟨fun n hm => hb n (mem_filter.mp hm).1,hu'⟩)
  rw [← he]
  exact two_parts (test_exponent l).le (test_upper l) hdj h₁ h₂

theorem empty_first {T : Finset ℤ} (h : (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < 0 → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V 0 = ∅)) :
    T = ∅ := h (fun _ => T) rfl (by simp)

theorem first_failure {d : ℕ}
    (hf : ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :
    ∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))) := by
  induction d with
  | zero =>
    obtain ⟨N,hn,T,_,hT,a,_,ha⟩ := hf 0 1 le_rfl
    norm_num [empty_first hT,trig] at ha
    exact False.elim (ha.not_ge (Nat.cast_nonneg _))
  | succ d ih =>
    by_cases h : ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))
    · exact ih h
    push Not at h
    obtain ⟨l,K,hK,hc⟩ := h
    refine ⟨l,16*K,by linarith,?_⟩
    intro j A hA
    obtain ⟨N,hn,T,ht,hT,hh⟩ := hf j A hA
    exact ⟨N,hn,T,ht,shallower (l := l) (K := K) hc hn ht hT,hh⟩

end LBlock

namespace LBlock

theorem overlap_depth {l : ℕ} {K : ℝ} (hK : 1 ≤ K) :
    ∃ d : ℕ, ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ,
    (∀ n ∈ T, 2*|(n:ℝ)| < N) → (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) → (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) := by
  obtain ⟨R,hR,h⟩ := ceiling_lower (test_exponent l) hK
  obtain ⟨d,hd⟩ := lower_depth hR
  refine ⟨d+1,?_⟩
  intro N hn T ht hh V he hv
  obtain ⟨s,hs,h₀,_⟩ := hv 0 (by omega)
  rw [he] at h₀
  have hi := h N hn (V 1) (fun n ham => ht n (h₀ n ham).1) (hh s hs _ h₀)
  exact hd N hn _ hi (fun i => V (i+1)) rfl (fun i hi' => hv (i+1) (by omega))

theorem first_criterion :
    (∃ d : ℕ, ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) ↔
    (∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) := by
  constructor
  · rintro ⟨d,h⟩
    exact first_failure h
  rintro ⟨l,K,hK,h⟩
  obtain ⟨d,hd⟩ := overlap_depth (l := l) hK
  refine ⟨d,?_⟩
  intro j A hA
  obtain ⟨N,hn,T,ht,hT,hh⟩ := h j A hA
  exact ⟨N,hn,T,ht,hd N hn T ht hT,hh⟩

theorem cube_necessary {S : Set ℤ} (hS : IsTrueLambda 2 S) :
    ∃ d : ℕ, ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))) := by
  obtain ⟨R,hR,h⟩ := higher_tests hS
  obtain ⟨d,hd⟩ := lower_depth hR
  refine ⟨d,?_⟩
  intro j A hA
  obtain ⟨N,hn,T,ht,hT,hh⟩ := h j A hA
  exact ⟨N,hn,T,ht,hd N hn T hT,hh⟩

end LBlock

namespace LBlock

theorem product_cut {p ε : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (he : 0 < ε) (he' : ε ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^(p-2)*(x*y) ≤ ε*y^p + (ε⁻¹)^2*x^p := by
  have h₀ : 0 ≤ p-2 := by linarith
  have h₁ : 0 < p := by linarith
  have hr (z : ℝ) (hz : 0 ≤ z) : z^(p-2)*z^2 = z^p := by
    rw [← Real.rpow_two,← Real.rpow_add' hz (by linarith : p-2+2 ≠ 0),sub_add_cancel]
  rcases le_total x (ε*y) with h|h
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hy)
      (Real.rpow_nonneg hy _)) ?_
    rw [show y^(p-2)*(ε*y*y) = ε*(y^(p-2)*y^2) by ring,hr _ hy]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ := (le_inv_mul_iff₀ he).mpr h
  have h₃ := Real.rpow_le_rpow hy h₂ h₀
  have h₄ := mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₂ hx) (by positivity)
    (by positivity)
  rw [Real.mul_rpow (by positivity) hx,show (ε⁻¹)^(p-2)*x^(p-2)*(x*(ε⁻¹*x)) =
    ((ε⁻¹)^(p-2)*ε⁻¹)*(x^(p-2)*x^2) by ring,hr x hx] at h₄
  have h₅ : (ε⁻¹)^(p-2) ≤ ε⁻¹ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      ((one_le_inv₀ he).mpr he') (by linarith : p-2 ≤ 1)
  refine h₄.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ (by positivity))
    (by positivity)

theorem tangent_weights {p : ℝ} (hp : 2 ≤ p) (N : ℕ) (T : Finset ℤ) (a : ℤ → ℂ) :
    ∃ w : ℤ → ℝ, (∑ n ∈ T, w n) = (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) ∧
      ∀ U : Finset ℤ, (∑ n ∈ U, w n) = (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(p-2) *
        (trig U a ((k:ℝ)/N)*conj (trig T a ((k:ℝ)/N))).re) := by
  let e := fun (n : ℤ) (x : ℝ) => Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ)))
  have he (n x) : e n x = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ))) := rfl
  let x (k : ℕ) := (k:ℝ)/N
  let w (n) := ∑ k ∈ range N, ‖trig T a (x k)‖^(p-2) *
    (a n * e n (x k) * conj (trig T a (x k))).re
  have hh (U : Finset ℤ) : (∑ n ∈ U, w n) = (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(p-2) *
        (trig U a ((k:ℝ)/N)*conj (trig T a ((k:ℝ)/N))).re) := by
    unfold w x
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro k _
    rw [← mul_sum,← Complex.re_sum,← sum_mul,← trig_expand he]
  refine ⟨w,?_,hh⟩
  rw [hh]
  refine sum_congr rfl ?_
  intro k _
  rw [← norm_sq_c,Complex.ofReal_re,← Real.rpow_two,← Real.rpow_add' (norm_nonneg _)
    (by linarith : p-2+2 ≠ 0),sub_add_cancel]

theorem tangent_bound {p ε : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (he : 0 < ε) (he' : ε ≤ 1) (N : ℕ) (T : Finset ℤ) (a : ℤ → ℂ) (U : Finset ℤ) :
    (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(p-2) *
        (trig U a ((k:ℝ)/N)*conj (trig T a ((k:ℝ)/N))).re) ≤ ε*(∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) + (ε⁻¹)^2*(∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro k _
  refine le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)) ?_
  rw [norm_mul,Complex.norm_conj]
  exact product_cut hp hp' he he' (norm_nonneg _) (norm_nonneg _)

end LBlock

namespace LBlock

theorem select_signed {l : ℕ} {K R δ : ℝ} (hδ : 0 < δ)
    (h : ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ, (∀ n ∈ T, 2*|(n:ℝ)| < N) →
    (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) →
    ∀ w : ℤ → ℝ, (∀ n ∈ T, 0 ≤ w n) →
    ∃ U : Finset ℤ, U ⊆ T ∧ δ*(∑ n ∈ T, w n) ≤ (∑ n ∈ U, w n) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖)))
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ}
    (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N) (ho : (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K)))) (w : ℤ → ℝ) :
    ∃ U : Finset ℤ, U ⊆ T ∧ δ*(∑ n ∈ T, w n) ≤ (∑ n ∈ U, w n) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖)) := by
  let V := T.filter fun n => 0 ≤ w n
  have hv : V ⊆ T := filter_subset _ _
  have hh : (∑ n ∈ T, w n) ≤ ∑ n ∈ V, w n := by
    rw [← sum_filter_add_sum_filter_not T (fun n => 0 ≤ w n) w]
    refine add_le_of_nonpos_right (sum_nonpos ?_)
    intro n hn'
    exact le_of_not_ge (mem_filter.mp hn').2
  obtain ⟨U,hu,hw,hw'⟩ := h N hn V (fun n hm => ht n (hv hm))
    (fun i hi X hx => ho i hi X (fun n hm =>
      ⟨hv (hx n hm).1,hv (hx n hm).2⟩)) w (fun _ hm => (mem_filter.mp hm).2)
  exact ⟨U,hu.trans hv,(mul_le_mul_of_nonneg_left hh hδ.le).trans hw,hw'⟩

theorem retain_moment {l : ℕ} {K R δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ, (∀ n ∈ T, 2*|(n:ℝ)| < N) →
    (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) →
    ∀ w : ℤ → ℝ, (∀ n ∈ T, 0 ≤ w n) →
    ∃ U : Finset ℤ, U ⊆ T ∧ δ*(∑ n ∈ T, w n) ≤ (∑ n ∈ U, w n) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖)))
    {N : ℕ} (hn : 0 < N) {T : Finset ℤ}
    (ht : ∀ n ∈ T, 2*|(n:ℝ)| < N) (ho : (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))))
    {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 3) (a : ℤ → ℂ) :
    ∃ U : Finset ℤ, U ⊆ T ∧ ((∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖))) ∧
      (δ/2)^3 * (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p) := by
  obtain ⟨w,hw,he⟩ := tangent_weights hp N T a
  obtain ⟨U,hu,hw',hg⟩ := select_signed hδ h hn ht ho w
  rw [hw,he] at hw'
  refine ⟨U,hu,hg,?_⟩
  have h₀ := hw'.trans (tangent_bound hp hp' (half_pos hδ) (by linarith) N T a U)
  have h₁ : δ/2*(∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^p) ≤ ((δ/2)⁻¹)^2 * (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^p) := by linarith
  rw [inv_pow,le_inv_mul_iff₀ (by positivity)] at h₁
  linarith only [h₁]

theorem selection_suffices
    (h₁ : ∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1))))
    (h₂ : ∀ l : ℕ, ∀ K : ℝ, 1 ≤ K → ∃ R : ℝ, 0 < R ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ, (∀ n ∈ T, 2*|(n:ℝ)| < N) →
    (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) →
    ∀ w : ℤ → ℝ, (∀ n ∈ T, 0 ≤ w n) →
    ∃ U : Finset ℤ, U ⊆ T ∧ δ*(∑ n ∈ T, w n) ≤ (∑ n ∈ U, w n) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖))) :
    ∃ S : Set ℤ, IsTrueLambda 2 S := by
  obtain ⟨l,K,hK,h⟩ := h₁
  obtain ⟨R,hR,δ,hδ,hδ',hh⟩ := h₂ l K hK
  apply arbitrarily_large_suffices hR
  intro j A hA
  have hd : 0 < (δ/2)^3 := by positivity
  have ha' : 1 ≤ A/(δ/2)^3 := by
    rw [le_div_iff₀ hd,one_mul]
    exact (pow_le_one₀ (by positivity) (by linarith)).trans hA
  obtain ⟨N,hn,T,ht,ho,a,ha,hw⟩ := h j _ ha'
  obtain ⟨U,hu,hg,hw'⟩ := retain_moment hδ hδ' hh hn ht ho
    (test_exponent j).le (test_upper j) a
  refine ⟨N,hn,U,fun n hm => ht n (hu hm),hg,a,?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans ha
  rw [← mul_div_assoc,div_lt_iff₀ hd,mul_comm _ ((δ/2)^3)] at hw
  exact hw.trans_le hw'

end LBlock

namespace LBlock

theorem many_minkowski {p : ℝ} (hp : 1 ≤ p) (H B : Finset ℤ)
    (f : ℤ → ℤ → ℝ) (hf : ∀ h t, 0 ≤ f h t) :
    (∑ t ∈ H, (∑ h ∈ B, f h t)^(p))^(1/(p)) ≤ ∑ h ∈ B, (∑ t ∈ H, (f h t)^(p))^(1/(p)) := by
  have hp₀ : 0 < p := by linarith
  induction B using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hp₀.ne',Real.zero_rpow (inv_ne_zero hp₀.ne')]
  | @insert i B hi ih =>
    simp_rw [sum_insert hi]
    exact (Real.Lp_add_le_of_nonneg H hp (fun t _ => hf i t)
      (fun t _ => sum_nonneg (fun j _ => hf j t))).trans (add_le_add le_rfl ih)

theorem lp_one_sum {p : ℝ} (hp : 1 ≤ p) (H : Finset ℤ)
    {g : ℤ → ℝ} (hg : ∀ t, 0 ≤ g t) :
    (∑ t ∈ H, (g t)^(p))^(1/(p)) ≤ ∑ t ∈ H, g t := by
  have hp₀ : 0 < p := by linarith
  have h := many_minkowski hp H H (fun h t => if h = t then g t else 0)
    (fun h t => by split <;> [exact hg _; exact le_rfl])
  have h₁ (t) (ht : t ∈ H) : (∑ h ∈ H, if h = t then g t else 0) = g t := by
    simp [ht]
  have h₂ (i) (hi : i ∈ H) :
      (∑ t ∈ H, (if i = t then g t else 0)^p)^(1/p) = g i := by
    rw [sum_eq_single_of_mem i hi (fun j _ hj => by simp [Ne.symm hj,Real.zero_rpow hp₀.ne']),
      if_pos rfl,one_div,Real.rpow_rpow_inv (hg i) hp₀.ne']
  rw [sum_congr rfl (fun t ht => congrArg (fun x : ℝ => x^p) (h₁ t ht)),sum_congr rfl h₂] at h
  exact h

theorem sum_shift_le {P : Finset ℤ} {b : ℤ → ℝ}
    (hb : (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ P → b n = 0)) (H : Finset ℤ) (n : ℤ) :
    (∑ t ∈ H, b (n+t)) ≤ ∑ t ∈ P, b t := by
  let L := H.image (fun t => n+t)
  have he : (∑ t ∈ H, b (n+t)) = ∑ t ∈ L, b t := by
    rw [sum_image (fun _ _ _ _ he => add_left_cancel he)]
  rw [he,sum_subset (subset_union_right (s₁ := L) (s₂ := P))
    (fun i _ hi => hb.2 i hi)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => hb.1 i)

theorem corr_l1 {P : Finset ℤ} {a b : ℤ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ P → b n = 0)) (H : Finset ℤ) :
    (∑ t ∈ H, (∑ n ∈ P, a n * b (n+t))) ≤ (∑ n ∈ P, a n)*(∑ n ∈ P, b n) := by
  rw [sum_comm,sum_mul]
  refine sum_le_sum ?_
  intro n _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_shift_le hb H n) (ha n)

theorem corr_diag {P : Finset ℤ} {a b : ℤ → ℝ}
    (hb : ∀ n, n ∉ P → b n = 0) (H : Finset ℤ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ t ∈ H, ((∑ n ∈ P, a n ^ 2 * b (n+t) ^ 2))^(p))^(1/(p)) ≤
      (∑ n ∈ P, a n ^ 2)*(∑ n ∈ P, b n ^ 2) := by
  exact (lp_one_sum hp H (fun _ => sum_nonneg (fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)))).trans
    (corr_l1 (a := fun n => a n ^ 2) (b := fun n => b n ^ 2)
      (fun _ => sq_nonneg _) ⟨fun _ => sq_nonneg _,fun n hn => by simp [hb n hn]⟩ H)

end LBlock

namespace LBlock

theorem spread_pairs {P J : Finset ℤ} (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ J))
    {F : ℤ → ℤ → ℝ} (hf : ∀ i j, i ∉ P → F i j = 0) :
    (∑ h ∈ J, ∑ n ∈ P, F (n+h) n) = ∑ n ∈ P, ∑ m ∈ P, F m n := by
  let B (h) := P.filter fun n => n+h ∈ P
  have hb (h i) : i ∈ B h ↔ i ∈ P ∧ i+h ∈ P := mem_filter
  rw [← sum_by_shift hh hb F]
  exact sum_congr rfl fun h _ => (sum_subset (filter_subset _ _)
    (fun i hi hi' => hf _ _ (fun h' => hi' ((hb h i).mpr ⟨hi,h'⟩)))).symm

theorem corr_squared {P J : Finset ℤ} (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ J))
    (a b : ℤ → ℝ) (ha : ∀ n, n ∉ P → a n = 0) (t : ℤ) :
    (∑ n ∈ P, a n * b (n+t))^2 = ∑ h ∈ J, (∑ n ∈ P, (a (n) * a (n+h)) * (b (n+t) * b (n+t+h))) := by
  have h₀ := spread_pairs hh (F := fun i j => a i * b (i+t) * (a j * b (j+t)))
    (fun i j hi => by simp [ha i hi])
  rw [sq,mul_sum]
  simp_rw [sum_mul]
  refine Eq.trans h₀.symm ?_
  exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by rw [add_right_comm i h t]; ring

theorem spread_mass {P J : Finset ℤ} (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ J))
    (a : ℤ → ℝ) (ha : ∀ n, n ∉ P → a n = 0) :
    (∑ h ∈ J, ∑ n ∈ P, (a (n) * a (n+h))^2) = (∑ n ∈ P, a n ^ 2)^2 := by
  simp_rw [mul_pow]
  rw [spread_pairs hh (F := fun i j => a j ^ 2 * a i ^ 2)
    (fun i _ hi => by simp [ha i hi]),sq,sum_mul]
  simp_rw [mul_sum]

theorem mixed_mass {P J : Finset ℤ} (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ J))
    (a b : ℤ → ℝ) (ha : ∀ n, n ∉ P → a n = 0) (hb : ∀ n, n ∉ P → b n = 0) :
    (∑ h ∈ J, Real.sqrt (∑ n ∈ P, (a (n) * a (n+h))^2) *
      Real.sqrt (∑ n ∈ P, (b (n) * b (n+h))^2)) ≤ (∑ n ∈ P, a n ^ 2)*(∑ n ∈ P, b n ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq J
    (fun h => Real.sqrt (∑ n ∈ P, (a (n) * a (n+h))^2))
    (fun h => Real.sqrt (∑ n ∈ P, (b (n) * b (n+h))^2))
  simp_rw [Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _)),spread_mass hh a ha,
    spread_mass hh b hb,← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

end LBlock

namespace LBlock

theorem two_roots {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x + Real.sqrt y ≤ Real.sqrt 2 * Real.sqrt (x+y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (add_nonneg hx hy)]
  nlinarith [sq_nonneg (Real.sqrt x-Real.sqrt y),Real.sq_sqrt hx,Real.sq_sqrt hy]

theorem split_derivative {P T : Finset ℤ} {d : ℕ} {a : ℤ → ℝ}
    (ha : T ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ T → a n = 0)) {h : ℤ} (hh : h ≠ 0) :
    ∃ X Y : Finset ℤ, ∃ x y : ℤ → ℝ,
      (X ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = X →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧ (∀ n, 0 ≤ x n) ∧ (∀ n, n ∉ X → x n = 0)) ∧
      (Y ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = Y →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧ (∀ n, 0 ≤ y n) ∧ (∀ n, n ∉ Y → y n = 0)) ∧
      (∀ n, (a (n) * a (n+h)) = x n + y n) ∧
      Real.sqrt (∑ n ∈ P, x n ^ 2) + Real.sqrt (∑ n ∈ P, y n ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∑ n ∈ P, (a (n) * a (n+h))^2) := by
  obtain ⟨ht,hT,ha,hz⟩ := ha
  let U := T.filter fun n => n+h ∈ T
  have hb (i) (hi : i ∈ U) : i ∈ T ∧ i+h ∈ T := mem_filter.mp hi
  let C (n : ℤ) := (n/h)%2 = 0
  let X := U.filter C
  let Y := U.filter fun n => ¬C n
  have hdj : Disjoint X Y := disjoint_left.mpr fun n hn hn' =>
    (mem_filter.mp hn').2 (mem_filter.mp hn).2
  have heq (n : ℤ) : (n+h)/h = n/h + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self hh]
  have hu : ∀ n ∈ X, n+h ∉ X := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold C at h₁ h₂
    rw [heq n] at h₂
    omega
  have hu' : ∀ n ∈ Y, n+h ∉ Y := by
    intro n hn hn'
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    unfold C at h₁ h₂
    rw [heq n] at h₂
    omega
  let x (n : ℤ) := if n ∈ X then (a (n) * a (n+h)) else 0
  let y (n : ℤ) := if n ∈ Y then (a (n) * a (n+h)) else 0
  have he (n) : (a (n) * a (n+h)) = x n + y n := by
    by_cases hn : n ∈ T
    · by_cases hh' : n+h ∈ T
      · by_cases h₀ : C n <;> simp [x,y,X,Y,U,hn,hh',h₀]
      · simp [x,y,X,Y,U,hz _ hh']
    · simp [x,y,X,Y,U,hz _ hn]
  refine ⟨X,Y,x,y,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,he,?_⟩
  · exact fun n hm => ht (hb n (mem_filter.mp hm).1).1
  · exact depth_step hT hh ⟨fun n hm => hb n (mem_filter.mp hm).1,hu⟩
  · intro n; unfold x; split <;> [exact mul_nonneg (ha _) (ha _); exact le_rfl]
  · intro n hn; exact if_neg hn
  · exact fun n hm => ht (hb n (mem_filter.mp hm).1).1
  · exact depth_step hT hh ⟨fun n hm => hb n (mem_filter.mp hm).1,hu'⟩
  · intro n; unfold y; split <;> [exact mul_nonneg (ha _) (ha _); exact le_rfl]
  · intro n hn; exact if_neg hn
  · have eq : (∑ n ∈ P, (a (n) * a (n+h))^2) = (∑ n ∈ P, x n ^ 2) + (∑ n ∈ P, y n ^ 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro n _
      rw [he]
      by_cases hn : n ∈ X
      · have h₀ := disjoint_left.mp hdj hn
        simp [y,show n ∉ Y from fun hi => h₀ hi]
      · simp [x,hn]
    rw [eq]
    exact two_roots (by positivity) (by positivity)

end LBlock

namespace LBlock

theorem corr_nonneg {a b : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (P : Finset ℤ) (t : ℤ) : 0 ≤ (∑ n ∈ P, a n * b (n+t)) :=
  sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

theorem split_right {P H : Finset ℤ} {p : ℝ} (hp : 1 ≤ p)
    {a b x y : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (he : ∀ n, b n = x n + y n) :
    (∑ t ∈ H, ((∑ n ∈ P, a n * b (n+t)))^(p))^(1/(p)) ≤
      (∑ t ∈ H, ((∑ n ∈ P, a n * x (n+t)))^(p))^(1/(p)) + (∑ t ∈ H, ((∑ n ∈ P, a n * y (n+t)))^(p))^(1/(p)) := by
  simp_rw [he,mul_add,sum_add_distrib]
  exact Real.Lp_add_le_of_nonneg H hp (fun t _ => corr_nonneg ha hx P t)
    (fun t _ => corr_nonneg ha hy P t)

theorem split_left {P H : Finset ℤ} {p : ℝ} (hp : 1 ≤ p)
    {a b x y : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (he : ∀ n, a n = x n + y n) :
    (∑ t ∈ H, ((∑ n ∈ P, a n * b (n+t)))^(p))^(1/(p)) ≤
      (∑ t ∈ H, ((∑ n ∈ P, x n * b (n+t)))^(p))^(1/(p)) + (∑ t ∈ H, ((∑ n ∈ P, y n * b (n+t)))^(p))^(1/(p)) := by
  simp_rw [he,add_mul,sum_add_distrib]
  exact Real.Lp_add_le_of_nonneg H hp (fun t _ => corr_nonneg hx hb P t)
    (fun t _ => corr_nonneg hy hb P t)

set_option maxHeartbeats 600000 in
theorem mixed_off {P H : Finset ℤ} {p : ℝ} (hp : 1 ≤ p) {d : ℕ}
    (ih : (∀ A B : Finset ℤ, ∀ a b : ℤ → ℝ,
      (A ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = A →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ A → a n = 0)) →
      (B ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = B →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧ (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ B → b n = 0)) →
      (∑ t ∈ H, ((∑ n ∈ P, a n * b (n+t)))^(p))^(1/(p)) ≤
        3*Real.sqrt (∑ n ∈ P, a n ^ 2)*Real.sqrt (∑ n ∈ P, b n ^ 2)))
    {A B : Finset ℤ} {a b : ℤ → ℝ}
    (ha : A ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = A →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ A → a n = 0))
    (hb : B ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = B →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ B → b n = 0))
    {h : ℤ} (hh : h ≠ 0) :
    (∑ t ∈ H, ((∑ n ∈ P, (a (n) * a (n+h)) * (b (n+t) * b (n+t+h))))^(p))^(1/(p)) ≤
      6*(Real.sqrt (∑ n ∈ P, (a (n) * a (n+h))^2) * Real.sqrt (∑ n ∈ P, (b (n) * b (n+h))^2)) := by
  obtain ⟨X,Y,x,y,hx,hy,ha',hs⟩ := split_derivative ha hh
  obtain ⟨U,V,u,v,hu,hv,hb',ht⟩ := split_derivative hb hh
  let c (n) := (b (n) * b (n+h))
  have hc (n) : 0 ≤ c n := mul_nonneg (hb.2.2.1 _) (hb.2.2.1 _)
  refine (split_left (H := H) (P := P) hp hc hx.2.2.1 hy.2.2.1
    (a := fun n => (a (n) * a (n+h))) ha').trans ?_
  refine (add_le_add
    ((split_right hp hx.2.2.1 hu.2.2.1 hv.2.2.1 (b := c) hb').trans
      (add_le_add (ih X U x u hx hu) (ih X V x v hx hv)))
    ((split_right hp hy.2.2.1 hu.2.2.1 hv.2.2.1 (b := c) hb').trans
      (add_le_add (ih Y U y u hy hu) (ih Y V y v hy hv)))).trans ?_
  have h₁ := mul_le_mul hs ht (by positivity) (by positivity)
  rw [mul_mul_mul_comm (Real.sqrt 2) _ (Real.sqrt 2),Real.mul_self_sqrt (by norm_num)] at h₁
  linarith only [h₁]

end LBlock

namespace LBlock

theorem square_ell {p : ℝ} (hp : 1 ≤ p) (H : Finset ℤ)
    {f : ℤ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    ((∑ t ∈ H, (f t)^(2*p))^(1/(2*p)))^2 = (∑ t ∈ H, (f t ^ 2)^(p))^(1/(p)) := by
  have h : 0 < p := by linarith
  have hh (t) : ((f t)^2) ^ p = f t^(2*p) := by
    rw [← Real.rpow_natCast_mul (hf _)]
    norm_num
  simp_rw [hh]
  rw [← Real.rpow_mul_natCast (sum_nonneg (fun i _ => Real.rpow_nonneg (hf i) _))]
  congr 1
  push_cast
  field_simp

set_option maxHeartbeats 800000 in
theorem mixed_step {P H : Finset ℤ} {p : ℝ} (hp : 1 ≤ p) {d : ℕ}
    (ih : (∀ A B : Finset ℤ, ∀ a b : ℤ → ℝ,
      (A ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = A →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ A → a n = 0)) →
      (B ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = B →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧ (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ B → b n = 0)) →
      (∑ t ∈ H, ((∑ n ∈ P, a n * b (n+t)))^(p))^(1/(p)) ≤
        3*Real.sqrt (∑ n ∈ P, a n ^ 2)*Real.sqrt (∑ n ∈ P, b n ^ 2))) :
    (∀ A B : Finset ℤ, ∀ a b : ℤ → ℝ,
      (A ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = A →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ A → a n = 0)) →
      (B ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = B →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ B → b n = 0)) →
      (∑ t ∈ H, ((∑ n ∈ P, a n * b (n+t)))^(2*p))^(1/(2*p)) ≤
        3*Real.sqrt (∑ n ∈ P, a n ^ 2)*Real.sqrt (∑ n ∈ P, b n ^ 2)) := by
  intro A B a b ha hb
  let J := insert 0 ((P ×ˢ P).image (fun u => u.1-u.2))
  have hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ J) :=
    fun i hi j hj => mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩)
  have h₀ : (0:ℤ) ∈ J := mem_insert_self _ _
  have ha' (n) (hn : n ∉ P) : a n = 0 := ha.2.2.2 _ (fun hi => hn (ha.1 hi))
  have hb' (n) (hn : n ∉ P) : b n = 0 := hb.2.2.2 _ (fun hi => hn (hb.1 hi))
  let F (h t : ℤ) := (∑ n ∈ P, (a (n) * a (n+h)) * (b (n+t) * b (n+t+h)))
  let M (h : ℤ) := Real.sqrt (∑ n ∈ P, (a (n) * a (n+h))^2) *
    Real.sqrt (∑ n ∈ P, (b (n) * b (n+h))^2)
  have hf (h t) : 0 ≤ F h t :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (ha.2.2.1 _) (ha.2.2.1 _))
      (mul_nonneg (hb.2.2.1 _) (hb.2.2.1 _))
  have h₁ : (∑ t ∈ H, (F 0 t)^(p))^(1/(p)) ≤ (∑ n ∈ P, a n ^ 2)*(∑ n ∈ P, b n ^ 2) := by
    simpa only [F,add_zero,← sq] using corr_diag (a := a) hb' H hp
  have h₂ : (∑ h ∈ J.erase 0, (∑ t ∈ H, (F h t)^(p))^(1/(p))) ≤ 6*((∑ n ∈ P, a n ^ 2)*(∑ n ∈ P, b n ^ 2)) := by
    have hm : (∑ h ∈ J.erase 0, M h) ≤ (∑ n ∈ P, a n ^ 2)*(∑ n ∈ P, b n ^ 2) := by
      refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => by unfold M; positivity)).trans ?_
      exact mixed_mass hh a b ha' hb'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 6))
    rw [mul_sum]
    exact sum_le_sum fun _ hv => mixed_off hp ih ha hb (mem_erase.mp hv).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [square_ell hp H (f := fun t => (∑ n ∈ P, a n * b (n+t))) (corr_nonneg ha.2.2.1 hb.2.2.1 P)]
  simp_rw [corr_squared hh a b ha']
  refine (many_minkowski hp H J F hf).trans ?_
  rw [← add_sum_erase _ _ h₀,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hm : (0:ℝ) ≤ (∑ n ∈ P, a n ^ 2)*(∑ n ∈ P, b n ^ 2) := by positivity
  linarith only [h₁,h₂,hm]

end LBlock

namespace LBlock

theorem depth_one {T : Finset ℤ} (ht : (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < 1 → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V 1 = ∅))
    {i j : ℤ} (hi : i ∈ T) (hj : j ∈ T) : i = j := by
  by_contra h
  have hh : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hd := depth_step (d := 0) (U := {i}) ht hh (by
    constructor
    · intro n hn
      rw [mem_singleton.mp hn]
      exact ⟨hi,by simpa using hj⟩
    · intro n hn
      rw [mem_singleton.mp hn]
      simp [Ne.symm h])
  exact (singleton_ne_empty _) (empty_first hd)

theorem depth_one_mass {P T : Finset ℤ} {a : ℤ → ℝ}
    (ha : T ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < 1 → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V 1 = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ T → a n = 0)) :
    (∑ n ∈ P, a n) = Real.sqrt (∑ n ∈ P, a n ^ 2) := by
  obtain ⟨hp,hd,ha,hz⟩ := ha
  rcases T.eq_empty_or_nonempty with h|h
  · have h₀ (n) : a n = 0 := hz n (by simp [h])
    simp [h₀]
  obtain ⟨i,hi⟩ := h
  have h₁ (j : ℤ) (_ : j ∈ P) (hj : j ≠ i) : a j = 0 :=
    hz j (fun hm => hj (depth_one hd hm hi))
  rw [sum_eq_single_of_mem i (hp hi) h₁,sum_eq_single_of_mem i (hp hi)
    (fun j hm hj => by simp [h₁ j hm hj]),Real.sqrt_sq (ha _)]

theorem mixed_correlation (P H : Finset ℤ) (d : ℕ) :
    (∀ A B : Finset ℤ, ∀ a b : ℤ → ℝ,
      (A ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = A →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ A → a n = 0)) →
      (B ⊆ P ∧ (∀ V : ℕ → Finset ℤ, V 0 = B →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅) ∧ (∀ n, 0 ≤ b n) ∧ (∀ n, n ∉ B → b n = 0)) →
      (∑ t ∈ H, ((∑ n ∈ P, a n * b (n+t)))^((2:ℝ)^d))^(1/((2:ℝ)^d)) ≤
        3*Real.sqrt (∑ n ∈ P, a n ^ 2)*Real.sqrt (∑ n ∈ P, b n ^ 2)) := by
  induction d with
  | zero =>
    intro A B a b ha hb
    have hh := corr_l1 (P := P) (a := a) (b := b) ha.2.2.1
      ⟨hb.2.2.1,fun n hn => hb.2.2.2 _ (fun hi => hn (hb.1 hi))⟩ H
    rw [depth_one_mass ha,depth_one_mass hb] at hh
    simp only [pow_zero,Real.rpow_one,div_one]
    linarith [show (0:ℝ) ≤ Real.sqrt (∑ n ∈ P, a n ^ 2)*Real.sqrt (∑ n ∈ P, b n ^ 2) by positivity]
  | succ d ih =>
    rw [pow_succ' (2:ℝ) d]
    exact mixed_step (one_le_pow₀ (by norm_num)) ih

end LBlock

namespace LBlock

theorem weighted_moment (H : Finset ℤ) {w x : ℤ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hx : ∀ t, 0 ≤ x t) (j : ℕ) :
    (∑ t ∈ H, w t * x t)^(j+1) ≤
      (∑ t ∈ H, w t)^j * ∑ t ∈ H, w t * x t^(j+1) := by
  have hn : 0 ≤ ∑ t ∈ H, w t := sum_nonneg fun _ _ => hw _
  rcases hn.eq_or_lt with h|h
  · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp h.symm
    rw [sum_eq_zero (fun t ht => by rw [hz t ht,zero_mul]),
      zero_pow (by omega : j+1 ≠ 0)]
    exact mul_nonneg (pow_nonneg hn _) (sum_nonneg fun i _ =>
      mul_nonneg (hw i) (pow_nonneg (hx i) _))
  let M := ∑ t ∈ H, w t
  have hm : 0 < M := h
  have hh := (convexOn_pow (𝕜 := ℝ) (j+1)).map_sum_le (t := H)
    (w := fun t => M⁻¹*w t) (p := x)
    (fun t _ => mul_nonneg (inv_pos.mpr hm).le (hw t))
    (by rw [← mul_sum]; exact inv_mul_cancel₀ hm.ne') (fun t _ => Set.mem_Ici.mpr (hx t))
  simp only [smul_eq_mul,mul_assoc,← mul_sum,mul_pow,inv_pow] at hh
  rw [inv_mul_le_iff₀ (by positivity),pow_succ M,mul_assoc,
    mul_inv_cancel_left₀ hm.ne'] at hh
  exact hh

theorem weighted_correlations {P : Finset ℤ} {d : ℕ}
    (ht : (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) {a : ℤ → ℝ}
    (ha : (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ P → a n = 0)) (H : Finset ℤ) :
    (∑ t ∈ H, (∑ n ∈ P, a n * a (n+t))^(2^d : ℕ)) ≤
      (3*(∑ n ∈ P, a n ^ 2))^(2^d : ℕ) := by
  have h := mixed_correlation P H d P P a a ⟨Subset.rfl,ht,ha⟩ ⟨Subset.rfl,ht,ha⟩
  rw [mul_assoc,Real.mul_self_sqrt (by positivity),one_div,
    ← show ((2^d : ℕ):ℝ) = (2:ℝ)^d by push_cast; rfl] at h
  simp only [Real.rpow_natCast] at h
  rw [Real.rpow_inv_le_iff_of_pos
    (sum_nonneg (fun t _ => pow_nonneg (corr_nonneg ha.1 ha.1 P t) _))
    (by positivity) (by positivity),Real.rpow_natCast] at h
  exact h

theorem weighted_energy {P : Finset ℤ} {d : ℕ}
    (ht : (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) {a : ℤ → ℝ}
    (ha : (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ P → a n = 0)) (H : Finset ℤ)
    {j : ℕ} (hj : 2^d = j+2) :
    (∑ t ∈ H, (∑ n ∈ P, a n * a (n+t))^2)^(j+1) ≤
      ((∑ n ∈ P, a n)^2)^j * (3*(∑ n ∈ P, a n ^ 2))^(j+2) := by
  have h₀ := weighted_correlations ht ha H
  rw [hj] at h₀
  let r (t) := (∑ n ∈ P, a n * a (n+t))
  have hr (t) : 0 ≤ r t := corr_nonneg ha.1 ha.1 P t
  have h₁ := weighted_moment H hr hr j
  simp_rw [← pow_succ',← sq] at h₁
  refine h₁.trans (mul_le_mul ?_ h₀ (sum_nonneg fun _ _ => pow_nonneg (hr _) _) (by positivity))
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => hr _)) (by
    rw [sq]; exact corr_l1 ha.1 ha H) _

end LBlock

namespace LBlock

theorem cube_counts {P : Finset ℤ} {d : ℕ}
    (ht : (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) (H : Finset ℤ) :
    (∑ t ∈ H, (((P.filter (fun n => n+t ∈ P)).card):ℝ)^(2^d : ℕ)) ≤
      (3*(P.card:ℝ))^(2^d : ℕ) := by
  let a (n : ℤ) : ℝ := if n ∈ P then 1 else 0
  have ha : (∀ n, 0 ≤ a n) ∧ (∀ n, n ∉ P → a n = 0) :=
    ⟨fun n => by unfold a; split <;> norm_num, fun _ h => if_neg h⟩
  have h := weighted_correlations ht ha H
  have h₁ (n) (hn : n ∈ P) : a n = 1 := if_pos hn
  have he (t) : (∑ n ∈ P, a n * a (n+t)) = (((P.filter (fun n => n+t ∈ P)).card):ℝ) := by
    rw [← sum_boole (fun n => n+t ∈ P)]
    exact sum_congr rfl fun i hi => by rw [h₁ i hi,one_mul]
  have hm : (∑ n ∈ P, a n ^ 2) = (P.card:ℝ) := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun n hn => by rw [h₁ n hn,one_pow])]
    simp
  simp_rw [he,hm] at h
  exact h

theorem count_pairs {P H : Finset ℤ} (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ H)) :
    (∑ t ∈ H, (((P.filter (fun n => n+t ∈ P)).card):ℝ)) = (P.card:ℝ)^2 := by
  have h := sum_by_shift hh
    (B := fun t => P.filter fun n => n+t ∈ P) (fun _ _ => mem_filter)
    (fun _ _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one,sq] using h

theorem cube_energy {P H : Finset ℤ} {d : ℕ}
    (ht : (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ H))
    {j : ℕ} (hj : 2^d = j+2) :
    (∑ t ∈ H, (((P.filter (fun n => n+t ∈ P)).card):ℝ)^2)^(j+1) ≤
      3^(j+2)*(P.card:ℝ)^(3*j+2) := by
  let r (t) := (((P.filter (fun n => n+t ∈ P)).card):ℝ)
  have h₀ := cube_counts ht H
  rw [hj] at h₀
  have hr (t) : 0 ≤ r t := Nat.cast_nonneg _
  have h₁ := weighted_moment H hr hr j
  simp_rw [← pow_succ',← sq] at h₁
  rw [show (∑ t ∈ H, r t) = (P.card:ℝ)^2 from count_pairs hh] at h₁
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))).trans ?_
  rw [mul_pow,← pow_mul,mul_left_comm,← pow_add,show 2*j+(j+2) = 3*j+2 by omega]

theorem cube_difference_size {P H : Finset ℤ} {d : ℕ}
    (ht : (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < (d+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (d+1) = ∅)) (hh : (∀ i ∈ P, ∀ j ∈ P, i-j ∈ H))
    {j : ℕ} (hj : 2^d = j+1) :
    (P.card:ℝ)^(j+1) ≤ 3^(j+1)*(H.card:ℝ)^j := by
  by_cases hz : P.card = 0
  · rw [hz,Nat.cast_zero,zero_pow (by omega : j+1 ≠ 0)]
    positivity
  have h₀ := cube_counts ht H
  rw [hj] at h₀
  have h₁ := weighted_moment H (w := fun _ => 1) (fun _ => zero_le_one)
    (fun t => show 0 ≤ (((P.filter (fun n => n+t ∈ P)).card):ℝ) from Nat.cast_nonneg _) j
  simp only [one_mul,count_pairs hh,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  rw [← pow_mul,mul_comm 2,pow_mul,sq,mul_pow,← mul_assoc,mul_comm ((H.card:ℝ)^j)] at h₂
  exact le_of_mul_le_mul_right h₂ (by positivity)

end LBlock

namespace LBlock

theorem doubled_set {U : Finset ℤ} {h : ℤ} (hh : ∀ i ∈ U, i+h ∉ U) :
    ∃ W : Finset ℤ, (∀ j ∈ W, ∃ i ∈ U, j = i ∨ j = i+h) ∧
      W.card = 2*U.card ∧ U.card ≤ (W.filter (fun n => n+h ∈ W)).card ∧
      ∀ t : ℤ, 2*(U.filter (fun n => n+t ∈ U)).card ≤ (W.filter (fun n => n+t ∈ W)).card := by
  let σ (n) := n+h
  have hi : Function.Injective σ := fun _ _ h' => add_right_cancel h'
  let W := U ∪ U.image σ
  have hd : Disjoint U (U.image σ) := by
    refine disjoint_left.mpr ?_
    intro i hu hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact hh j hj hu
  have hu (i) (hm : i ∈ U) : i ∈ W ∧ i+h ∈ W :=
    ⟨mem_union_left _ hm,mem_union_right _ (mem_image_of_mem σ hm)⟩
  refine ⟨W,?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_union.mp hj with hm|hm
    · exact ⟨_,hm,Or.inl rfl⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
    exact ⟨i,hi',Or.inr rfl⟩
  · unfold W
    rw [card_union_of_disjoint hd,card_image_of_injective _ hi,two_mul]
  · exact card_le_card fun i hm => mem_filter.mpr (hu i hm)
  intro t
  let X := U.filter fun n => n+t ∈ U
  have hx : X ⊆ U := filter_subset _ _
  have hd' := hd.mono hx (image_mono σ hx)
  have he : (X ∪ X.image σ).card = 2*X.card := by
    rw [card_union_of_disjoint hd',card_image_of_injective _ hi,two_mul]
  change 2*X.card ≤ _
  rw [← he]
  apply card_le_card
  intro j hj
  rcases mem_union.mp hj with hm|hm
  · exact mem_filter.mpr ⟨(hu _ (hx hm)).1,(hu _ (mem_filter.mp hm).2).1⟩
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hm
  refine mem_filter.mpr ⟨(hu _ (hx hi')).2,?_⟩
  unfold σ
  rw [add_right_comm]
  exact (hu _ (mem_filter.mp hi').2).2

theorem cube_shifts {d : ℕ} {V : ℕ → Finset ℤ}
    (hv : (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1)))) (hne : (V d).Nonempty) :
    ∃ U H : Finset ℤ, U ⊆ V 0 ∧ U.Nonempty ∧ H.card = d ∧
      ∀ t ∈ H, U.card ≤ 2*(U.filter (fun n => n+t ∈ U)).card := by
  induction d generalizing V with
  | zero => exact ⟨V 0,∅,Subset.rfl,hne,rfl,by simp⟩
  | succ d ih =>
    obtain ⟨U,H,hu,hU,hH,hh⟩ := ih (V := fun i => V (i+1))
      (fun i hi => hv _ (by omega)) hne
    obtain ⟨h,_,h₀,h₁⟩ := hv 0 (by omega)
    have h₂ (i) (hi : i ∈ U) : i+h ∉ U := fun hm => h₁ _ (hu hi) (hu hm)
    have h₃ : h ∉ H := by
      intro hm
      have hc := hh h hm
      have h₄ : U.filter (fun n => n+h ∈ U) = ∅ :=
        filter_eq_empty_iff.mpr h₂
      rw [h₄,card_empty,mul_zero] at hc
      exact (card_pos.mpr hU).not_ge hc
    obtain ⟨W,hw,he,hw₀,hw'⟩ := doubled_set h₂
    refine ⟨W,insert h H,?_,card_pos.mp (by rw [he]; exact Nat.mul_pos (by norm_num) (card_pos.mpr hU)),by rw [card_insert_of_notMem h₃,hH],?_⟩
    · intro i hm
      obtain ⟨j,hj,rfl|rfl⟩ := hw i hm
      · exact (h₀ _ (hu hj)).1
      · exact (h₀ _ (hu hj)).2
    · intro t ht
      rw [he]
      rcases mem_insert.mp ht with rfl|ht
      · omega
      · exact Nat.mul_le_mul_left 2 ((hh t ht).trans (hw' t))

end LBlock

namespace LBlock

theorem depth_mono {P U : Finset ℤ} {d : ℕ}
    (ht : (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅)) (hu : U ⊆ P) :
    (∀ V : ℕ → Finset ℤ, V 0 = U →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) := by
  intro V he hh
  cases d with
  | zero =>
    rw [he]
    rw [empty_first ht] at hu
    exact Subset.antisymm hu (empty_subset _)
  | succ d =>
    obtain ⟨h,hn,h₀,h₁⟩ := hh 0 (by omega)
    rw [he] at h₀
    exact depth_step ht hn (U := V 1)
      ⟨fun n hv => ⟨hu (h₀ n hv).1,hu (h₀ n hv).2⟩,h₁⟩
      (fun i => V (i+1)) rfl (fun i hi => hh _ (by omega))

theorem counts_force_depth {P : Finset ℤ} {q : ℕ} (hf : (∀ U : Finset ℤ, U ⊆ P → ∀ H : Finset ℤ,
      (∑ t ∈ H, (((U.filter (fun n => n+t ∈ U)).card):ℝ)^(q)) ≤ (3*(U.card:ℝ))^(q))) :
    (∀ V : ℕ → Finset ℤ, V 0 = P →
        (∀ i : ℕ, i < (6^q+1) → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V (6^q+1) = ∅) := by
  intro V he hv
  by_contra h
  obtain ⟨U,H,hu,hU,hH,ht⟩ := cube_shifts hv (nonempty_iff_ne_empty.mpr h)
  rw [he] at hu
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hU
  have h₀ (t) (hm : t ∈ H) : (U.card:ℝ)^q ≤ (2:ℝ)^q*(((U.filter (fun n => n+t ∈ U)).card):ℝ)^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hp.le (by exact_mod_cast ht t hm) _
  have h₁ := sum_le_sum h₀
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hf U hu H) (by positivity))
  rw [mul_pow 3,← mul_assoc] at h₂
  have h₃ := le_of_mul_le_mul_right h₂ (show 0 < (U.card:ℝ)^q by positivity)
  rw [hH,Nat.cast_add,Nat.cast_one,Nat.cast_pow,← mul_pow,
    show ((6:ℕ):ℝ) = 2*3 by norm_num] at h₃
  linarith

theorem correlation_criterion :
    (∃ d : ℕ, ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) ↔
    (∃ q : ℕ, 0 < q ∧ ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ U : Finset ℤ, U ⊆ T → ∀ H : Finset ℤ,
      (∑ t ∈ H, (((U.filter (fun n => n+t ∈ U)).card):ℝ)^(q)) ≤ (3*(U.card:ℝ))^(q)) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) := by
  constructor
  · rintro ⟨d,h⟩
    cases d with
    | zero =>
      obtain ⟨N,hn,T,_,hT,a,_,ha⟩ := h 0 1 le_rfl
      norm_num [empty_first hT,trig] at ha
      exact False.elim (ha.not_ge (Nat.cast_nonneg _))
    | succ d =>
      refine ⟨2^d,by positivity,?_⟩
      intro j A hA
      obtain ⟨N,hn,T,ht,hT,hh⟩ := h j A hA
      exact ⟨N,hn,T,ht,fun _ hu H => cube_counts (depth_mono hT hu) H,hh⟩
  rintro ⟨q,_,h⟩
  refine ⟨6^q+1,?_⟩
  intro j A hA
  obtain ⟨N,hn,T,ht,hT,hh⟩ := h j A hA
  exact ⟨N,hn,T,ht,counts_force_depth hT,hh⟩

end LBlock

open LBlock

/-- Uniform bounds on difference counts of all subfamilies, with no higher moment. -/
def H1 : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ U : Finset ℤ, U ⊆ T → ∀ H : Finset ℤ,
        (∑ t ∈ H, (((U.filter (fun n => n+t ∈ U)).card):ℝ)^q) ≤ (3*(U.card:ℝ))^q) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))

/-- Weighted selection assuming higher moments on every nonzero translation overlap. -/
def H2 : Prop :=
  ∀ l : ℕ, ∀ K : ℝ, 1 ≤ K → ∃ R : ℝ, 0 < R ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ N : ℕ, 0 < N → ∀ T : Finset ℤ, (∀ n ∈ T, 2*|(n:ℝ)| < N) →
    (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
        (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) →
    ∀ w : ℤ → ℝ, (∀ n ∈ T, 0 ≤ w n) →
    ∃ U : Finset ℤ, U ⊆ T ∧ δ*(∑ n ∈ T, w n) ≤ (∑ n ∈ U, w n) ∧
      (∀ a : ℤ → ℂ, N*(R*Real.sqrt (∑ n ∈ U, ‖a n‖ ^ 2)) ≤ (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖))

theorem H1_iff_depth : H1 ↔
    (∃ d : ℕ, ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ V : ℕ → Finset ℤ, V 0 = T →
        (∀ i : ℕ, i < d → ∃ h : ℤ, h ≠ 0 ∧
          (∀ n ∈ V (i+1), n ∈ V i ∧ n+h ∈ V i) ∧ (∀ n ∈ V (i+1), n+h ∉ V (i+1))) → V d = ∅) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :=
  correlation_criterion.symm

theorem H1_iff_overlap : H1 ↔
    (∃ l : ℕ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :=
  H1_iff_depth.trans first_criterion

theorem necessary (h : ∃ S : Set ℤ, IsTrueLambda 2 S) : H1 := by
  obtain ⟨S,hS⟩ := h
  exact H1_iff_depth.mpr (cube_necessary hS)

theorem selection_without_obstruction (h : ¬ H1) : H2 := by
  intro l K hK
  have hh : ¬(∀ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ N : ℕ, 0 < N ∧ ∃ T : Finset ℤ,
      (∀ n ∈ T, 2*|(n:ℝ)| < N) ∧
      (∀ h : ℤ, h ≠ 0 → ∀ U : Finset ℤ,
      (∀ n ∈ U, n ∈ T ∧ n+h ∈ T) →
      (∀ a : ℤ → ℂ, (∑ n ∈ U, ‖a n‖ ^ 2) ≤ 1 →
      (∑ k ∈ range N, ‖trig U a ((k:ℝ)/N)‖^(2+1/((l:ℝ)+1))) ≤ (N:ℝ)*(K))) ∧
      ∃ a : ℤ → ℂ, (∑ n ∈ T, ‖a n‖ ^ 2) ≤ 1 ∧
        (N:ℝ)*A < (∑ k ∈ range N, ‖trig T a ((k:ℝ)/N)‖^(2+1/((j:ℝ)+1)))) :=
    fun hf => h (H1_iff_overlap.mpr ⟨l,K,hK,hf⟩)
  push Not at hh
  obtain ⟨j,A,hA,hb⟩ := hh
  obtain ⟨R,hR,hc⟩ := ceiling_lower (test_exponent j) hA
  refine ⟨R,hR,1,zero_lt_one,le_rfl,?_⟩
  intro N hn T ht ho w _
  exact ⟨T,Subset.rfl,by rw [one_mul],hc N hn T ht (hb N hn T ht ho)⟩

theorem main : H1 → H2 → type_of% @OMA.S_true_2_sets_p_0110.main := by
  intro h₁ h₂
  exact selection_suffices (H1_iff_overlap.mp h₁) h₂

end OMA.R_true_2_sets_p_0110_R1
