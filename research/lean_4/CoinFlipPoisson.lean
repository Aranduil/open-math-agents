import OMAReductions.R_mo_119134_R1

/-! Exact convergence of the binomial coin-flip sum to the Skellam factorial series.
This proves H1 of @ashikul's pending PR 174718. @davidNbreslauer gave the
Poisson-limit and transcendence arguments in desk note 807885. -/
open Filter Asymptotics Finset
open scoped Topology BigOperators
open OMA.S_mo_119134
noncomputable section
namespace CoinFlipPoisson

def flip (m : ℕ) : ℝ := 1 / (2 * (m:ℝ))

def weight (m r s k : ℕ) : ℝ :=
  if k < m-r-s+1 then
    ((m+r).choose k : ℝ) * flip m ^ k *
    (((m-r).choose (k+s) : ℝ) * flip m ^ (k+s)) *
    (1-flip m)^(2*m-(2*k+s))
  else 0

def kernel (s k : ℕ) : ℝ :=
  1 / ((2:ℝ)^(2*k+s) * (k.factorial:ℝ) * ((k+s).factorial:ℝ))

lemma finite_sum (m r s : ℕ) :
    netGainProbability m r s = ∑' k, weight m r s k := by
  rw [tsum_eq_sum (s := range (m-r-s+1)) (fun k hk => by
    unfold weight
    exact if_neg (fun h => hk (mem_range.mpr h)))]
  apply sum_congr rfl
  intro k hk
  simp only [weight, if_pos (mem_range.mp hk), flip]
  rw [show 2*k+s = k+(k+s) by omega, pow_add]
  ring

lemma flip_lim : Tendsto flip atTop (𝓝 0) := by
  have hh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2:ℝ)
  simpa only [mul_zero] using hh.congr (fun m => by unfold flip; ring)

/-- A binomial coefficient at a varying sample size, scaled by the actual flip probability. -/
lemma choose_scaled (k : ℕ) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hmean : Tendsto (fun m => (u m:ℝ)*flip m) atTop (𝓝 (1/2))) :
    Tendsto (fun m => ((u m).choose k : ℝ)*flip m^k) atTop
      (𝓝 ((1/2:ℝ)^k / k.factorial)) := by
  have ha := ((isEquivalent_choose k).comp_tendsto hu).mul
    (IsEquivalent.refl (u := fun m => flip m^k))
  apply ha.tendsto_nhds_iff.mpr
  convert (hmean.pow k).div_const (k.factorial:ℝ) using 1
  ext m
  simp [Function.comp_def, mul_pow]; ring

lemma mean_add (r : ℕ) : Tendsto (fun m : ℕ => ((m+r:ℕ):ℝ)*flip m) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun m => (1/2:ℝ)+(r:ℝ)*flip m) atTop (𝓝 (1/2)) := by
    simpa using tendsto_const_nhds.add (flip_lim.const_mul (r:ℝ))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  dsimp [flip]
  push_cast
  field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)]

lemma mean_sub (r : ℕ) : Tendsto (fun m : ℕ => ((m-r:ℕ):ℝ)*flip m) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun m => (1/2:ℝ)-(r:ℝ)*flip m) atTop (𝓝 (1/2)) := by
    simpa using tendsto_const_nhds.sub (flip_lim.const_mul (r:ℝ))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (r+1)] with m hm
  dsimp [flip]
  rw [Nat.cast_sub (by omega)]
  field_simp [show (m:ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)]

lemma noflip_lim (q : ℕ) : Tendsto (fun m => (1-flip m)^(2*m-q)) atTop (𝓝 (Real.exp (-1))) := by
  have h2 : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop.mpr; intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  have he : Tendsto (fun m => (1-flip m)^(2*m)) atTop (𝓝 (Real.exp (-1))) := by
    apply ((Real.tendsto_one_add_div_pow_exp (-1)).comp h2).congr
    intro m
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, flip, neg_div, sub_eq_add_neg]
  have h1 : Tendsto (fun m => (1-flip m)^q) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub flip_lim).pow q
  have hh := he.mul (h1.inv₀ (by norm_num))
  simp only [inv_one, mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (q+1)] with m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hpos : flip m < 1 := by rw [flip, div_lt_one (by positivity)]; linarith
  exact (pow_sub₀ _ (by linarith) (by omega)).symm

lemma weight_lim (r s k : ℕ) : Tendsto (fun m => weight m r s k) atTop
    (𝓝 (Real.exp (-1) * kernel s k)) := by
  have hplus : Tendsto (fun m : ℕ => m+r) atTop atTop := by
    apply tendsto_atTop.mpr; intro t
    filter_upwards [eventually_ge_atTop t] with m hm
    omega
  have hminus : Tendsto (fun m : ℕ => m-r) atTop atTop := by
    apply tendsto_atTop.mpr; intro t
    filter_upwards [eventually_ge_atTop (t+r)] with m hm
    omega
  have hh := ((choose_scaled k _ hplus (mean_add r)).mul
    (choose_scaled (k+s) _ hminus (mean_sub r))).mul (noflip_lim (2*k+s))
  convert hh.congr' (f₂ := fun m => weight m r s k) ?_ using 1
  · congr 1
    dsimp [kernel]
    rw [show 2*k+s = k+(k+s) by omega, pow_add]
    simp only [div_pow, one_pow]
    ring
  · filter_upwards [eventually_ge_atTop (r+s+k)] with m hm
    simp [weight, show k < m-r-s+1 by omega]

lemma weight_bound (r s : ℕ) : ∀ᶠ m in atTop, ∀ k, ‖weight m r s k‖ ≤ (1/2:ℝ)^k := by
  filter_upwards [eventually_ge_atTop (r+1)] with m hm
  intro k
  unfold weight
  split
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hr : r ≤ m := by omega
    have hp : 0 ≤ flip m := by unfold flip; positivity
    have hp1 : flip m ≤ 1 := by rw [flip, div_le_one (by positivity)]; linarith
    have hmain (u j : ℕ) :
        (u.choose j:ℝ)*flip m^j ≤ ((u:ℝ)*flip m)^j := by
      rw [mul_pow]; gcongr
      exact_mod_cast Nat.choose_le_pow u j
    have hL : ((m+r:ℕ):ℝ)*flip m ≤ 1 := by
      dsimp [flip]; push_cast; field_simp; exact_mod_cast (show m+r ≤ m*2 by omega)
    have hR : ((m-r:ℕ):ℝ)*flip m ≤ 1/2 := by
      dsimp [flip]; rw [Nat.cast_sub hr]; field_simp; linarith
    have L := (hmain (m+r) k).trans (pow_le_one₀ (by positivity) hL)
    have R := (hmain (m-r) (k+s)).trans
      ((pow_le_pow_left₀ (by positivity) hR _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ k+s by omega)))
    have T : (1-flip m)^(2*m-(2*k+s)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 1 * (1/2:ℝ)^k * 1 := by gcongr
      _ = _ := by ring
  · simp

theorem factorial_series_limit : OMA.R_mo_119134_R1.H1 := by
  intro r s
  change Tendsto _ atTop (𝓝 (Real.exp (-1) * ∑' k, kernel s k))
  simp_rw [finite_sum]
  rw [← tsum_mul_left]
  exact tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (weight_lim r s) (weight_bound r s)

def f (s : ℕ) : ℝ := Real.exp (-1) * ∑' k : ℕ,
    1 / ((2 : ℝ) ^ (2*k+s) * (k.factorial : ℝ) * ((k+s).factorial : ℝ))

/-- The locally scoped recurrence in @ashikul's PR 174718, made reusable here. -/
lemma recurrence (s : ℕ) : f (s+2) = f s - 2 * ((s:ℝ)+1) * f (s+1) := by
  let A (k j : ℕ) : ℝ := 1 / ((2:ℝ) ^ (2*k+j) * (k.factorial:ℝ) * ((k+j).factorial:ℝ))
  let C := 2 * ((s:ℝ)+1)
  have hs (j : ℕ) : Summable (fun k => A k j) := by
    have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    apply Summable.of_nonneg_of_le (fun k => by dsimp [A]; positivity) ?_ hg
    intro k
    dsimp only [A]
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have hpow : (2:ℝ)^k ≤ 2^(2*k+j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hk : (1:ℝ) ≤ (k.factorial:ℝ) := by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos _)
    have hj : (1:ℝ) ≤ ((k+j).factorial:ℝ) := by exact_mod_cast (show 1 ≤ (k+j).factorial from Nat.factorial_pos _)
    exact hpow.trans ((le_mul_of_one_le_right (by positivity) hk).trans (le_mul_of_one_le_right (by positivity) hj))
  let d (k : ℕ) := A k s - C * A k (s+1)
  have hz : d 0 = 0 := by
    dsimp only [d, A, C]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
      pow_succ (2:ℝ) s, Nat.factorial_succ s, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp (disch := positivity); ring
  have hstep (k : ℕ) : d (k+1) = A k (s+2) := by
    dsimp only [d, A, C]
    simp only [show 2 * (k+1) + s = 2*k+(s+2) by omega,
      show 2 * (k+1) + (s+1) = (2*k+(s+2))+1 by omega,
      show k+1+s = (k+s)+1 by omega,
      show k+1+(s+1) = (k+s+1)+1 by omega,
      show k+(s+2) = (k+s+1)+1 by omega,
      pow_succ (2:ℝ) (2*k+(s+2)), Nat.factorial_succ k,
      Nat.factorial_succ (k+s+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp (disch := positivity); ring
  have hd : Summable d := (hs s).sub ((hs (s+1)).mul_left C)
  have ht : (∑' k, A k (s+2)) = (∑' k, A k s) - C * ∑' k, A k (s+1) := calc
    _ = ∑' k, d (k+1) := tsum_congr fun k => (hstep k).symm
    _ = ∑' k, d k := by simpa only [hz, zero_add] using hd.tsum_eq_zero_add.symm
    _ = _ := by
      dsimp only [d]
      rw [(hs s).tsum_sub ((hs (s+1)).mul_left C), tsum_mul_left]
  change Real.exp (-1) * (∑' k, A k (s+2)) =
    Real.exp (-1) * (∑' k, A k s) - C * (Real.exp (-1) * ∑' k, A k (s+1))
  rw [ht]
  ring

lemma kernel_bound (s k : ℕ) : kernel s k ≤ (1/2:ℝ)^s * (1/2:ℝ)^k := by
  dsimp [kernel]
  rw [← pow_add, one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have hk : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hs : (1:ℝ) ≤ (k+s).factorial := by exact_mod_cast Nat.factorial_pos (k+s)
  calc
    _ ≤ (2:ℝ)^(2*k+s) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) hk).trans (le_mul_of_one_le_right (by positivity) hs)

lemma sum_kernel (s : ℕ) : Summable (kernel s) :=
  Summable.of_nonneg_of_le (fun k => by dsimp [kernel]; positivity) (kernel_bound s)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((1/2:ℝ)^s))

lemma f_pos (s : ℕ) : 0 < f s := by
  change 0 < Real.exp (-1) * ∑' k, kernel s k
  refine mul_pos (Real.exp_pos _) ((sum_kernel s).tsum_pos (fun k => ?_) 0 ?_) <;>
    dsimp [kernel] <;> positivity

lemma f_lim : Tendsto f atTop (𝓝 0) := by
  have hgeo : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb (s : ℕ) : f s ≤ Real.exp (-1) * ((1/2:ℝ)^s * (1-(1/2:ℝ))⁻¹) := by
    change Real.exp (-1) * ∑' k, kernel s k ≤ _
    gcongr
    have := (sum_kernel s).tsum_le_tsum (kernel_bound s) (hgeo.mul_left ((1/2:ℝ)^s))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at this
    exact this
  apply squeeze_zero (fun s => (f_pos s).le) hb
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const
    (1-(1/2:ℝ))⁻¹).const_mul (Real.exp (-1))

/-- The order recurrence and positivity rule out rational relations with zero right side. -/
theorem initial_independent (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (a:ℝ)*f 0+(b:ℝ)*f 1 ≠ 0 := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    simp [show f 0 ≠ 0 from (f_pos 0).ne'] at h
    exact hab.elim (fun ha => ha h) (fun hb => hb rfl)
  let c : ℝ := b / f 0
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast hb) (f_pos 0).ne'
  have integral (s : ℕ) : ∃ z : ℤ, c*f s = z := by
    induction s using Nat.twoStepInduction with
    | zero => exact ⟨b, by dsimp [c]; field_simp [(f_pos 0).ne']⟩
    | one => exact ⟨-a, by dsimp [c]; push_cast; field_simp [(f_pos 0).ne']; linarith⟩
    | more n h₀ h₁ =>
      obtain ⟨z, hz⟩ := h₀
      obtain ⟨w, hw⟩ := h₁
      refine ⟨z-2*((n:ℤ)+1)*w, ?_⟩
      rw [recurrence]; push_cast
      linear_combination hz - 2*((n:ℝ)+1)*hw
  have hone (s : ℕ) : 1 ≤ |c*f s| := by
    obtain ⟨z, hz⟩ := integral s
    have hz' : z ≠ 0 := by
      intro hzero
      have := mul_ne_zero hc (f_pos s).ne'
      simp_all
    rw [hz, ← Int.cast_abs]
    have hzpos : (0:ℤ) < |z| := abs_pos.mpr hz'
    exact_mod_cast (show (1:ℤ) ≤ |z| from by omega)
  have hlim : Tendsto (fun s => |c*f s|) atTop (𝓝 0) := by simpa using (f_lim.const_mul c).abs
  obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  linarith [hone s]

open Polynomial in
/-- Polynomial part after the substitution x=t² in a half-integral asymptotic expansion. -/
def HalfExpansion (F : ℝ → ℝ) : Prop :=
  ∀ p : ℝ[X], ∃ q : ℝ[X], Tendsto (fun t : ℝ => p.eval (t^2)*F (t^2) - t*q.eval (t^2)) atTop (𝓝 0)

open Polynomial in
theorem no_constant_term {F G : ℝ → ℝ} (hF : HalfExpansion F) (hG : HalfExpansion G)
    (p q r : ℝ[X]) (h : ∀ x : ℝ, 0 < x → p.eval x + q.eval x * F x + r.eval x * G x = 0) :
    p.eval 1 = 0 := by
  obtain ⟨v, hv⟩ := hF q
  obtain ⟨w, hw⟩ := hG r
  let S : ℝ[X] := p.comp (X^2) + X*(v+w).comp (X^2)
  have hlim : Tendsto (fun t : ℝ => S.eval t) atTop (𝓝 0) := by
    have hlim' := (hv.add hw).neg
    simp only [add_zero, neg_zero] at hlim'
    apply hlim'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [S]
    simp only [eval_add, eval_comp, eval_pow, eval_X, eval_mul]
    linarith [h (t^2) (sq_pos_of_pos ht)]
  have hs : S = 0 := leadingCoeff_eq_zero.mp ((S.tendsto_nhds_iff.mp hlim).1)
  have hplus := congrArg (Polynomial.eval (1:ℝ)) hs
  have hminus := congrArg (Polynomial.eval (-1:ℝ)) hs
  simp [S, eval_comp] at hplus hminus
  linarith

def tiltedBessel (s : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑' k : ℕ, x^(2*k+s) * kernel s k

lemma tilted_one (s : ℕ) : tiltedBessel s 1 = f s := by simp [tiltedBessel, kernel, f]

open Polynomial in
/-- The degree-one lifting conclusion of Beukers' theorem for (1,F,G) at x=1.
Taking real parts allows real polynomial coefficients for this real relation. -/
def LinearLift (F G : ℝ → ℝ) : Prop :=
  ∀ a b : ℤ, ∀ c : ℚ, (a:ℝ)*F 1 + (b:ℝ)*G 1 = c →
    ∃ p q r : ℝ[X], p.eval 1 = -(c:ℝ) ∧
      ∀ x : ℝ, 0 < x → p.eval x + q.eval x * F x + r.eval x * G x = 0

/-- Only the published lifting theorem and the large-argument Bessel expansions are premises. -/
theorem irrational_input
    (lift : LinearLift (tiltedBessel 0) (tiltedBessel 1))
    (h₀ : HalfExpansion (tiltedBessel 0)) (h₁ : HalfExpansion (tiltedBessel 1)) :
    OMA.R_mo_119134_R1.H2 := by
  intro a b hab
  change Irrational ((a:ℝ)*f 0+(b:ℝ)*f 1)
  rintro ⟨c, hc⟩
  have hr : (a:ℝ)*tiltedBessel 0 1+(b:ℝ)*tiltedBessel 1 1 = c := by simpa only [tilted_one] using hc.symm
  obtain ⟨p,q,r,hp,hrel⟩ := lift a b c hr
  have hz := no_constant_term h₀ h₁ p q r hrel
  have : (c:ℝ) = 0 := by linarith
  exact initial_independent a b hab (hc.symm.trans this)

theorem coin_limit_and_irrational
    (lift : LinearLift (tiltedBessel 0) (tiltedBessel 1))
    (h₀ : HalfExpansion (tiltedBessel 0)) (h₁ : HalfExpansion (tiltedBessel 1)) :
    type_of% @OMA.S_mo_119134.main :=
  OMA.R_mo_119134_R1.main factorial_series_limit (irrational_input lift h₀ h₁)

end CoinFlipPoisson
#print axioms CoinFlipPoisson.coin_limit_and_irrational
#print axioms CoinFlipPoisson.initial_independent
#print axioms CoinFlipPoisson.factorial_series_limit
