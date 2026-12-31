import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Arith.Lcm
section
section
namespace OAT.Arith
open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)
public def denom (m k:ℕ):ℕ:= ∏ i ∈ range k,lcmUpto (m / (i+1))
namespace denom
variable {m k n l:ℕ}
theorem pos (m k:ℕ):0 < denom m k:= prod_pos fun _ _ => lcmUpto_pos _
@[simp] theorem ne_zero (m k:ℕ):denom m k ≠ 0:= (pos m k).ne'
@[simp] theorem zero (m:ℕ):denom m 0 = 1:= prod_range_zero _
@[simp] theorem one (m:ℕ):denom m 1 = lcmUpto m:= by simp [denom]
theorem succ (m k:ℕ):denom m (k+1) = denom m k * lcmUpto (m / (k+1)) :=
  prod_range_succ _ _
theorem log_bound (m k:ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k):= by
  rw [denom,Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto,Rat.cast_inv,Rat.cast_natCast,mul_assoc,← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 4)]
private theorem layerSum {ι:Type*} {s:Finset ι} {f:ι→ ℕ} {M:ℕ}
    (h:∀ i ∈ s,f i ≤ M) :
    ∑ i ∈ s,f i = ∑ b ∈ range M,#{i ∈ s | b < f i}:= by
  trans ∑ b ∈ range M,∑ i ∈ s,if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have:{b ∈ range M | b < f i} = range (f i):= by
    ext; simp; specialize h i hi; omega
  simp [sum_boole,this]
theorem factorization (k:ℕ) {M p:ℕ} (h:m ≤ M) (hp:p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M,min k (m / p^(b+1)):= by
  rw [denom,Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'),Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M:= M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x:ℕ):b < Nat.log p x ↔ p^(b+1) ≤ x:= by
    obtain rfl | hx:= eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have:{i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))):= by
    have hz:= hp.pos
    ext i
    simp only [mem_filter,mem_range,hs,lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this,card_range]
theorem dvd_mono (hm:m ≤ n) (hk:k ≤ l):denom m k ∣ denom n l:= by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp,factorization _ le_rfl hp]
  gcongr
theorem mul_dvd_add (m k n l:ℕ) :
    denom m k * denom n l ∣ denom (m+n) (k+l):= by
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (ne_zero _ _) (ne_zero _ _))
    (ne_zero _ _)).mp fun p hp => ?_
  rw [Nat.factorization_mul (ne_zero _ _) (ne_zero _ _),Finsupp.add_apply,
    factorization _ (Nat.le_add_right m n) hp,factorization _ (Nat.le_add_left n m) hp,
    factorization _ le_rfl hp,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have:m / p^(b+1) + n / p^(b+1) ≤ (m + n) / p^(b+1):= Nat.div_add_div_le_add_div
  omega
theorem dvd_self (hm:0 < m):m ∣ denom m 1:= by
  rw [one,Nat.lcmUpto]
  exact dvd_lcm (f:= id) (mem_Icc.mpr ⟨hm,le_rfl⟩)
theorem prod_dvd {ι:Type*} {s:Finset ι} {f:ι→ ℕ} (h:∀ i ∈ s,0 < f i)
    (hm:∑ i ∈ s,f i ≤ m) (hk:#s ≤ k) :
    ∏ i ∈ s,f i ∣ denom m k:= by
  classical
  refine dvd_trans ?_ (dvd_mono hm hk)
  clear hm hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,add_comm #s]
    exact (mul_dvd_mul (dvd_self h.1) (ih h.2)).trans (mul_dvd_add _ _ _ _)
theorem prod_dvd_of_injOn {ι:Type*} {s:Finset ι} {f:ι→ ℕ} (hinj:Set.InjOn f s)
    (h:∀ i ∈ s,0 < f i) (hm:∀ i ∈ s,f i ≤ m) (hk:#s ≤ k) :
    ∏ i ∈ s,f i ∣ denom m k:= by
  have hz:= fun i hi => (h i hi).ne'
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hz) (ne_zero _ _)).mp
    fun p hp => ?_
  rw [Nat.factorization_prod hz,Finsupp.finsetSum_apply,factorization _ le_rfl hp,
    layerSum (fun i hi => (Nat.factorization_lt p (hz i hi)).le.trans (hm i hi))]
  refine sum_le_sum fun b _ => le_min ((card_filter_le _ _).trans hk) ?_
  refine le_trans (b:= #(Icc 1 (m/p^(b+1)))) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => f i / p^(b+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi,hd⟩:= mem_filter.mp hi
    replace hd:= (hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h i hi) hd) (pow_pos hp.pos _),
      Nat.div_le_div_right (hm i hi)⟩
  · intro i hi j hj eq
    obtain ⟨hi,hd⟩:= mem_filter.mp hi
    obtain ⟨hj,he⟩:= mem_filter.mp hj
    apply hinj hi hj
    simpa only [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd),
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz j hj)).mpr he)] using
      congrArg (· * p^(b+1)) eq
end denom
end OAT.Arith
end
end

-- Shared.AnalyticMatrix
section
section
namespace OAT
open Matrix
variable {m n p 𝕜 E:Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x:E}
    [Fintype n]
lemma analyticAt_matrix_mul (A:E→ Matrix m n 𝕜) (B:E→ Matrix n p 𝕜)
    (hA:∀ i j,AnalyticAt 𝕜 (fun z => A z i j) x)
    (hB:∀ i j,AnalyticAt 𝕜 (fun z => B z i j) x) (i:m) (j:p) :
    AnalyticAt 𝕜 (fun z => (A z * B z) i j) x:= by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)
variable [DecidableEq n]
section
variable (A:E→ Matrix n n 𝕜)
    (hA:∀ i j,AnalyticAt 𝕜 (fun z => A z i j) x)
include hA
lemma analyticAt_det:AnalyticAt 𝕜 (fun z => (A z).det) x:= by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)
lemma analyticAt_adjugate (i j) :
    AnalyticAt 𝕜 (fun z => (A z).adjugate i j) x:= by
  simp only [adjugate_apply]
  apply analyticAt_det
  intro i' j'
  by_cases h:i' = j
  · subst i'
    simp only [updateRow_self]
    exact analyticAt_const
  · simp only [updateRow_ne h]
    exact hA i' j'
lemma analyticAt_matrix_inv (hne:(A x).det ≠ 0) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹ i j) x:= by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((analyticAt_det A hA).inv hne).mul (analyticAt_adjugate A hA i j)
end
lemma analyticAt_GL_inv (A:E→ GL n 𝕜)
    (hA:∀ i j,AnalyticAt 𝕜 (fun z => (A z).val i j) x) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹.val i j) x:= by
  simp only [GeneralLinearGroup.coe_inv]
  exact analyticAt_matrix_inv _ hA (Matrix.isUnits_det_units (A x)).ne_zero i j
end OAT
end
end

-- Shared.PowBound
section
section
noncomputable section
namespace OAT
open Filter
variable {α:Type*}
public def PowBound (f B:α→ ℝ):Prop :=
  ∃ n:ℕ,∀ x,|f x| ≤ (max 2 |B x|)^n
namespace PowBound
variable {B f g:α→ ℝ}
lemma eventual (hf:PowBound f B) :
    ∀ᶠ n:ℕ in atTop,∀ x,|f x| ≤ (max 2 |B x|)^n:= by
  obtain ⟨n,h⟩:= hf
  filter_upwards [eventually_ge_atTop n] with n' hn x
  exact (h x).trans (pow_le_pow_right₀ (le_max_of_le_left one_le_two) hn)
lemma bound (hf:PowBound f B) :
    ∀ᶠ n:ℕ in atTop,∀ x,2 ≤ B x→ f x ≤ B x ^ n:= by
  filter_upwards [hf.eventual] with n h x hx
  have hx':0 ≤ B x:= zero_le_two.trans hx
  simpa [abs_of_nonneg hx',max_eq_right hx] using (le_abs_self _).trans (h x)
lemma self (B:α→ ℝ):PowBound (B:= B) B :=
  ⟨1,fun _ => by simp⟩
lemma arg:PowBound (fun x:ℝ => x) (fun x => x):= self _
lemma const (c:ℝ):PowBound (B:= B) (fun _ => c):= by
  obtain ⟨n,h⟩:= pow_unbounded_of_one_lt |c| one_lt_two
  exact ⟨n,fun _ => h.le.trans (pow_le_pow_left₀ zero_le_two (le_max_left ..) _)⟩
lemma mono (hg:PowBound g B) (h:∀ x,|f x| ≤ |g x|):PowBound f B :=
  hg.imp fun _ hn x => (h x).trans (hn x)
lemma of_le (hg:PowBound g B) (h₀:∀ x,0 ≤ f x) (h:∀ x,f x ≤ g x):PowBound f B :=
  hg.mono fun x => by rw [abs_of_nonneg (h₀ x)]; exact (h x).trans (le_abs_self _)
lemma add (hf:PowBound f B) (hg:PowBound g B) :
    PowBound (B:= B) (fun x => f x + g x):= by
  obtain ⟨n,h,k⟩:= (hf.eventual.and hg.eventual).exists
  refine ⟨n+1,fun x => (abs_add_le ..).trans ((add_le_add (h x) (k x)).trans ?_)⟩
  rw [← two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_left ..)
    (pow_nonneg (le_max_of_le_left zero_le_two) _)
lemma neg (hf:PowBound f B):PowBound (B:= B) (fun x => -f x) :=
  hf.mono fun x => by simp
lemma sub (hf:PowBound f B) (hg:PowBound g B) :
    PowBound (B:= B) (fun x => f x - g x):= by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma mul (hf:PowBound f B) (hg:PowBound g B) :
    PowBound (B:= B) (fun x => f x * g x):= by
  obtain ⟨m,h⟩:= hf
  obtain ⟨n,k⟩:= hg
  refine ⟨m+n,fun x => ?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))
lemma pow (hf:PowBound f B) (m:ℕ) :
    PowBound (B:= B) (fun x => f x ^ m):= by
  obtain ⟨n,h⟩:= hf
  refine ⟨n*m,fun x => ?_⟩
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _
lemma abs (hf:PowBound f B):PowBound (B:= B) (fun x => |f x|) :=
  hf.mono fun x => by simp
lemma max (hf:PowBound f B) (hg:PowBound g B) :
    PowBound (B:= B) (fun x => max (f x) (g x)):= by
  obtain ⟨n,h,k⟩:= (hf.eventual.and hg.eventual).exists
  refine ⟨n,fun x => ?_⟩
  beta_reduce
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle]; exact k x
  · rw [max_eq_left hle]; exact h x
lemma ceil (hf:PowBound f B) :
    PowBound (B:= B) (fun x => ⌈f x⌉₊) :=
  (hf.abs.add (const 1)).of_le (fun _ => Nat.cast_nonneg _) fun _ =>
    (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le
lemma comp {β:Type*} (hf:PowBound f B) (u:β→ α) :
    PowBound (fun x => f (u x)) (fun x => B (u x)) :=
  hf.imp fun _ h x => h (u x)
lemma trans (hf:PowBound f g) (hg:PowBound g B) :
    PowBound f B:= by
  obtain ⟨n,h⟩:= hf
  exact (((const 2).max hg.abs).pow n).mono
    fun x => (h x).trans (le_abs_self _)
end PowBound
end OAT
end
end
end

-- Shared.TateAlgebra
section
section
noncomputable section
open Filter
open scoped Topology
namespace PowerSeries
variable (K:Type*) [NormedField K] [IsUltrametricDist K]
public def restrictedSubalgebra (r:ℝ):Subalgebra K (PowerSeries K) where
  carrier:= {f | IsRestricted r f}
  add_mem':= PowerSeries.isRestricted.add r
  mul_mem':= PowerSeries.isRestricted.mul r
  algebraMap_mem':= PowerSeries.isRestricted_C r
public def Tate (r:ℝ):Type _:= restrictedSubalgebra K r
deriving CommRing,Algebra K
namespace Tate
variable {K} {r:ℝ}
public def forget:Tate K r →ₐ[K] PowerSeries K:= (restrictedSubalgebra K r).val
public instance:CoeOut (Tate K r) (PowerSeries K):= ⟨forget⟩
lemma forget_injective:Function.Injective (forget (K:= K) (r:= r)) :=
  Subtype.val_injective
lemma ext {f g:Tate K r}
    (h:∀ i:ℕ,coeff i (forget f) = coeff i (forget g)):f = g :=
  forget_injective (PowerSeries.ext h)
lemma restricted (f:Tate K r):IsRestricted r (forget f):= f.2
@[simp]
lemma forget_algebraMap (a:K):forget (algebraMap K (Tate K r) a) = C a:= rfl
public def var:Tate K r :=
  ⟨X,by
    rw [show (X:K⟦X⟧) = monomial 1 1 by ext; rw [coeff_monomial,coeff_X]]
    exact PowerSeries.isRestricted_monomial r 1 1⟩
@[simp] lemma forget_var:forget (var:Tate K r) = X:= rfl
public instance:Norm (Tate K r) where
  norm f:= gaussNorm norm r (forget f)
lemma norm_eq (f:Tate K r) :
    ‖f‖ = ⨆ i:ℕ,‖coeff i (forget f)‖ * r ^ i :=
  gaussNorm_eq norm r _
lemma hasGaussNorm (f:Tate K r):HasGaussNorm norm r (forget f) :=
  ((PowerSeries.isRestricted_iff' r _).mp f.restricted).bddAbove_range
lemma coeff_le (f:Tate K r) (i:ℕ) :
    ‖coeff i (forget f)‖ * r ^ i ≤ ‖f‖ :=
  le_gaussNorm norm r _ f.hasGaussNorm i
lemma norm_le_iff {f:Tate K r} {a:ℝ} :
    ‖f‖ ≤ a ↔ ∀ i:ℕ,‖coeff i (forget f)‖ * r ^ i ≤ a :=
  norm_eq f ▸ ciSup_le_iff f.hasGaussNorm
variable [hr:Fact (0 < r)]
lemma norm_add_le_max (f g:Tate K r) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  gaussNorm_add_le_max norm r (forget f) (forget g) hr.out.le norm_nonneg
    IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm
lemma normedSpaceCore:NormedSpace.Core K (Tate K r) where
  norm_nonneg f:= gaussNorm_nonneg norm r (forget f) norm_nonneg
  norm_smul c f:= by
    rw [norm_eq,norm_eq,Real.mul_iSup_of_nonneg (norm_nonneg _)]
    simp only [map_smul,norm_smul,mul_assoc]
  norm_triangle f g:= by
    have h (f:Tate K r):0 ≤ ‖f‖:= gaussNorm_nonneg norm r (forget f) norm_nonneg
    exact (norm_add_le_max f g).trans <|
      max_le (le_add_of_nonneg_right (h g)) (le_add_of_nonneg_left (h f))
  norm_eq_zero_iff f :=
    (gaussNorm_eq_zero_iff norm r (forget f) norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) hr.out f.hasGaussNorm).trans (map_eq_zero_iff _ forget_injective)
public instance:NormedAddCommGroup (Tate K r):= .ofCore normedSpaceCore
public instance:IsUltrametricDist (Tate K r) :=
  .isUltrametricDist_of_isNonarchimedean_norm norm_add_le_max
public instance:NormedCommRing (Tate K r) where
  dist_eq:= dist_eq_norm_neg_add
  norm_mul_le f g:= by
    refine norm_le_iff.mpr fun i => ?_
    rw [map_mul,coeff_mul]
    obtain ⟨⟨a,b⟩,h,hmax⟩:= IsUltrametricDist.exists_norm_finsetSum_le (Finset.HasAntidiagonal.antidiagonal i)
      (fun x => coeff x.1 (forget f) * coeff x.2 (forget g))
    obtain rfl:a + b = i:= Finset.HasAntidiagonal.mem_antidiagonal.mp (h ⟨(i,0),by simp⟩)
    exact (mul_le_mul_of_nonneg_right hmax (pow_nonneg hr.out.le _)).trans <| by
      rw [pow_add,norm_mul,mul_mul_mul_comm]
      exact mul_le_mul (f.coeff_le _) (g.coeff_le _) (by have:= hr.out; positivity) (norm_nonneg _)
public instance:NormedAlgebra K (Tate K r) where
  norm_smul_le c f:= (normedSpaceCore.norm_smul c f).le
@[simp] lemma norm_var:‖(var:Tate K r)‖ = r:= by
  refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
  · rw [forget_var,coeff_X]
    split
    · subst i; simp
    · simpa using hr.out.le
  · simpa [coeff_X] using (var:Tate K r).coeff_le 1
public instance:NormOneClass (Tate K r) where
  norm_one:= by
    refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
    · rw [map_one,coeff_one]
      split
      · subst i; simp
      · simp
    · simpa using (1:Tate K r).coeff_le 0
lemma lipschitzWith_coeff (i:ℕ) :
    LipschitzWith ((r ^ i)⁻¹).toNNReal (fun f:Tate K r => coeff i (forget f)):= by
  have hr':0 < r ^ i:= pow_pos hr.out _
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr'.le),← div_eq_inv_mul,
    le_div_iff₀ hr',dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact coeff_le _ _
lemma continuous_coeff (i:ℕ) :
    Continuous (fun f:Tate K r => coeff i (forget f)) :=
  (lipschitzWith_coeff i).continuous
public instance [CompleteSpace K]:CompleteSpace (Tate K r):= by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose a ha using fun i => cauchySeq_tendsto_of_complete
    ((lipschitzWith_coeff i).uniformContinuous.comp_cauchySeq hu)
  have h (ε:ℝ) (he:0 < ε) :
      ∃ N,∀ n ≥ N,∀ i,‖coeff i (forget (u n)) - a i‖ * r ^ i ≤ ε:= by
    obtain ⟨N,hN⟩:= Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N,fun n hn i => le_of_tendsto
      (((ha i).const_sub _).norm.mul_const _) ?_⟩
    refine (eventually_ge_atTop N).mono fun m hm => ?_
    simpa using (norm_le_iff (f:= u n - u m) (a:= ε)).mp (by rw [← dist_eq_norm]; exact (hN n hn m hm).le) i
  have hf:IsRestricted r (mk a):= by
    rw [PowerSeries.isRestricted_iff']
    refine Metric.tendsto_atTop.mpr fun ε he => ?_
    obtain ⟨N,hN⟩:= h (ε/3) (by positivity)
    obtain ⟨I,hI⟩:= Metric.tendsto_atTop.mp
      ((PowerSeries.isRestricted_iff' r _).mp (restricted (u N))) (ε / 3) (by positivity)
    refine ⟨I,fun i hi => ?_⟩
    have hb:= (le_abs_self _).trans_lt (by simpa only [dist_zero_right,Real.norm_eq_abs] using hI i hi)
    rw [coeff_mk,dist_zero_right,Real.norm_of_nonneg (by have:= hr.out; positivity)]
    have h₁:= mul_le_mul_of_nonneg_right
      (norm_sub_le (coeff i (forget (u N))) (coeff i (forget (u N)) - a i))
      (pow_nonneg hr.out.le i)
    rw [sub_sub_cancel,add_mul] at h₁
    linarith [hN N le_rfl i]
  refine ⟨⟨_,hf⟩,Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩:= h _ (half_pos he)
  refine ⟨N,fun n hn => ?_⟩
  erw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  erw [map_sub]
  change ‖coeff i (forget (u n)) - coeff i (mk a)‖ * r ^ i ≤ ε / 2
  rw [coeff_mk]
  exact hN n hn i
lemma hasSum_power (f:Tate K r) :
    HasSum (fun i => coeff i (forget f) • var ^ i) f:= by
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨N,hN⟩:= Metric.tendsto_atTop.mp
    ((PowerSeries.isRestricted_iff' r _).mp f.restricted) _ (half_pos he)
  refine ⟨Finset.range N,fun s hs => ?_⟩
  rw [dist_eq_norm']
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  simp [coeff_X_pow]
  split
  next => simp [(half_pos he).le]
  next hi =>
    rw [sub_zero]
    have h:= hN i (not_lt.mp fun h => hi (hs (Finset.mem_range.mpr h)))
    exact (le_abs_self _).trans (by simpa only [dist_zero_right,Real.norm_eq_abs] using h.le)
lemma induction {p:Tate K r→ Prop}
    (closed:IsClosed {f | p f})
    (power:∀ (a:K) (n:ℕ),p (a • var ^ n))
    (add:∀ f g,p f→ p g→ p (f + g))
    (f:Tate K r):p f:= by
  refine closed.mem_of_tendsto f.hasSum_power (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ add (by simpa using power 0 0) (fun i _ => power _ i)
section evaluation
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A] {x:A} (hx:‖x‖ ≤ r)
include hx
omit hr in
lemma summable (f:Tate K r):Summable fun i => coeff i (forget f) • x ^ i:= by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun i => ?_) ((PowerSeries.isRestricted_iff' r _).mp f.restricted)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
public def evalLin:Tate K r →ₗ[K] A where
  toFun f:= ∑' i,coeff i (forget f) • x ^ i
  map_add' f g:= by
    simp only [map_add,add_smul]
    exact (summable hx f).tsum_add (summable hx g)
  map_smul' c f:= by
    simp only [map_smul,smul_assoc,RingHom.id_apply]
    exact ((summable hx f).hasSum.const_smul c).tsum_eq
lemma evalLin_le (f:Tate K r):‖evalLin hx f‖ ≤ ‖f‖:= by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => le_trans ?_ (f.coeff_le i)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
lemma evalLin_continuous:Continuous (evalLin hx:Tate K r→ A):= by
  refine ((evalLin hx).mkContinuous 1 ?_).continuous
  simpa using evalLin_le hx (K:= K)
lemma evalLin_pow (i:ℕ):evalLin (K:= K) hx (var ^ i) = x ^ i:= by
  simp [evalLin,coeff_X_pow]
public def eval:Tate K r →ₐ[K] A :=
  .ofLinearMap (evalLin hx)
    (by simpa using evalLin_pow (K:= K) hx 0)
    (by
      intro f g
      have:= evalLin_continuous (K:= K) hx
      induction f using induction with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ i j => rw [add_mul,map_add,map_add,add_mul,i,j]
      | power a i =>
        induction g using induction with
        | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | add _ _ i j => rw [mul_add,map_add,map_add,mul_add,i,j]
        | power b j =>
          rw [smul_mul_smul_comm,← pow_add,map_smul,map_smul,map_smul,
            smul_mul_smul_comm,evalLin_pow,evalLin_pow,evalLin_pow,pow_add])
@[simp]
lemma eval_var:eval (K:= K) hx var = x:= by
  simpa [eval] using evalLin_pow (K:= K) hx 1
lemma norm_eval_le (f:Tate K r):‖eval hx f‖ ≤ ‖f‖:= evalLin_le hx f
lemma continuous_eval:Continuous (eval (K:= K) hx):= evalLin_continuous hx
lemma hasSum_eval (f:Tate K r) :
    HasSum (fun i => coeff i (forget f) • x ^ i) (eval hx f) :=
  (summable hx f).hasSum
end evaluation
lemma hom_ext {A:Type*} [NormedRing A] [NormedAlgebra K A]
    (f g:Tate K r →ₐ[K] A) (hf:Continuous f) (hg:Continuous g)
    (h:f var = g var) :
    f = g:= by
  refine AlgHom.ext fun p => ?_
  induction p using induction with
  | closed => exact isClosed_eq hf hg
  | power _ _ => simp [h]
  | add _ _ i j => rw [map_add,map_add,i,j]
section translate
variable [CompleteSpace K]
public def translate {a:K} (ha:‖a‖ ≤ r):Tate K r →ₐ[K] Tate K r :=
  eval (x:= var + algebraMap K _ a) ((norm_add_le_max ..).trans (by simp [ha]))
@[simp] lemma translate_var {a:K} (ha:‖a‖ ≤ r) :
    translate ha var = var + algebraMap K _ a:= eval_var _
lemma norm_translate_le {a:K} (ha:‖a‖ ≤ r) (f:Tate K r) :
    ‖translate ha f‖ ≤ ‖f‖:= norm_eval_le _ _
lemma continuous_translate {a:K} (ha:‖a‖ ≤ r):Continuous (translate ha) :=
  continuous_eval _
@[simp]
lemma translate_zero (f:Tate K r) :
    translate (a:= 0) (by simpa using hr.out.le) f = f:= by
  have h0:‖(0:K)‖ ≤ r:= by simpa using hr.out.le
  exact DFunLike.congr_fun (hom_ext (translate h0) (AlgHom.id K _) (continuous_translate h0)
    continuous_id (by simp)) f
lemma translate_translate {a b:K} (ha:‖a‖ ≤ r) (hb:‖b‖ ≤ r) (f:Tate K r) :
    translate hb (translate ha f) = translate (a:= a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f:= by
  have hab:‖a+b‖ ≤ r:= (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((translate hb).comp (translate ha)) (translate hab)
    ((continuous_translate hb).comp (continuous_translate ha)) (continuous_translate hab) ?_) f
  simp [add_comm,add_left_comm]
lemma eval_translate {a b:K} (ha:‖a‖ ≤ r) (hb:‖b‖ ≤ r) (f:Tate K r) :
    eval hb (translate ha f) = eval (x:= a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f:= by
  have hab:‖a+b‖ ≤ r:= (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((eval hb).comp (translate ha)) (eval hab)
    ((continuous_eval hb).comp (continuous_translate ha)) (continuous_eval hab) ?_) f
  simp [add_comm]
@[simp]
lemma eval_zero_arg (f:Tate K r) :
    eval (x:= (0:K)) (by simpa using hr.out.le) f = constantCoeff (forget f):= by
  rw [← (hasSum_eval _ _).tsum_eq,tsum_eq_single 0]
  · simp
  intro b hb
  simp [hb]
@[simp]
lemma constantCoeff_translate {a:K} (ha:‖a‖ ≤ r) (f:Tate K r) :
    constantCoeff (forget (translate ha f)) = eval ha f:= by
  rw [← eval_zero_arg,eval_translate]
  simp
end translate
section restrict
variable {s:ℝ} [hs:Fact (0 < s)]
public def restrict (h:s ≤ r):Tate K r →ₐ[K] Tate K s where
  toFun f:= ⟨forget f,(PowerSeries.isRestricted_iff' s _).mpr
    (squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.out.le _))
      (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _))
      ((PowerSeries.isRestricted_iff' r _).mp f.restricted))⟩
  map_zero':= rfl
  map_one':= rfl
  map_add' _ _:= rfl
  map_mul' _ _:= rfl
  commutes' _:= rfl
omit hr in
@[simp]
lemma forget_restrict (h:s ≤ r) (f:Tate K r):forget (restrict h f) = forget f:= rfl
omit hr in
lemma norm_restrict_le (h:s ≤ r) (f:Tate K r):‖restrict h f‖ ≤ ‖f‖:= by
  rw [norm_le_iff]
  intro i
  rw [forget_restrict]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _)).trans
    (coeff_le f i)
lemma continuous_restrict (h:s ≤ r):Continuous (restrict h:Tate K r→ _):= by
  refine ((restrict h (K:= K)).toLinearMap.mkContinuous 1 ?_).continuous
  intro f
  simpa using norm_restrict_le h f
lemma eval_restrict [CompleteSpace K] (h:s ≤ r) {a:K} (ha:‖a‖ ≤ s)
    (f:Tate K r):eval ha (restrict h f) = eval (ha.trans h) f :=
  (hasSum_eval ha (restrict h f)).unique (hasSum_eval (ha.trans h) f)
end restrict
lemma coeff_derivative_le (f:Tate K r) (i:ℕ) :
    ‖coeff i ((PowerSeries.derivative (R:= K)) (forget f))‖ * r ^ i ≤
      r⁻¹ * (‖coeff (i+1) (forget f)‖ * r ^ (i+1)):= by
  rw [coeff_derivative,← Nat.cast_add_one,norm_mul,← div_eq_inv_mul,
    pow_succ,← mul_assoc _ _ r,mul_div_cancel_right₀ _ hr.out.ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    (pow_nonneg hr.out.le _)
public def derivation:Derivation K (Tate K r) (Tate K r) where
  toFun f:= ⟨PowerSeries.derivative K (forget f),by
    apply (PowerSeries.isRestricted_iff' r _).mpr
    refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.out.le _))
      f.coeff_derivative_le ?_
    simpa using (((PowerSeries.isRestricted_iff' r _).mp f.restricted).comp
      (tendsto_add_atTop_nat 1)).const_mul r⁻¹⟩
  map_add' f g:= forget_injective (map_add (PowerSeries.derivative (R:= K)) (forget f) (forget g))
  map_smul' c f:= forget_injective (map_smul (PowerSeries.derivative (R:= K)).toLinearMap c (forget f))
  map_one_eq_zero':= forget_injective ((PowerSeries.derivative (R:= K)).map_one_eq_zero)
  leibniz' f g:= forget_injective ((PowerSeries.derivative (R:= K)).leibniz (forget f) (forget g))
@[simp] lemma forget_derivation (f:Tate K r) :
    forget (derivation f) = PowerSeries.derivative K (forget f):= rfl
lemma continuous_derivation:Continuous (derivation:Tate K r→ _):= by
  refine ((derivation (K:= K) (r:= r)).toLinearMap.mkContinuous r⁻¹ ?_).continuous
  intro f
  exact norm_le_iff.mpr fun i => (f.coeff_derivative_le i).trans
    (mul_le_mul_of_nonneg_left (f.coeff_le _) (inv_nonneg.mpr hr.out.le))
@[simp] lemma derivation_var:derivation (var:Tate K r) = 1 :=
  forget_injective derivative_X
lemma derivation_translate [CompleteSpace K] {a:K} (ha:‖a‖ ≤ r) (f:Tate K r) :
    derivation (translate ha f) = translate ha (derivation f):= by
  induction f using induction with
  | closed =>
    exact isClosed_eq (continuous_derivation.comp (continuous_translate ha))
      ((continuous_translate ha).comp continuous_derivation)
  | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
  | power _ _ =>
    simp [Derivation.map_smul,Derivation.leibniz_pow]
end Tate
end PowerSeries
end
end
end

-- Shared.Matrix.UnitriangularGrowth
section
section
namespace Matrix
variable {R α ι:Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]
theorem entry_norm_prod_le (l:List (Matrix ι ι R)) {B:ℝ} (hB:0 ≤ B)
    {grade:ι→ α} (ht:∀ A ∈ l,BlockUnitriangular A grade)
    (h:∀ A ∈ l,∀ i j,‖A i j‖ ≤ B) (i j:ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι:= by
  let D i:= blockDepth (OrderDual.toDual ∘ grade) i
  let C:= Fintype.card ι * B
  have hC:0 ≤ C:= by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil,one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA:= ht A (.head ..)
    let x:= 1 + l.length * C
    have hx:1 ≤ x:= by simp [x]; positivity
    rw [List.prod_cons,show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel],
      Matrix.add_apply,List.length_cons,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    have hh:‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i):= by
      have hw (k:ι):‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i):= by
        by_cases he:(A - 1) i k = 0
        · rw [he,zero_mul,norm_zero]
          positivity
        have hlt:= hA.sub_one.lt he
        have hd:D k < D i:= blockDepth_lt hlt
        rw [Matrix.sub_apply,one_apply_ne (ne_of_apply_ne _ hlt.ne),sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C,mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ',pow_succ',← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)
end Matrix
end
end

-- Shared.TateJet
section
section
noncomputable section
namespace OAT
open PowerSeries MatrixApprox
open Real (exp)
open scoped Kronecker
namespace TateJet
variable {K:Type*} [NormedField K] [IsUltrametricDist K]
variable {r:ℝ} [hr:Fact (0 < r)]
omit hr in
lemma coeff_le {a s:ℝ} (hs:exp (-s) ≤ r)
    {f:Tate K r} (h:‖f‖ ≤ exp a) (k:ℕ) :
    ‖coeff k (Tate.forget f)‖ ≤ exp (a + k*s):= by
  rw [← sub_neg_eq_add,Real.exp_sub,le_div_iff₀ (Real.exp_pos _),← mul_neg,
    Real.exp_nat_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_nonneg _) hs k) (norm_nonneg _)) ((f.coeff_le k).trans h)
variable [CompleteSpace K]
variable {x:K}
lemma translateMat_eq (hx:‖x‖ ≤ r) {m n:ℕ} (i:Fin m) (j:Fin n) :
    translateMat m n x i j = coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j.val))):= by
  rw [translateMat,Matrix.of_apply,← Polynomial.coeff_coe]
  simp [Polynomial.taylor_pow]
lemma coeff_translate_var_pow (hx:‖x‖ ≤ r) (i j:ℕ) :
    coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j))) =
      (j.choose i:K) * x ^ (j - i) :=
  (translateMat_eq hx (Fin.last i) (Fin.last j)).symm.trans (translateMat_apply ..)
lemma hasSum_translate (hx:‖x‖ ≤ r) (f:Tate K r) (i:ℕ) :
    HasSum (fun j:ℕ => (j.choose i:K) * x ^ (j-i) * coeff j (Tate.forget f))
      (coeff i (Tate.forget (Tate.translate hx f))):= by
  have h:= f.hasSum_power.map (Tate.translate hx) (Tate.continuous_translate hx)
  refine (h.map ((coeff i).comp Tate.forget.toLinearMap)
    (Tate.continuous_coeff i)).congr_fun (fun j => ?_)
  simp only [Function.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_smul]
  rw [coeff_translate_var_pow,smul_eq_mul,mul_comm]
variable {s t a:ℝ}
lemma error (hr':exp (-s) ≤ r) (ht:0 ≤ t) (hst:s ≤ t)
    (hx:‖x‖ ≤ r) (hxt:‖x‖ ≤ exp (-t))
    {f:Tate K r} (hf:‖f‖ ≤ exp a)
    {m n:ℕ} (hmn:m ≤ n) (i:Fin m) :
    ‖(∑ j:Fin n,translateMat m n x i j * coeff j (Tate.forget f)) -
      coeff i (Tate.forget (Tate.translate hx f))‖ ≤ exp (a + s*n - t*(n-m)):= by
  simp only [translateMat_apply]
  rw [norm_sub_rev,Fin.sum_univ_eq_sum_range (fun j => (j.choose i.val:K) *
    x^(j-i.val) * coeff j (Tate.forget f))]
  rw [← ((hasSum_nat_add_iff' n).mpr (hasSum_translate hx f i)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun j => ?_)
  rw [norm_mul,norm_mul,norm_pow]
  apply le_trans (mul_le_mul
    ((mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hxt _)) (coeff_le hr' hf _)
        (norm_nonneg _) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_sub (by omega),Nat.cast_add]
  have:(i.val:ℝ) ≤ m:= by exact_mod_cast i.isLt.le
  nlinarith
variable {α β:Type*} {F:Matrix α β (Tate K r)}
omit hr [CompleteSpace K] in
lemma small (hr':exp (-s) ≤ r) (hs:0 ≤ s) (hF:MatSmall a F) (m:ℕ) :
    MatSmall (a + m*s) (jetMat m (F.map Tate.forget)):= by
  intro i j
  rw [jetMat_apply]
  split
  · refine (coeff_le hr' (hF _ _) _).trans ?_
    apply Real.exp_le_exp.mpr
    gcongr
    omega
  · rw [norm_zero]
    exact Real.exp_nonneg _
lemma move [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hr':exp (-s) ≤ r) (hr₁:r ≤ 1) (hst:s ≤ t)
    (hx:‖x‖ ≤ r) (hxt:‖x‖ ≤ exp (-t)) (hF:MatSmall a F)
    {m n:ℕ} (hmn:m ≤ n) :
    MatSmall (a + s*n - t*(n-m))
      (((1:Matrix α α K) ⊗ₖ translateMat m n x) * jetMat n (F.map Tate.forget) -
        jetMat m ((F.map (Tate.translate hx)).map Tate.forget) *
          ((1:Matrix β β K) ⊗ₖ translateMat m n x)):= by
  rintro ⟨u,i⟩ ⟨v,j⟩
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply]
  simp [ite_mul,mul_ite,Finset.sum_ite_irrel,jetMat_apply']
  have ht:0 ≤ t:= by
    simpa using (Real.exp_le_exp.mpr (neg_le_neg hst)).trans (hr'.trans hr₁)
  have hf:‖F u v * Tate.var ^ j.val‖ ≤ exp a:= (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le ..).trans
      (by rw [Tate.norm_var]; exact pow_le_one₀ hr.out.le hr₁))).trans (hF u v))
  have h:= error hr' ht hst hx hxt hf hmn i
  rw [map_mul (Tate.translate hx),map_mul,map_mul,coeff_mul_jet m] at h
  simpa only [translateMat_eq hx,map_pow,Tate.forget_var] using h
end TateJet
end OAT
end
end
end

-- Curves.Integrals.FormalHol
section
section
noncomputable section
namespace OAT.Curves.FormalHol
open PowerSeries
variable {K L α:Type*} [Field K] [Field L]
public def prim (f:K⟦X⟧):K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)
lemma constantCoeff_prim (f:K⟦X⟧):constantCoeff (prim f) = 0:= by
  simp [prim]
lemma coeff_succ_prim (f:K⟦X⟧) (n:ℕ):coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..
lemma derivative_prim [CharZero K] (f:K⟦X⟧):PowerSeries.derivative K (prim f) = f:= by
  ext n; rw [coeff_derivative,coeff_succ_prim,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
lemma map_prim (φ:K →+* L) (f:K⟦X⟧):map φ (prim f) = prim (map φ f):= by
  ext (_|n) <;> simp [coeff_succ_prim,constantCoeff_prim,coeff_map]
public def word (ω:α→ K⟦X⟧):List α→ K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)
public def frame (n:ℕ) (ω:α→ K⟦X⟧):TWords K⟦X⟧ α n:= Series.of (word ω)
variable (n:ℕ) (ω:α→ K⟦X⟧)
lemma map_word (φ:K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l:= by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word,map_prim,ih]
lemma map_frame (φ:K →+* L) :
    Series.map (map φ) (frame n ω) = frame n (map φ ∘ ω):= by
  apply Series.ext; intro l hl
  simp [frame,Series.of_apply _ hl,map_word]
lemma frame_apply {l:List α} (h:l.length ≤ n):frame n ω l = word ω l :=
  Series.of_apply _ h
lemma frame_nil:frame n ω [] = 1:= by
  simp [frame,word]
lemma aug_frame:Series.aug (frame n ω) = 1:= frame_nil n ω
lemma frame_cons (a) {l:List α} (h:l.length < n) :
    frame n ω (a::l) = prim (ω a * frame n ω l):= by
  rw [frame_apply _ _ h,frame_apply _ _ h.le,word]
lemma constantCoeff_frame :
    Series.map constantCoeff (frame n ω) = 1:= by
  apply Series.ext; intro l hl
  rw [Series.map_apply,Series.one_apply,frame_apply _ _ hl]
  cases l <;> simp [word,constantCoeff_prim]
variable {n}
public structure Flat (H:TWords K⟦X⟧ α n):Prop where
  deriv_nil:PowerSeries.derivative K (H []) = 0
  deriv_cons (a) (l:List α) (hl:l.length < n) :
    PowerSeries.derivative K (H (a :: l)) = ω a * H l
lemma flat_frame [CharZero K]:Flat ω (frame n ω) where
  deriv_nil:= by simp [frame_nil]
  deriv_cons _ _ hl:= by rw [frame_cons _ _ _ hl,derivative_prim]
variable {ω} {H H':TWords K⟦X⟧ α n}
lemma Flat.mul_right (h:Flat ω H) (v:TWords K α n) :
    Flat ω (H * Series.map C v) where
  deriv_nil:= by simp [Derivation.leibniz,h.deriv_nil]
  deriv_cons a l hl:= by
    rw [Series.mul_apply H _ (l:= a :: l) hl,Series.sum_splits_cons,
      Series.mul_apply H _ hl.le,Finset.mul_sum]
    simp only [Series.map_apply,map_add,map_sum,Derivation.leibniz,h.deriv_nil,
      derivative_C,smul_eq_mul,mul_zero,zero_add]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have:= Series.split_lengths hp
    rw [h.deriv_cons _ _ (by omega),mul_comm,mul_assoc]
variable [CharZero K]
lemma Flat.unique (h:Flat ω H) (h':Flat ω H')
    (h₀:Series.map constantCoeff H = Series.map constantCoeff H') :
    H = H':= by
  have hc l:constantCoeff (H l) = constantCoeff (H' l):= by
    simpa using congrArg (fun f => Series.get f l) h₀
  apply Series.ext
  intro l hl
  induction l with
  | nil => exact derivative.ext (h.deriv_nil.trans h'.deriv_nil.symm) (hc _)
  | cons a l ih =>
    change l.length < n at hl
    refine derivative.ext ?_ (hc _)
    rw [h.deriv_cons _ _ hl,h'.deriv_cons _ _ hl,ih hl.le]
lemma Flat.eq_frame (h:Flat ω H)
    (h₀:Series.map constantCoeff H = 1):H = frame n ω :=
  h.unique (flat_frame _) (h₀.trans (constantCoeff_frame ..).symm)
lemma Flat.factor (h:Flat ω H) :
    H = frame n ω * Series.map C (Series.map constantCoeff H):= by
  refine h.unique ((flat_frame _).mul_right _) ?_
  rw [map_mul,constantCoeff_frame,one_mul]
  apply Series.ext; intro l hl
  simp
end OAT.Curves.FormalHol
end
end
end

-- Arc.Card
section
section
namespace OAT.Arc
open Matrix
lemma card_sheet_le (ι:Type) [DecidableEq ι] [Fintype ι] (n:ℕ) [NeZero n] :
    Fintype.card (Sheet ι n) ≤ n ^ (Fintype.card ι * Fintype.card ι):= by
  calc
    _ ≤ Fintype.card (Matrix ι ι (ZMod n)) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    _ = _:= by rw [Fintype.card_congr Matrix.of.symm,Fintype.card_fun,Fintype.card_fun,ZMod.card,pow_mul]
end OAT.Arc
end
end

-- Curves.Continuation.Tracing
section
section
noncomputable section
namespace OAT.Curves.Continuation
open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval
variable {A:Finset ℂ} {x y:U A} {t:ℕ}
public def Traces (p:πpath x y) (t:ℕ) (z:ℕ→ U A):Prop :=
  ∃ (hx:z 0 = x) (hy:z t = y),path t z = p.cast hx hy
variable {p:πpath x y} {z:ℕ→ U A}
lemma Traces.source (h:Traces p t z):z 0 = x :=
  h.choose
lemma Traces.target (h:Traces p t z):z t = y :=
  h.choose_spec.choose
lemma Traces.path_eq (h:Traces p t z):path t z = p.cast h.source h.target :=
  h.choose_spec.choose_spec
private lemma uniform_partition (ht:0 < t) :
    ∃ s:ℕ→ I,s 0 = 0 ∧ s t = 1 ∧ ∀ i,dist (s i) (s (i+1)) ≤ 1 / (t:ℝ):= by
  have ht':= Nat.cast_pos (α:= ℝ) |>.mpr ht
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i:ℝ) / t),?_,?_,fun i => ?_⟩
  · simp
  · simp [ht'.ne']
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one,one_mul,dist_comm,Real.dist_eq,← sub_div]
  simp [abs_of_pos ht']
private lemma sample {R:ℝ} (γ:Path x y) (s:ℕ→ I)
    (hs:s 0 = 0) (ht:s t = 1)
    (h:∀ i r,r ∈ uIcc (s i) (s (i+1))→ Edge R (γ (s i)) (γ r)) :
    Traces (mk γ) t (fun i => γ (s i)):= by
  have key (i:ℕ):path i (fun i => γ (s i)) = mk (γ.subpath (s 0) (s i)):= by
    induction i with
    | zero => rw [path,γ.subpath_self,mk_refl]
    | succ i ih =>
      have E:mk (γ.subpath (s i) (s (i+1))) = direct (γ (s i)) (γ (s (i+1))):= by
        refine eq_direct (convex_bubble (γ (s i))) (bubble_subset _) fun b => ?_
        obtain ⟨r,hr,hr'⟩:= (γ.range_subpath (s i) (s (i+1))).le (mem_range_self b)
        rw [← hr']
        exact (h i r hr).mem_bubble
      rw [path_step,ih,← E,← mk_trans]
      exact eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
  unfold Traces
  rw [key]
  change ∃ (hx:γ (s 0) = x) (hy:γ (s t) = y),
    mk (γ.subpath (s 0) (s t)) = (mk γ).cast hx hy
  rw [hs,ht]
  exact ⟨γ.source,γ.target,by rw [γ.subpath_zero_one,mk_cast]⟩
lemma eventually_sample (p:πpath x y) :
    ∀ᶠ R in atTop,∀ δ:ℝ,0 < δ→ ∀ᶠ t in atTop,
      ∃ z,(∀ i,InCore R (z i)) ∧ (∀ i,dist (z i) (z (i+1)) ≤ δ) ∧ Traces p t z:= by
  induction p using πpath.ind with | mk γ =>
  filter_upwards [eventually_gt_atTop 0,
      eventually_subset_core (isCompact_range γ.continuous)] with R hR hc δ hδ
  obtain ⟨ε,hε,hcont⟩:= Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous)
    (min δ (1 / R / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)]
    with t ht (het:1 / (t:ℝ) < ε)
  obtain ⟨s,h₀,h₁,hs⟩:= uniform_partition ht
  have core r:= hc (mem_range_self r)
  refine ⟨_,fun i => core (s i),
    fun i => (hcont ((hs i).trans_lt het)).le.trans (min_le_left ..),
    sample (R:= R) γ s h₀ h₁ ?_⟩
  intro i r hr
  have hd:dist (s i) r ≤ dist (s i) (s (i+1)):= by
    rw [Subtype.dist_eq,Subtype.dist_eq]
    exact Real.dist_le_of_mem_uIcc left_mem_uIcc hr
  exact .of_dist (core _) (core _)
    ((hcont ((hd.trans (hs i)).trans_lt het)).le.trans (min_le_right ..))
lemma path_square {z':ℕ→ U A} {R S:ℝ}
    (he:∀ i < t,Edge R (z i) (z (i+1))) (he':∀ i < t,Edge S (z' i) (z' (i+1)))
    (h:∀ i ≤ t,Edge S (z i) (z' i)) :
    (path t z).trans (direct (z t) (z' t)) = (direct (z 0) (z' 0)).trans (path t z'):= by
  induction t with
  | zero => rw [path,path,refl_trans,trans_refl]
  | succ i ih =>
    specialize ih (fun j hj => he j (by omega)) (fun j hj => he' j (by omega))
      (fun j hj => h j (by omega))
    rw [path_step,path_step,← trans_assoc _ (path i z'),← ih,trans_assoc,trans_assoc,
      (he i (by omega)).direct_trans (h _ le_rfl),
      (h i (by omega)).direct_trans (he' i (by omega))]
lemma Traces.congr {z':ℕ→ U A} {R S:ℝ} (hz:Traces p t z)
    (hx:z' 0 = x) (hy:z' t = y)
    (he:∀ i < t,Edge R (z i) (z (i+1))) (he':∀ i < t,Edge S (z' i) (z' (i+1)))
    (h:∀ i ≤ t,Edge S (z i) (z' i)):Traces p t z':= by
  have aux {a b c d:U A} (h₁:a = x) (h₂:b = y) (h₃:c = x) (h₄:d = y)
      {q:πpath c d} (e:(p.cast h₁ h₂).trans (direct b d) = (direct a c).trans q) :
      q = p.cast h₃ h₄:= by
    subst a b c d
    simpa using e.symm
  have e:= path_square he he' h
  rw [hz.path_eq] at e
  exact ⟨hx,hy,aux _ _ hx hy e⟩
private lemma perturb {R δ ε:ℝ} (hR:1 ≤ R) (hδ:3 * ε ≤ δ) (hε:3 * ε ≤ 1 / (2 * R) / 2)
    (hc:∀ i,InCore R (z i)) (hd:∀ i,dist (z i) (z (i+1)) ≤ ε)
    (hz:Traces p t z)
    {w:ℕ→ ℂ} (hx:w 0 = x) (hy:w t = y) (hw:∀ i,dist (z i:ℂ) (w i) ≤ ε) :
    ∃ z',(∀ i,w i = (z' i:ℂ)) ∧ Chain (2 * R) δ t z' ∧ Traces p t z':= by
  have hε0:= dist_nonneg.trans (hd 0)
  have hr:= one_pos.trans_le hR
  have hε':ε ≤ 1 / R / 2:= by rw [mul_comm 2,← div_div] at hε; linarith
  let z' (i):U A :=
    ⟨w i,(hc i).ball_subset (Metric.mem_ball'.mpr <|
      ((hw i).trans hε').trans_lt (half_lt_self (by positivity)))⟩
  have hw:∀ i,dist (z i) (z' i) ≤ ε:= hw
  have hc' i:= (hc i).of_close hR ((hw i).trans hε')
  have hd' i:dist (z' i) (z' (i+1)) ≤ 3 * ε:= by
    linarith [hd i,hw i,hw (i+1),dist_triangle4 (z' i) (z i) (z (i+1)) (z' (i+1)),
      dist_comm (z i) (z' i)]
  exact ⟨z',fun _ => rfl,⟨fun _ => hc' _,fun _ => (hd' _).trans hδ⟩,
    hz.congr (Subtype.ext hx) (Subtype.ext hy)
      (fun i _ => .of_dist (hc i) (hc _) ((hd i).trans hε'))
      (fun i _ => .of_dist (hc' i) (hc' _) ((hd' i).trans hε))
      (fun i _ => .of_dist ((hc i).mono hr (by linarith)) (hc' _) (by linarith [hw i]))⟩
variable {K:Type*}
lemma eventually_tracing_pi {ι:Type*} [Finite ι] {A:ι→ Finset ℂ}
    {x y:∀ v,U (A v)} {f:K→ ι→ ℂ} (hf:DenseRange f)
    {a b:K} (ha:∀ v,f a v = x v) (hb:∀ v,f b v = y v)
    (p:∀ v,πpath (x v) (y v)) :
    ∀ᶠ R in atTop,∀ δ:ℝ,0 < δ→ ∀ᶠ t in atTop,
      ∃ w:ℕ→ K,w 0 = a ∧ w t = b ∧
        ∀ v,∃ z:ℕ→ U (A v),(∀ i,f (w i) v = z i) ∧ Chain R δ t z ∧ Traces (p v) t z:= by
  cases nonempty_fintype ι
  have h:Tendsto (fun R:ℝ => R / 2) atTop atTop:= tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_all.mpr fun v => eventually_sample (p v))]
    with R hR hs δ hδ
  rw [show R = 2 * (R / 2) by ring]
  generalize R / 2 = S at hR hs ⊢
  let ε:= min δ (1 / (2*S) / 2) / 3
  have hs':= one_pos.trans_le hR
  have hε:0 < ε:= by unfold ε; positivity
  filter_upwards [eventually_gt_atTop 0,eventually_all.mpr fun v => hs v ε hε]
    with t ht h
  choose z hc hd hz using h
  choose u hu using fun i => Metric.denseRange_iff.mp hf (fun v => (z v i:ℂ)) ε hε
  let w i:= if i = 0 then a else if i = t then b else u i
  have hw:w 0 = a:= if_pos rfl
  have hw':w t = b:= by simp [w,ht.ne']
  refine ⟨w,hw,hw',fun v => perturb hR ?_ ?_ (hc v) (hd v) (hz v) ?_ ?_ ?_⟩
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num:(3:ℝ) ≠ 0)]
    exact min_le_left ..
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num:(3:ℝ) ≠ 0)]
    exact min_le_right ..
  · rw [hw,ha]
  · rw [hw',hb]
  · intro i
    by_cases hi:i = 0
    · rw [hi,hw,ha,(hz v).source,dist_self]
      exact hε.le
    by_cases hi':i = t
    · rw [hi',hw',hb,(hz v).target,dist_self]
      exact hε.le
    rw [show w i = u i by simp [w,hi,hi']]
    exact (dist_le_pi_dist (fun v => (z v i:ℂ)) _ v).trans (hu i).le
lemma eventually_tracing {f:K→ ℂ} (hf:DenseRange f)
    {a b:K} (ha:f a = x) (hb:f b = y) (p:πpath x y) :
    ∀ᶠ R in atTop,∀ δ:ℝ,0 < δ→ ∀ᶠ t in atTop,
      ∃ w:ℕ→ K,w 0 = a ∧ w t = b ∧
        ∃ z:ℕ→ U A,(∀ i,f (w i) = z i) ∧ Chain R δ t z ∧ Traces p t z:= by
  have hd:DenseRange (fun k (_:Unit) => f k) :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp hf
      (Homeomorph.funUnique Unit ℂ).symm.continuous
  simpa only [forall_const] using
    eventually_tracing_pi hd (fun _ => ha) (fun _ => hb) (fun _ => p)
end OAT.Curves.Continuation
end
end
end

-- Curves.Integrals.FormalHeight
section
section
noncomputable section
namespace OAT.Arith
open PowerSeries Real Emb
variable {K:Type*} [Field K] [CharZero K]
public def LinearJetHeight (f:K⟦X⟧):Prop :=
  ∃ C:ℝ,0 ≤ C ∧ ∀ n:ℕ,affineHeight (fun i:Fin (n+1) => coeff i f) ≤ C * (n+1)
namespace LinearJetHeight
variable {f g:K⟦X⟧}
lemma map_iff {L:Type*} [Field L] [CharZero L] (φ:K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f:= by
  simp_rw [LinearJetHeight,coeff_map,affineHeight_map φ (fun i:Fin (_+1) => coeff i f)]
variable [Algebra.IsAlgebraic ℚ K]
lemma family {ι:Type*} [Finite ι] {F:ι→ K⟦X⟧} (h:∀ i,LinearJetHeight (F i)) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ n,affineHeight (jetCoeffs n F) ≤ C * (n + 1):= by
  let:= Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i,c i,Finset.sum_nonneg fun _ _ => hc _,fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1,Finset.mem_univ _,i.2,rfl⟩)
lemma add (hf:LinearJetHeight f) (hg:LinearJetHeight g):LinearJetHeight (f + g):= by
  obtain ⟨a,ha,hf⟩:= hf
  obtain ⟨b,hb,hg⟩:= hg
  refine ⟨1+a+b,by positivity,fun n => ?_⟩
  simp_rw [map_add]
  refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  linarith [hf n,hg n,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
lemma mul (hf:LinearJetHeight f) (hg:LinearJetHeight g):LinearJetHeight (f * g):= by
  obtain ⟨a,ha,hf⟩:= hf
  obtain ⟨b,hb,hg⟩:= hg
  refine ⟨1+(a+b),by positivity,fun n => ?_⟩
  have ba:= (budget_logsAff (Set.finite_range _)).mono (hf n)
  have bb:= (budget_logsAff (Set.finite_range _)).mono (hg n)
  rw [add_mul,add_mul,one_mul]
  refine ((budget_arch (by positivity)).add (ba.add bb)).aff ?_
  intro v i
  rw [coeff_mul]
  apply v.abv_sum_le_of_card
  · refine le_trans ?_ (add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega:i.val + 1 ≤ n + 1 + 1)
  intro u hu
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  rw [map_mul,exp_add]
  refine mul_le_mul ?_ ?_ (v.abv.nonneg _) (exp_nonneg _)
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i:Fin (n+1) => coeff i f)) ⟨u.1,by omega⟩
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i:Fin (n+1) => coeff i g)) ⟨u.2,by omega⟩
lemma of_finite_range (h:(Set.range (fun i => coeff i f)).Finite):LinearJetHeight f :=
  ⟨_,affineHeight_nonneg (fun i => coeff i f),fun n =>
    (affineHeight_comp_le h Fin.val).trans (le_mul_of_one_le_right
      (affineHeight_nonneg _) (by simp))⟩
lemma const (x:K):LinearJetHeight (C x):= by
  refine of_finite_range (((Set.finite_singleton x).insert (0:K)).subset ?_)
  rintro _ ⟨i,rfl⟩; by_cases h:i = 0 <;> simp [coeff_C,h]
end LinearJetHeight
variable [Algebra.IsAlgebraic ℚ K]
public def linearJetAlgebra (K:Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Subalgebra K K⟦X⟧ where
  carrier:= {f | LinearJetHeight f}
  add_mem':= LinearJetHeight.add
  mul_mem':= LinearJetHeight.mul
  algebraMap_mem' x:= by rw [PowerSeries.algebraMap_apply]; exact LinearJetHeight.const _
lemma mem_linearJetAlgebra (f:K⟦X⟧):f ∈ linearJetAlgebra K ↔ LinearJetHeight f:= Iff.rfl
lemma affineHeight_reciprocals (n:ℕ) :
    affineHeight (fun i:Fin (n+1) => (i.val:K)⁻¹) ≤ 7 * n:= by
  have hd:(denom n 1:ℝ) ≤ Real.exp (7*n):= by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one,Real.log_one,add_zero,mul_one] using denom.log_bound n 1
  have hdσ (σ:K →+* ℂ):‖σ (denom n 1)‖ ≤ Real.exp (7*n):= by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i:K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩:= (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk,Nat.cast_mul,mul_comm _ (k:K),mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'),mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul,norm_mul,map_inv₀,map_natCast σ i.val,norm_inv,Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
lemma LinearJetHeight.integrate {f:K⟦X⟧} (hf:LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f):= by
  obtain ⟨c,hc,hh⟩:= hf
  refine ⟨c + 7,by positivity,fun n => ?_⟩
  have hc' (i:ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i:K)⁻¹:= by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim,div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i:Fin (n+1) => coeff i f))
    (fun i:Fin (n+1) => ⟨i.val.pred,(Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)
end OAT.Arith
namespace OAT.Curves
open Arith PowerSeries
lemma Series.inverse_mem {R S α:Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b:Bound} (B:S) {f:Series R α b} (h:∀ l,f l ∈ B) (ha:Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B:= by
  let φ:B →+* R:= SubringClass.subtype B
  let g:Series B α b:= Series.of fun l => ⟨_,h l⟩
  have hg:Series.map φ g = f:= by apply Series.ext; intro l hl; simp only [Series.map_apply,g,Series.of_apply _ hl]; rfl
  have hu:Series.aug g = 1:= by
    rw [← hg,Series.aug_map] at ha
    ext
    exact ha
  rw [← hg,← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu),Series.map_apply]
  exact (Ring.inverse g l).property
namespace FormalHol
variable {K α:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω:α→ K⟦X⟧}
lemma frame_height (h:∀ a,LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l):= by
  by_cases hl:l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem
lemma frame_height_inv (h:∀ a,LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l
end FormalHol
end OAT.Curves
end
end
end

-- Curves.Continuation.Display
section
section
noncomputable section
namespace OAT.Curves.Continuation
open Matrix MatrixApprox
open scoped Kronecker
variable {A:Finset ℂ}
public structure Display (ι:U A→ Type*) (S:Type*) [∀ x,Fintype (ι x)] [Fintype S] where
  chart (x):Coord S (ι x) ℂ
  move {x y:U A}:πpath x y→ Matrix (ι y) (ι x) ℂ
namespace Display
variable {ι:U A→ Type*} {S:Type*} [∀ x,Fintype (ι x)] [Fintype S]
    (D:Display ι S)
public abbrev write (x):= (D.chart x).mat
public abbrev read (x):= (D.chart x).inv
public def paint {x y:U A} (p:πpath x y):Matrix S S ℂ :=
  (D.chart y).change (D.chart x) (D.move p)
lemma paint_write {x y:U A} (p:πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..
lemma read_paint {x y:U A} (p:πpath x y) :
    D.read y * D.paint p = D.move p * D.read x:= by
  classical
  rw [paint,Coord.change,← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp [read]
variable {H H':Type*} {x y:U A}
public def ins (r:H→ ι x):Matrix S H ℂ:= (D.write x).submatrix id r
public def out (r:H→ ι x):Matrix H S ℂ:= (D.read x).submatrix r id
lemma out_paint_ins (r:H→ ι x) (r':H'→ ι y) (p:πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r:= by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc,D.paint_write,← Matrix.mul_assoc]
  simp [read,write]
public def page (r:H→ ι x):Matrix S H (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i (r j)
public def scan (r:H→ ι x):Matrix H S (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.move (direct (toU _ z) x) * D.read (toU _ z)) (r i) j
variable [∀ x,DecidableEq (ι x)]
public structure Sound:Prop where
  refl (x:U A):D.move (.refl x) = 1
  trans {x y z:U A} (p:πpath x y) (q:πpath y z) :
    D.move (p.trans q) = D.move q * D.move p
  analytic (x:U A) (i j):AnalyticAt ℂ (fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i j) (x:ℂ)
namespace Sound
variable {D} (h:D.Sound)
include h
lemma paint_trans {z} (p:πpath x y) (q:πpath y z) :
    D.paint (p.trans q) = D.paint q * D.paint p:= by
  rw [paint,h.trans]
  exact Coord.change_mul ..
lemma paint_analytic (i j) :
    AnalyticAt ℂ (fun z => D.paint (direct x (toU _ z)) i j) (x:ℂ) :=
  analyticAt_matrix_mul _ (fun _ => D.read x)
    (h.analytic x) (fun _ _ => analyticAt_const) i j
variable [DecidableEq S]
lemma paint_refl (x:U A):D.paint (.refl x) = 1:= by
  rw [paint,h.refl,Coord.change_one]
public def iso (p:πpath x y):GL S ℂ where
  val:= D.paint p
  inv:= D.paint p.symm
  val_inv:= by rw [← h.paint_trans,Path.Homotopic.Quotient.symm_trans,h.paint_refl]
  inv_val:= by rw [← h.paint_trans,Path.Homotopic.Quotient.trans_symm,h.paint_refl]
public def system:System A S where
  T:= D.paint
  refl:= h.paint_refl
  trans:= h.paint_trans
  analytic _:= h.paint_analytic
  analytic_rev x i j:= by
    simp_rw [← direct_symm x]
    exact analyticAt_GL_inv (fun z => h.iso (direct x (toU _ z))) h.paint_analytic i j
lemma H_mul (r:H→ ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r:= by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page,of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply,System.H,of_apply,map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const,taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const
lemma mul_I (r:H→ ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r:= by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan,of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply,System.I,of_apply,map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)
lemma fullG (r:H→ ι x) (r':H'→ ι y)
    (m t:ℕ) (z:ℕ→ U A) (hx:z 0 = x) (hy:z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1:Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i:ℂ))) *
      jetMat (len m t) (D.page r):= by
  simp only [← h.H_mul,← h.mul_I,jetMat_mul,jetMat_C,System.fullG,
    System.full,Matrix.mul_assoc,hx,hy]
lemma out_transfer_ins (r:H→ ι x) (r':H'→ ι y)
    {x' y'} (p:πpath x' y') (hx:x' = x) (hy:y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r:= by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p
end Sound
end Display
public structure Wreath (ι:U A→ Type*) (S J:Type*) [∀ x,Fintype (ι x)] [Fintype S] where
  chart (x):Coord S (ι x) ℂ
  act {x y:U A}:πpath x y→ (ι x ≃ ι y)
  block {x y:U A}:πpath x y→ ι x→ Matrix J J ℂ
namespace Wreath
variable {ι:U A→ Type*} {S J:Type*} [∀ x,Fintype (ι x)] [Fintype S]
    (W:Wreath ι S J) {x y:U A} [Fintype J] [DecidableEq J]
public structure Sound:Prop where
  refl (x:U A):W.act (.refl x) = .refl _
  trans {x y z:U A} (p:πpath x y) (q:πpath y z) :
    W.act (p.trans q) = (W.act p).trans (W.act q)
  refl_block (x:U A) (i):W.block (.refl x) i = 1
  trans_block {x y z:U A} (p:πpath x y) (q:πpath y z) (i) :
    W.block (p.trans q) i = W.block q (W.act p i) * W.block p i
  analytic_chart (x:U A) (s i):AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) i)) (x:ℂ)
  analytic_block (x:U A) (i a b):AnalyticAt ℂ (fun z =>
    W.block (direct x (toU _ z)) i a b) (x:ℂ)
  analytic_chart_rev (x:U A) (i s):AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) i) s) (x:ℂ)
  analytic_block_rev (x:U A) (i a b):AnalyticAt ℂ (fun z =>
    let p:= direct x (toU _ z)
    W.block p.symm (W.act p i) a b) (x:ℂ)
lemma Sound.symm {W:Wreath ι S J} (h:W.Sound) (p:πpath x y) :
    W.act p.symm = (W.act p).symm:= by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply,← Equiv.trans_apply,← h.trans,
      Path.Homotopic.Quotient.symm_trans,h.refl]
  rfl
variable [∀ x,DecidableEq (ι x)]
public def display:Display (fun x => ι x × J) (S × J) where
  chart x:= (W.chart x).kronecker (.refl ℂ J)
  move p:= (route (W.act p) (W.block p)).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)
omit [DecidableEq J] in
lemma move_apply (p:πpath x y) (i j) :
    W.display.move p i j =
      if i.1 = W.act p j.1 then W.block p j.1 i.2 j.2 else 0 :=
  rfl
lemma write_def (x:U A):W.display.write x = (W.chart x).mat ⊗ₖ 1:= by
  simp [Display.write,display]
lemma read_def (x:U A):W.display.read x = (W.chart x).inv ⊗ₖ 1:= by
  simp [Display.read,display]
lemma write_move_apply (p:πpath x y) (i j) :
    (W.display.write y * W.display.move p) i j =
      (W.chart y).mat i.1 (W.act p j.1) * W.block p j.1 i.2 j.2:= by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,write_def]
  simp [W.move_apply,one_apply]
lemma move_read_apply (p:πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1:= by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,read_def]
  simp [W.move_apply,one_apply,← Equiv.symm_apply_eq]
namespace Sound
variable {W} (h:W.Sound)
include h
lemma display:W.display.Sound where
  refl x:= by
    simp only [Wreath.display,h.refl,Equiv.coe_refl]
    rw [show W.block (.refl x) = _ from funext (h.refl_block x)]
    rw [route_one,submatrix_one_equiv]
  trans p q:= by
    simp only [Wreath.display]
    rw [submatrix_mul_equiv,route_mul,h.trans,
      show W.block (p.trans q) = _ from funext (h.trans_block p q)]
    rfl
  analytic x i j:= by
    simp_rw [W.write_move_apply]
    exact (h.analytic_chart x _ _).mul (h.analytic_block x _ _ _)
variable {H:Type*} (r:H→ ι x)
lemma page_eq (F:Matrix S H (PowerSeries ℂ)) (M:Matrix J J (PowerSeries ℂ))
    (hf:∀ s i,taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm:∀ i a b,taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M:= by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page,of_apply,W.write_move_apply,Prod.map_fst,Prod.map_snd,id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _),hf,hm]
  rfl
lemma scan_eq (F:Matrix H S (PowerSeries ℂ)) (M:Matrix J J (PowerSeries ℂ))
    (hf:∀ i s,taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm:∀ i a b,taylorSeries x (fun z =>
      let p:= direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M:= by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan,of_apply,W.move_read_apply,Prod.map_fst,Prod.map_snd,id_eq]
  simp_rw [← direct_symm x,h.symm,Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _),hf,
      hm,mul_comm]
  rfl
end Sound
variable {a b:ℝ} {p:πpath x y}
omit [DecidableEq J]
lemma move_small (hb:∀ i,MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _
lemma chart_small (h:(W.chart x).Small b) :
    (W.display.chart x).Small b:= by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)
lemma paint_small (hb:∀ i,MatSmall a (W.block p i))
    (hx:(W.chart x).Small b) (hy:(W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)
end Wreath
end OAT.Curves.Continuation
end
end
end

-- Curves.Taylor.JetHeight
section
section
namespace OAT.Curves.Cover
open Arith PowerSeries Real
theorem Window.series_le {L:Line qbar} {A:Cover L} {a c:qbar}
    {v:Emb qbar} {l:ℝ} (ha:A.Window a v l) (hc:A.Window c v l)
    {n r:ℕ} {x:A} (hx:L.d ^ r • x ∈ A.W n)
    {b:ℝ} (h:∀ j,v.abv (A.jets a (n+1) (L.d ^ r • x) j) ≤ exp b)
    (p:A.Fiber (.id _) c) {i m:ℕ} (him:i ≤ m) :
    v.abv (coeff i (A.taylor p.val x)) ≤ exp ((2 * n + r + 2 + m) * l + b):= by
  refine (hc.clearing hx p i).trans
    ((mul_le_mul_of_nonneg_left (ha.bound hx (exp_nonneg _) h) (exp_nonneg _)).trans ?_)
  rw [← mul_assoc,← exp_add,← add_mul,← exp_add]
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (by
    have:(i:ℝ) ≤ m:= by exact_mod_cast him
    linarith) ha.nonneg) _)
variable [WindowKit]
private theorem jetHeight_id {L:Line qbar} (A:Cover L) (p:A.Pt (.id qbar)) (x:A) :
    LinearJetHeight (A.taylor p x):= by
  obtain ⟨r,hx⟩:= exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩:= reg_iff_exists_W.mp hx
  let a:= A.z p
  let J:= A.jets a (n+1) (L.d ^ r • x)
  let g:= A.deg.factorial
  have ha:L.d.eval a ≠ 0:= (A.eval_isUnit p).ne_zero
  obtain ⟨C,hC,h⟩:= WindowKit.bound L a ha
  obtain ⟨l,b,_,h⟩:= h g
  specialize h (A:= A) (.inr rfl)
  have hC':0 ≤ C * log (g + 2) :=
    mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hJ:= affineHeight_nonneg J
  refine ⟨(2 * n + r + 2) * (C * log (g + 2)) + affineHeight J,
    add_nonneg (mul_nonneg (by positivity) hC') hJ,fun m => ?_⟩
  have b1:= b.mul (by positivity:0 ≤ 2 * (n:ℝ) + r + 2 + m)
  have b2:= Emb.budget_logsAff (Set.finite_range J)
  apply le_trans ((b1.add b2).aff fun v i => (h v).series_le (h v) hn
    (v.abv_le_exp_logsAff (Set.finite_range J)) ⟨p,rfl⟩ (Nat.le_of_lt_succ i.isLt))
  rw [add_mul _ (affineHeight J),mul_right_comm _ (C * _) ((m:ℝ) + 1)]
  gcongr
  · rw [mul_add,mul_one,add_comm]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · exact le_mul_of_one_le_right hJ (by simp)
theorem taylor_height {k:Type} [Field k] {L:Line k} (A:Cover L)
    {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι:k →+* K} (p:A.Pt ι) (x:A) :
    LinearJetHeight (A.taylor p x):= by
  let σ:= (IsAlgClosed.lift:K →ₐ[ℚ] qbar).toRingHom
  let e:= A.change (σ.comp ι)
  rw [← LinearJetHeight.map_iff σ,← taylor_map,
    ← e.taylor_pt_symm (ι':= .id _) (p.map σ)]
  exact jetHeight_id _ _ _
end OAT.Curves.Cover
end
end

-- Curves.Paths.Monodromy
section
section
noncomputable section
namespace OAT.Curves.Cover
open Set Function Filter Topology
variable {k:Type} [Field k] {L:Line k} (A:Cover L) (ι:k →+* ℂ)
public abbrev projC:C(A.Pt ι,U (L.poles ι)):= ⟨_,A.continuous_proj ι⟩
public def pathAction:PathAction (fun x:U (L.poles ι) => A.Fiber ι x) :=
  (Covering.action (A.isCoveringMap ι)).rename (A.projFiber ι)
public def pathActionIso :
    (Covering.action (A.isCoveringMap ι)).Iso (A.pathAction ι) :=
  (Covering.action (A.isCoveringMap ι)).renameIso (A.projFiber ι)
variable {ι} {x y w:U (L.poles ι)}
public def monodromy (γ:πpath x y):A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).act γ
@[simp] theorem monodromy_trans (γ:πpath x y) (δ:πpath y w) (a:A.Fiber ι x) :
    A.monodromy (γ.trans δ) a = A.monodromy δ (A.monodromy γ a) :=
  (A.pathAction ι).act_trans γ δ a
@[simp] theorem monodromy_refl (x:U (L.poles ι)) :
    A.monodromy (.refl x) = .refl _ :=
  (A.pathAction ι).act_refl x
@[simp] theorem monodromy_symm (γ:πpath x y) :
    A.monodromy γ.symm = (A.monodromy γ).symm :=
  (A.pathAction ι).act_symm γ
theorem proj_eq (a:A.Fiber ι x):A.proj ι a.val = x :=
  Subtype.ext a.property
theorem monodromy_eq_iff (γ:πpath x y) (a:A.Fiber ι x) (b:A.Fiber ι y) :
    A.monodromy γ a = b ↔ ∃ Γ:πpath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b):= by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.monodromy_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)
public def lift (γ:πpath x y) (a:A.Fiber ι x) :
    πpath a.val (A.monodromy γ a).val :=
  (A.isCoveringMap ι).liftPathQuotient γ ((A.projFiber ι x).symm a)
theorem proj_map_injective {a b:A.Pt ι} :
    Injective ((·.map (A.projC ι)):πpath a b→ _) :=
  (A.isCoveringMap ι).injective_path_homotopic_map _ _
theorem proj_lift (γ:πpath x y) (a:A.Fiber ι x) :
    (A.lift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.monodromy γ a)) :=
  (A.isCoveringMap ι).map_liftPathQuotient γ ((A.projFiber ι x).symm a)
theorem monodromy_eq (γ:πpath x y) (a:A.Fiber ι x) (b:A.Fiber ι y)
    (Γ:πpath a.val b.val)
    (h:Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.monodromy γ a = b :=
  (A.monodromy_eq_iff γ a b).mpr ⟨Γ,h⟩
theorem lift_unique (γ:πpath x y) (a:A.Fiber ι x) (b:A.Fiber ι y)
    (Γ:πpath a.val b.val)
    (h:Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.lift γ a = Γ.cast rfl (congrArg _ (A.monodromy_eq γ a b Γ h)):= by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift,Path.Homotopic.Quotient.map_cast,h,Path.Homotopic.Quotient.cast_cast]
theorem lift_trans (γ:πpath x y) (δ:πpath y w) (a:A.Fiber ι x) :
    A.lift (γ.trans δ) a =
      ((A.lift γ a).trans (A.lift δ (A.monodromy γ a))).cast rfl
        (congrArg _ (A.monodromy_trans γ δ a)):= by
  refine A.lift_unique _ a _ _ ?_
  rw [πpath.map_trans,proj_lift,proj_lift,← πpath.cast_trans]
theorem lift_refl (x:U (L.poles ι)) (a:A.Fiber ι x) :
    A.lift (.refl x) a = (Path.Homotopic.Quotient.refl a.val).cast rfl (by simp):= by
  refine A.lift_unique _ a a _ ?_
  have e {x y:U (L.poles ι)} (h:y = x) :
      (Path.Homotopic.Quotient.refl x).cast h h = .refl y:= by subst x; simp
  rw [e]; simp
theorem lift_symm (γ:πpath x y) (a:A.Fiber ι x) :
    A.lift γ.symm (A.monodromy γ a) = (A.lift γ a).symm.cast rfl (by simp):= by
  refine A.lift_unique _ _ a _ ?_
  rw [πpath.map_symm,proj_lift,πpath.cast_symm]
public def liftPath (γ:Path x y) (a:A.Fiber ι x) :
    Path a.val (A.monodromy (.mk γ) a).val where
  toContinuousMap:= (A.isCoveringMap ι).liftPath γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)
  source':= (A.isCoveringMap ι).liftPath_zero ..
  target':= rfl
@[simp] theorem proj_liftPath (γ:Path x y) (a:A.Fiber ι x) (t) :
    A.proj ι (A.liftPath γ a t) = γ t :=
  congrFun ((A.isCoveringMap ι).liftPath_lifts γ.toContinuousMap a.val
    (γ.source.trans (A.proj_eq a).symm)) t
theorem monodromy_lift (γ:Path x y) (a:A.Fiber ι x) :
    ∃ q:Path a.val (A.monodromy (.mk γ) a).val,∀ t,A.proj ι (q t) = γ t :=
  ⟨_,A.proj_liftPath γ a⟩
theorem lift_mk (γ:Path x y) (a:A.Fiber ι x) :
    A.lift (.mk γ) a = .mk (A.liftPath γ a):= by
  apply A.proj_map_injective
  beta_reduce
  rw [proj_lift]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t:2
  exact (A.proj_liftPath γ a t).symm
public def proMonodromy (γ:ProPath x y):A.Fiber ι x ≃ A.Fiber ι y :=
  (A.pathAction ι).proAct γ
@[simp] theorem proMonodromy_trans (γ:ProPath x y) (δ:ProPath y w) (a:A.Fiber ι x) :
    A.proMonodromy (γ.trans δ) a = A.proMonodromy δ (A.proMonodromy γ a) :=
  (A.pathAction ι).proAct_trans γ δ a
@[simp] theorem proMonodromy_refl (x:U (L.poles ι)) :
    A.proMonodromy (.refl x) = .refl _ :=
  (A.pathAction ι).proAct_refl
@[simp] theorem proMonodromy_symm (γ:ProPath x y) :
    A.proMonodromy γ.symm = (A.proMonodromy γ).symm :=
  (A.pathAction ι).proAct_symm γ
theorem proMonodromy_eq_iff (γ:ProPath x y) (a:A.Fiber ι x) (b:A.Fiber ι y) :
    A.proMonodromy γ a = b ↔ ∃ Γ:ProPath a.val b.val,
      Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b):= by
  rw [← (A.projFiber ι y).symm.injective.eq_iff]
  have:Finite (Pfiber (A.proj ι) x):= (A.proj_finCovering ι).finite x
  change ((A.pathActionIso ι).symm.e y) ((A.pathAction ι).proAct _ _) = _ ↔ _
  rw [← (A.pathActionIso ι).symm.proAct]
  exact Covering.proAct_eq_iff (A.isCoveringMap ι) _
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)
public def proLift (γ:ProPath x y) (a:A.Fiber ι x) :
    ProPath a.val (A.proMonodromy γ a).val :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose
theorem proj_proMap_injective {a b:A.Pt ι} :
    Injective ((·.map (A.projC ι)):ProPath a b→ _) :=
  have:Finite (Pfiber (A.proj ι) (A.proj ι a)):= (A.proj_finCovering ι).finite _
  Covering.proMap_injective (A.isCoveringMap ι) _ _
theorem proj_proLift (γ:ProPath x y) (a:A.Fiber ι x) :
    (A.proLift γ a).map (A.projC ι) =
      γ.cast (A.proj_eq a) (A.proj_eq (A.proMonodromy γ a)) :=
  ((A.proMonodromy_eq_iff γ a _).mp rfl).choose_spec
theorem proMonodromy_eq (γ:ProPath x y) (a:A.Fiber ι x) (b:A.Fiber ι y)
    (Γ:ProPath a.val b.val)
    (h:Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proMonodromy γ a = b :=
  (A.proMonodromy_eq_iff γ a b).mpr ⟨Γ,h⟩
theorem proLift_unique (γ:ProPath x y) (a:A.Fiber ι x) (b:A.Fiber ι y)
    (Γ:ProPath a.val b.val)
    (h:Γ.map (A.projC ι) = γ.cast (A.proj_eq a) (A.proj_eq b)) :
    A.proLift γ a = Γ.cast rfl (congrArg _ (A.proMonodromy_eq γ a b Γ h)):= by
  apply A.proj_proMap_injective
  beta_reduce
  rw [proj_proLift,ProPath.map_cast,h,ProPath.cast_cast]
theorem proLift_trans (γ:ProPath x y) (δ:ProPath y w) (a:A.Fiber ι x) :
    A.proLift (γ.trans δ) a =
      ((A.proLift γ a).trans (A.proLift δ (A.proMonodromy γ a))).cast rfl
        (congrArg _ (A.proMonodromy_trans γ δ a)):= by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_trans,proj_proLift,proj_proLift,← ProPath.cast_trans]
theorem proLift_refl (x:U (L.poles ι)) (a:A.Fiber ι x) :
    A.proLift (.refl x) a = (ProPath.refl a.val).cast rfl (by simp):= by
  refine A.proLift_unique _ a a _ ?_
  simp
theorem proLift_symm (γ:ProPath x y) (a:A.Fiber ι x) :
    A.proLift γ.symm (A.proMonodromy γ a) = (A.proLift γ a).symm.cast rfl (by simp):= by
  refine A.proLift_unique _ _ a _ ?_
  rw [ProPath.map_symm,proj_proLift,ProPath.symm_cast]
@[simp] theorem proMonodromy_of (γ:πpath x y) :
    A.proMonodromy (.of γ) = A.monodromy γ :=
  (A.pathAction ι).proAct_of γ
theorem proLift_of (γ:πpath x y) (a:A.Fiber ι x) :
    A.proLift (.of γ) a = (ProPath.of (A.lift γ a)).cast rfl (by simp):= by
  refine A.proLift_unique _ a _ _ ?_
  rw [ProPath.map_of,proj_lift,ProPath.of_cast]
theorem lc_proMonodromy (x y:U (L.poles ι)) (a:A.Fiber ι x) :
    IsLocallyConstant (fun γ:ProPath x y => A.proMonodromy γ a) :=
  (A.pathAction ι).lc a
theorem proLift_continuous {X:Type*} [TopologicalSpace X]
    {γ:X→ ProPath x y} (hc:Continuous γ) (a:A.Fiber ι x)
    (b:A.Fiber ι y) (hb:∀ t,b = A.proMonodromy (γ t) a) :
    Continuous (fun t => (A.proLift (γ t) a).cast rfl (congrArg _ (hb t))):= by
  refine ((ProPath.continuous_map _).isClosedEmbedding
    A.proj_proMap_injective).isEmbedding.continuous_iff.mpr ?_
  simp only [Function.comp_def,ProPath.map_cast,proj_proLift,ProPath.cast_cast]
  exact (ProPath.continuous_cast (A.proj_eq a) (A.proj_eq b)).comp hc
variable {A} {B:Cover L}
public abbrev pullC (f:A →ₐ[L.R] B) (ι:k →+* ℂ) :
    C(B.Pt ι,A.Pt ι):= ⟨_,continuous_pull f ι⟩
theorem monodromy_pull (f:A →ₐ[L.R] B) (γ:πpath x y) (a:B.Fiber ι x) :
    A.monodromy γ (pullFiber f a) = pullFiber f (B.monodromy γ a):= by
  apply A.monodromy_eq γ _ _ ((B.lift γ a).map (pullC f ι))
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f:= (A.projC ι).comp (pullC f ι)) (g:= B.projC ι) (proj_pull f),proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl
theorem lift_pull (f:A →ₐ[L.R] B) (γ:πpath x y) (a:B.Fiber ι x) :
    A.lift γ (pullFiber f a) =
      ((B.lift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (monodromy_pull f γ a)):= by
  refine A.lift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp,
    πpath.map_congr _ (f:= (A.projC ι).comp (pullC f ι)) (g:= B.projC ι) (proj_pull f),proj_lift,
    Path.Homotopic.Quotient.cast_cast]
  rfl
theorem proMonodromy_pull (f:A →ₐ[L.R] B) (γ:ProPath x y) (a:B.Fiber ι x) :
    A.proMonodromy γ (pullFiber f a) = pullFiber f (B.proMonodromy γ a):= by
  apply A.proMonodromy_eq γ _ _ ((B.proLift γ a).map (pullC f ι))
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f:= (A.projC ι).comp (pullC f ι)) (g:= B.projC ι) (proj_pull f),
    proj_proLift,ProPath.cast_cast]
  rfl
theorem proLift_pull (f:A →ₐ[L.R] B) (γ:ProPath x y) (a:B.Fiber ι x) :
    A.proLift γ (pullFiber f a) =
      ((B.proLift γ a).map (pullC f ι)).cast rfl
        (congrArg Subtype.val (proMonodromy_pull f γ a)):= by
  refine A.proLift_unique γ (pullFiber f a) (pullFiber f _) _ ?_
  erw [← ProPath.map_comp,
    ProPath.map_congr _ (f:= (A.projC ι).comp (pullC f ι)) (g:= B.projC ι) (proj_pull f),
    proj_proLift,ProPath.cast_cast]
  rfl
variable (x)
theorem faithfulFiber :
    Injective (fun f:A →ₐ[L.R] B =>
      (pullFiber f:B.Fiber ι x→ A.Fiber ι x)):= by
  intro f g h
  apply pull_injective ι
  funext b
  exact congrArg Subtype.val
    ((A.monodromy (direct (B.proj ι b) x)).injective
      ((monodromy_pull f _ ⟨b,rfl⟩).trans ((congrFun h _).trans (monodromy_pull g _ _).symm)))
theorem RET.fullFiber [RET] [IsAlgClosed k] (g:B.Fiber ι x→ A.Fiber ι x)
    (h:∀ (γ:πpath x x) b,A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃! f:A →ₐ[L.R] B,pullFiber f = g:= by
  obtain ⟨t,ct,ht,et⟩:= Covering.exists_continuous_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((A.projFiber ι x).symm ∘ g ∘ B.projFiber ι x)
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,rfl,_⟩:= RET.full t ct (fun b => congrArg Subtype.val (ht b))
  have e:pullFiber f = g :=
    funext fun b => Subtype.ext (et ((B.projFiber ι x).symm b))
  exact ⟨f,e,fun _ he => faithfulFiber x (he.trans e.symm)⟩
theorem RET.equivFiber [RET] [IsAlgClosed k] (g:B.Fiber ι x ≃ A.Fiber ι x)
    (h:∀ (γ:πpath x x) b,A.monodromy γ (g b) = g (B.monodromy γ b)) :
    ∃ f:A ≃ₐ[L.R] B,pullFiber f.toAlgHom = g:= by
  obtain ⟨t,ht,et⟩:= Covering.exists_homeo_loops (B.isCoveringMap ι) (A.isCoveringMap ι)
    ((B.projFiber ι x).trans (g.trans (A.projFiber ι x).symm))
    (fun γ b => congrArg (A.projFiber ι x).symm (h γ _))
  obtain ⟨f,hf⟩:= RET.exists_equiv t (fun b => congrArg Subtype.val (ht b))
  exact ⟨f,funext fun b => Subtype.ext ((congrFun hf b.val).trans
    (et ((B.projFiber ι x).symm b)))⟩
variable {x} (A)
theorem exists_monodromy_eq (a:A.Fiber ι x) (b:A.Fiber ι y) :
    (∃ γ:πpath x y,A.monodromy γ a = b) ↔ Joined a.val b.val:= by
  simp_rw [← (A.projFiber ι y).symm.injective.eq_iff]
  exact Covering.exists_monodromy_eq (A.isCoveringMap ι)
    ((A.projFiber ι x).symm a) ((A.projFiber ι y).symm b)
theorem locallyPath (ι:k →+* ℂ) :
    LocallyPathConnectedSpace (A.Pt ι) :=
  Covering.locallyPath (A.isCoveringMap ι)
theorem connected_iff_monodromy (x:U (L.poles ι)) :
    ConnectedSpace (A.Pt ι) ↔ Nonempty (A.Fiber ι x) ∧
      ∀ a b:A.Fiber ι x,∃ γ:πpath x x,A.monodromy γ a = b:= by
  let m (a:A.Pt ι):= A.monodromy (direct (A.proj ι a) x) ⟨a,rfl⟩
  simp only [exists_monodromy_eq]
  constructor
  · intro h
    have:= A.locallyPath ι
    have:PathConnectedSpace (A.Pt ι):= .of_locallyPathConnectedSpace
    exact ⟨h.toNonempty.map m,fun _ _ => PathConnectedSpace.joined _ _⟩
  · rintro ⟨ne,h⟩
    have j a:Joined a (m a).val :=
      (A.exists_monodromy_eq (x:= A.proj ι a) ⟨a,rfl⟩ _).mp ⟨direct _ _,rfl⟩
    have:PathConnectedSpace (A.Pt ι) :=
      ⟨ne.map Subtype.val,fun a b => (j a).trans ((h _ _).trans (j b).symm)⟩
    infer_instance
public def directSection (x:U (L.poles ι)) (a:A.Fiber ι x) (t:ℂ):A.Pt ι :=
  (A.monodromy (direct x (toU _ t)) a).val
theorem tendsto_monodromy (a:A.Fiber ι x) :
    Tendsto (fun y => (A.monodromy (direct x y) a).val) (𝓝 x) (𝓝 a.val) :=
  (A.isCoveringMap ι).tendsto_monodromy_direct ((A.projFiber ι x).symm a)
theorem continuousAt_monodromy (a:A.Fiber ι x)
    (h:segment ℝ (x:ℂ) y ⊆ U (L.poles ι)) :
    ContinuousAt (fun y => (A.monodromy (direct x y) a).val) y:= by
  apply (A.tendsto_monodromy (A.monodromy (direct x y) a)).congr'
  filter_upwards [eventually_direct_trans h] with _ he
  rw [← he,monodromy_trans]
@[simp] theorem directSection_coe (a:A.Fiber ι x) (y:U (L.poles ι)) :
    A.directSection x a y = (A.monodromy (direct x y) a).val:= by
  rw [directSection,toU_coe]
theorem z_directSection (a:A.Fiber ι x) {t:ℂ} (ht:t ∈ U (L.poles ι)) :
    A.z (A.directSection x a t) = t :=
  (A.monodromy _ a).prop.trans (coe_toU ht)
theorem continuousAt_directSection (a:A.Fiber ι x) {t:ℂ}
    (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι)) :
    ContinuousAt (A.directSection x a) t:= by
  let y:U (L.poles ι):= ⟨t,h (right_mem_segment ..)⟩
  change Tendsto _ (𝓝 t) (𝓝 (A.directSection x a y))
  rw [directSection_coe]
  exact (A.continuousAt_monodromy (y:= y) a h).tendsto.comp (tendsto_toU y)
open Analytic
theorem holAt_directSection (a:A.Fiber ι x) {t:ℂ}
    (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι)) :
    HolAt (A.directSection x a) t :=
  (A.regAt_z_iff (A.continuousAt_directSection a h)).mp <|
    holAt_iff.mpr (analyticAt_id.congr
      (((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
        (fun _ hw => (A.z_directSection a hw).symm)))
theorem analytic_directSection (a:A.Fiber ι x) {t:ℂ}
    (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι)) (s:A) :
    AnalyticAt ℂ (fun w => A.directSection x a w s) t :=
  ((Sol.regAt_apply _ s).comp (A.holAt_directSection a h)).analyticAt
theorem monodromy_analytic (a:A.Fiber ι x) (s:A) :
    AnalyticAt ℂ (fun w => (A.monodromy (direct x (toU _ w)) a).val s) (x:ℂ) :=
  A.analytic_directSection a
    (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop) s
theorem proj_lift_direct (a:A.Fiber ι x) (y:U (L.poles ι)) :
    (A.lift (direct x y) a).map (A.projC ι) = direct _ _:= by
  rw [proj_lift,direct_cast]
  rfl
theorem extend_lift_direct {s:Set ℂ} (cs:Convex ℝ s) (hs:s ⊆ U (L.poles ι))
    (hx:(x:ℂ) ∈ s) (a:A.Fiber ι x)
    (r:Path (A.monodromy (direct x y) a).val (A.monodromy (direct x w) a).val)
    (hr:∀ u,A.z (r u) ∈ s) :
    A.lift (direct x w) a = (A.lift (direct x y) a).trans (.mk r):= by
  apply A.proj_map_injective
  beta_reduce
  have e:(Path.Homotopic.Quotient.mk r).map (A.projC ι) = direct _ _ :=
    eq_direct (p:= r.map (A.projC ι).continuous) cs hs hr
  rw [πpath.map_trans,e,proj_lift_direct,proj_lift_direct]
  apply (direct_trans cs hs _ _ _).symm
  · change A.z a.val ∈ s; rw [a.property]; exact hx
  · simpa using hr 0
  · simpa using hr 1
theorem branch_directSection (a:A.Fiber ι x) {t:ℂ}
    (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι)) :
    ∀ V ∈ 𝓝 (A.directSection x a t),∀ᶠ w in 𝓝 t,
      ∃ r:Path (A.directSection x a t) (A.directSection x a w),
        (∀ u,r u ∈ V) ∧
          A.lift (direct x (toU _ w)) a =
            (A.lift (direct x (toU _ t)) a).trans (.mk r):= by
  intro V hV
  have:= A.locallyPath ι
  obtain ⟨s,hs,os,cs,hx,ht⟩ :=
    exists_open_convex_of_segment_subset (isOpen_U _) h
  have hn:A.z ⁻¹' s ∈ 𝓝 (A.directSection x a t):= by
    apply (os.preimage (A.continuous_z ι)).mem_nhds
    show A.z _ ∈ s
    rw [z_directSection A a (hs ht)]
    exact ht
  filter_upwards [(A.continuousAt_directSection a h).tendsto.eventually
    (pathComponentIn_mem_nhds (inter_mem hV hn))] with _ hj
  obtain ⟨r,hr⟩:= hj
  exact ⟨r,fun u => (hr u).1,A.extend_lift_direct cs hs hx a r (fun u => (hr u).2)⟩
namespace UnitCover
public def sheet (x:U (L.poles ι)):(unit L).Fiber ι x :=
  ⟨(L.solEquiv ι).symm x,congrArg Subtype.val ((L.solEquiv ι).apply_symm_apply x)⟩
theorem eq_sheet (a:(unit L).Fiber ι x):a = sheet x :=
  Subtype.ext ((L.solEquiv ι).injective
    (Subtype.ext (a.property.trans (sheet x).property.symm)))
theorem monodromy_unit (γ:πpath x y) (a:(unit L).Fiber ι x) :
    (unit L).monodromy γ a = sheet y :=
  eq_sheet _
theorem lift_unit (γ:πpath x y) :
    (unit L).lift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm:C(U (L.poles ι),Sol ι L.R))).cast rfl
        (congrArg Subtype.val (monodromy_unit γ _)):= by
  refine (unit L).lift_unique γ _ (sheet y) _ ?_
  erw [← Path.Homotopic.Quotient.map_comp,πpath.map_congr _
    (f:= ((unit L).projC ι).comp ((L.solEquiv ι).symm:C(U (L.poles ι),Sol ι L.R))) (g:= .id _)
    ((L.solEquiv ι).apply_symm_apply),πpath.map_id]
  rfl
theorem proMonodromy_unit (γ:ProPath x y) (a:(unit L).Fiber ι x) :
    (unit L).proMonodromy γ a = sheet y :=
  eq_sheet _
theorem proLift_unit (γ:ProPath x y) :
    (unit L).proLift γ (sheet x) =
      (γ.map ((L.solEquiv ι).symm:C(U (L.poles ι),Sol ι L.R))).cast rfl
        (congrArg Subtype.val (proMonodromy_unit γ _)):= by
  refine (unit L).proLift_unique γ _ (sheet y) _ ?_
  erw [← ProPath.map_comp,ProPath.map_congr _
    (f:= ((unit L).projC ι).comp ((L.solEquiv ι).symm:C(U (L.poles ι),Sol ι L.R))) (g:= .id _)
    ((L.solEquiv ι).apply_symm_apply),ProPath.map_id]
  rfl
end UnitCover
end OAT.Curves.Cover
end
end
end

-- Arc.Preparation
section
section
noncomputable section
namespace OAT.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (log exp)
variable {ι:Type} [DecidableEq ι] [Fintype ι] {n:ℕ}
public structure Terrain (ι:Type) [DecidableEq ι] [Fintype ι]
    (S:Type) [Fintype S] (A:Finset ℂ) where
  F:U A→ Type
  [fin:∀ x,Fintype (F x)]
  chart (x):Coord S (F x) ℂ
  act {x y:U A}:πpath x y→ F x ≃ F y
  tr {x y:U A}:πpath x y→ F x→ GL ι ℂ
public noncomputable instance _inst_b703_fin_1:{ι:Type}→ [inst:DecidableEq.{1} ι]→ [inst_1:Fintype.{0} ι]→ {S:Type}→ [inst_2:Fintype.{0} S]→ {A:Finset.{0} ℂ}→ (self:OAT.Arc.Terrain ι S A)→ (x:↑(OAT.Curves.U A))→ Fintype.{0} (self.F x):= @_root_.OAT.Arc.Terrain.fin
namespace Terrain
variable {S:Type} [Fintype S] {A:Finset ℂ} (T:Terrain ι S A)
public def localMat (x) (u:T.F x) (z:ℂ):GL ι ℂ :=
  T.tr (direct x (toU _ z)) u
public def localWrite (x) (u:T.F x) (s:S) (z:ℂ):ℂ :=
  (T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)
public def localRead (x) (u:T.F x) (s:S) (z:ℂ):ℂ :=
  (T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s
public structure Moderate (grade:ι→ ℕ) (C H:ℝ):Prop where
  refl (x):T.act (.refl x) = .refl _
  trans {x y z} (p:πpath x y) (q:πpath y z) :
    T.act (p.trans q) = (T.act p).trans (T.act q)
  refl_tr (x) (u):T.tr (.refl x) u = 1
  trans_tr {x y z} (p:πpath x y) (q:πpath y z) (u) :
    T.tr (p.trans q) u = T.tr q (T.act p u) * T.tr p u
  upper {x y} (p:πpath x y) (u):(T.tr p u).val.BlockUnitriangular grade
  analytic_write (x u s):AnalyticAt ℂ (T.localWrite x u s) x
  analytic_read (x u s):AnalyticAt ℂ (T.localRead x u s) x
  analytic (x u i j):AnalyticAt ℂ (fun z => (T.localMat x u z).val i j) (x:ℂ)
  chart_small {x r}:1 ≤ r→ InCore (exp r) x→ (T.chart x).Small (H + C * r)
  tr_small {x y r} (u):1 ≤ r→ Edge (exp r) x y →
    MatSmall (C * r) (T.tr (direct x y) u).val
variable [NeZero n] {x y:U A}
public structure Match (a:Sheet ι n→ T.F x) (b:Sheet ι n→ T.F y)
    (t:Transition ι) (σ:GQ) (p:πpath x y) (g:GL ι ℤ):Prop where
  matrix (u):T.tr p (a u) = t.dR σ g
  update (u' u):b u' = T.act p (a u) ↔ u' = t.step σ n g * u
end Terrain
public structure Slot (ι:Type) [DecidableEq ι] [Fintype ι] (n:ℕ) where
  S:Type
  [fin:Fintype S]
  write:Matrix S (Sheet ι n) (PowerSeries qbar)
  read:Matrix (Sheet ι n) S (PowerSeries qbar)
public noncomputable instance _inst_b703_fin_2:{ι:Type}→ [inst:DecidableEq.{1} ι]→ [inst_1:Fintype.{0} ι]→ {n:ℕ}→ (self:OAT.Arc.Slot ι n)→ Fintype.{0} self.S:= @_root_.OAT.Arc.Slot.fin
namespace Slot
variable [NeZero n]
public structure Controlled (s:Slot ι n) (t:Transition ι) (C H:ℝ):Prop where
  card:(Fintype.card s.S:ℝ) ≤ C * Fintype.card (Sheet ι n)
  height_write (m:ℕ):SmallHeight (H + C * m * log n) (jetMat m s.write)
  height_read (m:ℕ):SmallHeight (H + C * m * log n) (jetMat m s.read)
  invariant (σ:GK t.K):∃ e:Equiv.Perm s.S,
    (∀ i u,PowerSeries.map (σ:GQ).toAlgHom.toRingHom (s.write i u) =
      s.write (e i) (t.src.orient σ n * u)) ∧
    (∀ u i,PowerSeries.map (σ:GQ).toAlgHom.toRingHom (s.read u i) =
      s.read (t.dst.orient σ n * u) (e i))
public structure Scene (s:Slot ι n) (t:Transition ι) (h h':Hol ι) (σ:GQ)
    (R δ:ℝ) (l:ℕ) (w:ℕ→ qbar) (C H:ℝ) where
  A:Finset ℂ
  geom:Geometry A R
  T:Terrain ι s.S A
  moderate:T.Moderate t.grade C H
  x:U A
  y:U A
  a:Sheet ι n→ T.F x
  b:Sheet ι n→ T.F y
  z:ℕ→ U A
  chain:Chain R δ l z
  base (i):emb σ (w i) = z i
  path:πpath x y
  traces:Traces path l z
  target:σ = 1→ T.Match a b t σ path t.target
  moves (p:πpath x y) :
    (∀ u' u,b u' ≠ T.act p (a u)) ∨
      (∃ g ∈ t.moves σ,T.Match a b t σ p g)
  write (i u) :
    taylorSeries x (T.localWrite x (a u) i) =
      PowerSeries.map (emb σ) (s.write i u)
  read (u i) :
    taylorSeries y (T.localRead y (b u) i) =
      PowerSeries.map (emb σ) (s.read u i)
  hol (u v) :
    taylorSeries x (fun z => glEntries (T.localMat x (a u) z) v) =
      PowerSeries.map (emb σ) (glEntries h v)
  hol' (u v) :
    taylorSeries y (fun z => glEntries (T.localMat y (b u) z)⁻¹ v) =
      PowerSeries.map (emb σ) (glEntries h' v)
end Slot
public def Prepared (t:Transition ι) (Q:Prop):Prop :=
  {g | ∃ σ,t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite ∧
  ∃ R:ℝ,100 ≤ R ∧ ∀ δ:ℝ,0 < δ →
    ∃ (l:ℕ) (w:ℕ→ qbar) (C:ℕ) (h h':Hol ι),
      (∀ i,(w i:ℂ) ∈ t.K) ∧ t.delta = w 0 - w l ∧
      1 ≤ C ∧ Light t C h ∧ Light t C h' ∧
      ∀ n:ℕ,[NeZero n]→ 2 ≤ n →
        ∃ (s:Slot ι n) (H:ℝ),1 ≤ H ∧ (Q→ H ≤ (n:ℝ)^C) ∧
          s.Controlled t C H ∧
          ∀ σ,t.valid σ→ Nonempty (s.Scene t h h' σ R δ l w C H)
end OAT.Arc
end
end
end

-- Curves.Continuation.Cut
section
section
noncomputable section
namespace OAT
open Matrix MatrixApprox
open scoped Kronecker
variable {m n:ℕ}
section Arithmetic
variable {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
open Arith Emb
lemma translateMat_family_height (m n:ℕ) {X:Type*} (z:X→ K)
    (hz:(Set.range z).Finite) :
    MatHeight ((1 + affineHeight z) * n) (fun x => translateMat m n (z x)):= by
  rw [add_mul,one_mul,mul_comm (affineHeight z)]
  refine ⟨_,(Budget.arch (Nat.cast_nonneg n)).add
    ((Budget.logsAff hz).const_mul (Nat.cast_nonneg n)),?_⟩
  intro v x i j
  simp only [translateMat_apply]
  apply v.abv_mul_le
  · rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast,← Real.norm_eq_abs]
    exact (norm_natCast_choose_le ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  · refine (v.abv_pow_le (v.abv_le_exp_logsAff hz x) _).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans j.isLt.le)) (v.logsAff_nonneg hz))
lemma translateMat_height (m n:ℕ) (z:K) :
    SmallHeight ((1 + height z) * n) (translateMat m n z) :=
  translateMat_family_height m n (fun _:Unit => z) (Set.finite_range _)
namespace Curves.Continuation
lemma tau_height (t:ℕ) (z:ℕ→ K) :
    ∃ c:ℝ,0 ≤ c ∧ ∀ m:ℕ,SmallHeight (c * m) (tau m t z):= by
  induction t generalizing z with
  | zero =>
    exact ⟨0,le_rfl,fun m => by rw [tau_zero,zero_mul]; exact SmallHeight.one⟩
  | succ t ih =>
    obtain ⟨c,hc,h⟩:= ih (fun i => z (i+1))
    have hz:= height_nonneg (z 1 - z 0)
    refine ⟨c + (1 + height (z 1 - z 0)) * 2^(t+1) + 2^t,by positivity,fun m => ?_⟩
    rw [tau_succ]
    refine ((h m).mul (translateMat_height ..)).mono ?_
    rw [add_mul (c+_),Fintype.card_fin,len_eq,len_eq]
    push_cast
    apply add_le_add
    · rw [add_mul c,mul_assoc]
    · exact Real.log_le_self (by positivity)
end Curves.Continuation
end Arithmetic
namespace Curves.Continuation
variable {R S I J:Type*} [Fintype J] [DecidableEq J] {a r:ℝ}
lemma cut_map [CommSemiring R] [CommSemiring S]
    (d:R) (M:Matrix (I × Fin m) (J × Fin n) R) (f:R →+* S) :
    (cut d M).map f = cut (f d) (M.map f):= by
  rw [cut,cut,Matrix.map_mul,map_kronecker,translateMat_map,
    Matrix.map_one _ (map_zero _) (map_one _)]
lemma cut_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {M:Matrix (I × Fin m) (J × Fin n) R} (h:SmallHeight a M) (d:R) :
    SmallHeight (a + (1 + Arith.height d) * m + Real.log (Fintype.card (J × Fin n))) (cut d M):= by
  apply h.mul
  exact (SmallHeight.one.kronecker (translateMat_height ..)).mono (zero_add _).le
lemma cut_near [NormedField R]
    {M N:Matrix (I × Fin m) (J × Fin n) R} (h:Near r a M N)
    {d:R} {b:ℝ} (hb:0 ≤ b) (hd:‖d‖ ≤ Real.exp b) :
    Near r (a + (1+b)*m + Real.log (Fintype.card (J × Fin n))) (cut d M) (cut d N):= by
  apply h.mul_right
  exact (MatSmall.one.kronecker (translateMat_small _ _ hb hd)).mono (zero_add _).le
lemma cut_kronecker [CommSemiring R] (d:R)
    (M:Matrix I J R) (N:Matrix (Fin m) (Fin n) R) :
    cut d (M ⊗ₖ N) = M ⊗ₖ (N * translateMat n m d):= by
  rw [cut,← mul_kronecker_mul,Matrix.mul_one]
lemma allowed_right {l:ℕ} {s:Set (Matrix I J ℂ)}
    {M:Matrix (I × Fin m) (J × Fin n) ℂ} (h:M ∈ allowed m n s)
    (A:Matrix (Fin n) (Fin l) ℂ) :
    M * ((1:Matrix J J ℂ) ⊗ₖ A) ∈ allowed m l s:= by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨L,hL,N,rfl⟩:= h
    rw [← mul_kronecker_mul,Matrix.mul_one]
    exact Submodule.subset_span ⟨L,hL,_,rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h
lemma cut_allowed {s:Set (Matrix I J ℂ)}
    {M:Matrix (I × Fin m) (J × Fin n) ℂ} (h:M ∈ allowed m n s)
    (d:ℂ):cut d M ∈ allowed m m s :=
  allowed_right h _
end Curves.Continuation
end OAT
end
end
end

-- Shared.JetMatHeight
section
section
namespace OAT
open Matrix MatrixApprox Arith Emb
variable {K I J X:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma jetMat_height {n:ℕ} {f:Matrix I J (PowerSeries K)} {x:X→ K}
    (hx:(Set.range x).Finite)
    (h:∀ i j m,m < n→ PowerSeries.coeff m (f i j) ∈ Set.range x) :
    SmallHeight (affineHeight x) (jetMat n f):= by
  refine ⟨_,Budget.logsAff hx,?_⟩
  intro v _ i j
  simp only [jetMat_apply]
  split
  · obtain ⟨a,ha⟩:= h i.1 j.1 (i.2 - j.2:ℕ) (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · rw [map_zero]
    positivity
end OAT
end
end

-- Curves.Integrals.HolMat
section
section
noncomputable section
namespace OAT.Curves
open Matrix KaehlerDifferential Filter Set
open scoped Topology
variable {k:Type} [Field k] {α:Type*}
section
variable {A:Type} [CommRing A] [Algebra k A] {ι:k →+* ℂ}
  {x y z x' y':Sol ι A}
theorem regularHolonomy_cast (w:α→ Ω[A⁄k]) (b:Bound) (γ:πpath x y)
    (hx:x' = x) (hy:y' = y) :
    regularHolonomy w b (γ.cast hx hy) = regularHolonomy w b γ:= by
  subst x' y'; simp
variable [IsAnalyticCurve (Sol ι A)] [Finite α] [DecidableEq α]
  (w:α→ Ω[A⁄k]) (n:ℕ)
public def holMat (γ:πpath x y):GL (Word α n) ℂ :=
  ((holonomy_isUnit (.fin n) (oneForm ι ∘ w) γ).map Series.leftMatrix).unit
theorem holMat_val (γ:πpath x y) :
    (holMat w n γ).val = Series.leftMatrix (regularHolonomy w (.fin n) γ):= rfl
@[simp] theorem holMat_cast (γ:πpath x y) (hx:x' = x) (hy:y' = y) :
    holMat w n (γ.cast hx hy) = holMat w n γ:= by
  subst x' y'; simp
@[simp] theorem holMat_refl (x:Sol ι A):holMat w n (.refl x) = 1 :=
  Units.ext (by rw [holMat_val,Units.val_one,regularHolonomy,holonomy_refl,map_one])
theorem holMat_trans (γ:πpath x y) (δ:πpath y z) :
    holMat w n (γ.trans δ) = holMat w n δ * holMat w n γ :=
  Units.ext (by simp [holMat_val,regularHolonomy,holonomy_trans])
@[simp] theorem holMat_symm (γ:πpath x y) :
    holMat w n γ.symm = (holMat w n γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← holMat_trans])
end
namespace Series
variable {R:Type*} [CommRing R] {n:ℕ} [Finite α] [DecidableEq α]
  (F:TWords R α n)
theorem leftMatrix_eq_of_append {v w:Word α n} {l:List α} (h:l ++ w.val = v.val) :
    leftMatrix F v w = F l:= by
  rw [leftMatrix_apply,mul_apply _ _ v.2]
  rw [Finset.sum_eq_single_of_mem (l,w.val) (by simpa)]
  · rw [W_apply,if_pos ⟨rfl,w.2⟩,mul_one]
  · rintro ⟨u,j⟩ hj hne
    rw [W_apply,if_neg,mul_zero]
    rintro ⟨rfl,_⟩
    exact hne (Prod.ext (List.append_cancel_right ((mem_splits.mp hj).trans h.symm)) rfl)
theorem leftMatrix_eq_of_non_suffix {v w:Word α n}
    (h:¬ w.val <:+ v.val):leftMatrix F v w = 0:= by
  rw [leftMatrix_apply,mul_apply _ _ v.2]
  refine Finset.sum_eq_zero ?_
  rintro ⟨u,j⟩ hj
  rw [W_apply,if_neg,mul_zero]
  rintro ⟨rfl,_⟩
  exact h ⟨u,mem_splits.mp hj⟩
end Series
namespace Cover
variable {L:Line k} (A:Cover L) {ι:k →+* ℂ}
public instance instIsAnalyticCurve:IsAnalyticCurve (A.Pt ι) :=
  ⟨fun x => ⟨A.chart ι x,A.mem_chart_source ι x⟩⟩
open Analytic
lemma oneForm_eval {p:ℂ→ A.Pt ι} {t:ℂ} (hp:HolAt p t) (w:Ω[A⁄k]) :
    (oneForm ι w).eval p t = p t (A.ω.symm w) * deriv (A.z ∘ p) t:= by
  obtain ⟨a,rfl⟩:= A.ω.surjective w
  rw [LinearEquiv.symm_apply_apply,A.ω_apply,oneForm_eval_smul,oneForm_eval_D _ hp]
  rfl
variable (w:α→ Ω[A⁄k]) (n:ℕ) (x:U (L.poles ι)) (a:A.Fiber ι x)
public def directHol (t:ℂ):TWords ℂ α n :=
  regularHolonomy w (.fin n) (A.lift (direct x (toU _ t)) a)
theorem directHol_nil (t):A.directHol w n x a t [] = 1 :=
  holonomy_nil ..
theorem directHol_self:A.directHol w n x a x = 1:= by
  rw [directHol,toU_coe,direct_refl,A.lift_refl,regularHolonomy_cast,regularHolonomy]
  exact holonomy_refl ..
theorem directHol_deriv {t:ℂ} (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι))
    (i:α) {l:List α} (hl:l.length < n) :
    HasDerivAt (fun u => A.directHol w n x a u (i::l))
      (A.directSection x a t (A.ω.symm (w i)) * A.directHol w n x a t l) t:= by
  have hp:= A.holAt_directSection a h
  have hq:BranchAt (A.directSection x a) (fun u => A.lift (direct x (toU _ u)) a) t :=
    A.branch_directSection a h
  have hh:= (holonomy_deriv_cons (b:= .fin n) (oneForm ι ∘ w) _ i l hl).branch hp hq
  have hd:deriv (A.z ∘ A.directSection x a) t = 1:= by
    refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).deriv
    exact ((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
      fun _ hu => A.z_directSection a hu
  rw [Function.comp_apply,A.oneForm_eval hp,hd,mul_one] at hh
  exact hh
theorem analytic_directHol {t:ℂ} (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι))
    (l:List α):AnalyticAt ℂ (fun u => A.directHol w n x a u l) t:= by
  by_cases hl:(Bound.fin n).Allows l.length
  · cases l with
    | nil => simp_rw [directHol_nil]; exact analyticAt_const
    | cons i l =>
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
      exact (A.directHol_deriv w n x a ht i hl).differentiableAt
  · simp_rw [Series.apply_long _ hl]
    exact analyticAt_const
open PowerSeries FormalHol
variable {K K':Type*} [Field K] [Field K'] {σ:k →+* K}
public def holSeries (p:A.Pt σ):TWords K⟦X⟧ α n :=
  FormalHol.frame n (fun i => A.taylor p (A.ω.symm (w i)))
theorem map_holSeries (p:A.Pt σ) (τ:K →+* K') :
    Series.map (PowerSeries.map τ) (A.holSeries w n p) = A.holSeries w n (p.map τ):= by
  unfold holSeries
  rw [map_frame]
  congr 1; ext1 i
  exact (A.taylor_map ..).symm
theorem taylor_directHol (l:List α) :
    taylorSeries x (fun u => A.directHol w n x a u l) = A.holSeries w n a.val l:= by
  let F (l):= taylorSeries x (fun u => A.directHol w n x a u l)
  let H:TWords ℂ⟦X⟧ α n:= Series.of F
  have he (l):H l = F l:= by
    by_cases h:(Bound.fin n).Allows l.length
    · exact Series.of_apply _ h
    · simp [Series.apply_long _ h,F]
  change F l = _
  suffices H = A.holSeries w n a.val by rw [←this,he]
  apply Flat.eq_frame
  · have h:segment ℝ (x:ℂ) x ⊆ U (L.poles ι):= by simp
    constructor
    · rw [he]; simp [F,directHol_nil]
    intro i l hl
    rw [he,he]
    dsimp only [F]
    have ht:= (A.taylorSeries_eq_taylor ((isOpen_U _).eventually_mem x.property |>.mono
      fun _ hz => A.z_directSection a hz) (A.analytic_directSection a h) (A.ω.symm (w i)))
    simp only [directSection_coe,direct_refl,monodromy_refl,Equiv.refl_apply] at ht
    rw [←ht,← taylorSeries_deriv,← taylorSeries_fun_mul
      (A.analytic_directSection a h _) (A.analytic_directHol w n x a h _)]
    apply taylorSeries_congr
    filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
    exact (A.directHol_deriv w n x a ht i hl).deriv
  · apply Series.ext; intro l _
    simp [he,F,directHol_self]
theorem isUnit_holSeries (p:A.Pt σ):IsUnit (A.holSeries w n p) :=
  Series.isUnit_iff.mpr (by rw [holSeries,aug_frame]; exact isUnit_one)
section
variable [Finite α] [DecidableEq α]
public def forward (t:ℂ):GL (Word α n) ℂ :=
  holMat w n (A.lift (direct x (toU _ t)) a)
theorem forward_coe (y:U (L.poles ι)) :
    A.forward w n x a y = holMat w n (A.lift (direct x y) a):= by
  rw [forward,toU_coe]
theorem forward_val (t) :
    (A.forward w n x a t).val = Series.leftMatrix (A.directHol w n x a t):= rfl
theorem forward_self:A.forward w n x a x = 1:= by
  rw [forward_coe,direct_refl,lift_refl,holMat_cast,holMat_refl]
theorem analytic_forward {t:ℂ} (h:segment ℝ (x:ℂ) t ⊆ U (L.poles ι)) (i j) :
    AnalyticAt ℂ (fun u => (A.forward w n x a u).val i j) t:= by
  simp_rw [forward_val]
  by_cases he:j.val <:+ i.val
  · obtain ⟨l,he⟩:= he
    simp_rw [Series.leftMatrix_eq_of_append _ he]
    exact A.analytic_directHol w n x a h _
  · simp_rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact analyticAt_const
public def holMatSeries (p:A.Pt σ):GL (Word α n) K⟦X⟧ :=
  ((A.isUnit_holSeries w n p).map Series.leftMatrix).unit
theorem holMatSeries_val (p:A.Pt σ) :
    (A.holMatSeries w n p).val = Series.leftMatrix (A.holSeries w n p):= rfl
theorem map_holMatSeries (p:A.Pt σ) (τ:K →+* K') :
    GeneralLinearGroup.map (PowerSeries.map τ) (A.holMatSeries w n p) =
      A.holMatSeries w n (p.map τ):= by
  apply Units.ext
  change (A.holMatSeries w n p).val.map (PowerSeries.map τ) = _
  rw [holMatSeries_val,Series.map_leftMatrix,map_holSeries,holMatSeries_val]
theorem constant_holMatSeries (p:A.Pt σ) :
    GeneralLinearGroup.map (constantCoeff (R:= K)) (A.holMatSeries w n p) = 1:= by
  apply Units.ext
  change (A.holMatSeries w n p).val.map constantCoeff = 1
  rw [holMatSeries_val,Series.map_leftMatrix,holSeries,constantCoeff_frame,map_one]
theorem taylor_forward (i j) :
    taylorSeries x (fun u => (A.forward w n x a u).val i j) =
      (A.holMatSeries w n a.val).val i j:= by
  simp_rw [forward_val,holMatSeries_val]
  by_cases he:j.val <:+ i.val
  · obtain ⟨l,he⟩:= he
    simp_rw [Series.leftMatrix_eq_of_append _ he,taylor_directHol]
  · simp [Series.leftMatrix_eq_of_non_suffix _ he]
theorem holMatSeries_inv_val (p:A.Pt σ) :
    ((A.holMatSeries w n p)⁻¹).val =
      Series.leftMatrix (Ring.inverse (A.holSeries w n p)):= by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [holMatSeries_val,← map_mul,Ring.mul_inverse_cancel _ (isUnit_holSeries ..),map_one]
open Arith
variable [WindowKit] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem holMatSeries_height (p:A.Pt σ) (i j) :
    LinearJetHeight ((A.holMatSeries w n p).val i j):= by
  rw [holMatSeries_val,holSeries]
  by_cases he:j.val <:+ i.val
  · obtain ⟨l,he⟩:= he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem
theorem holMatSeries_inv_height (p:A.Pt σ) (i j) :
    LinearJetHeight (((A.holMatSeries w n p)⁻¹).val i j):= by
  rw [holMatSeries_inv_val,holSeries]
  by_cases he:j.val <:+ i.val
  · obtain ⟨l,he⟩:= he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height_inv (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem
end
open Kernel
theorem exists_core_growth (ι:k →+* ℂ) (v:A) :
    ∃ N:ℕ,∀ R:ℝ,2 ≤ R→ ∀ p:A.Pt ι,InCore (2*R) (A.proj ι p)→ ‖p v‖ ≤ R^N:= by
  obtain ⟨C,n,hC,h⟩:= A.exists_growth_bound ι v
  obtain ⟨m,hm⟩:= pow_unbounded_of_one_lt C (by norm_num:(1:ℝ) < 2)
  refine ⟨m+2*n,fun R hR p hp => (h (2*R) (by linarith) p hp.norm_le
    (fun _ => hp.le_dist)).trans ?_⟩
  rw [pow_add,pow_mul]
  gcongr
  · exact hm.le.trans (pow_le_pow_left₀ (by norm_num) hR m)
  · nlinarith
theorem directHol_growth (ι:k →+* ℂ) (l:List α) (hl:l.length ≤ n) :
    ∃ N:ℕ,∀ R:ℝ,2 ≤ R→ ∀ x y:U (L.poles ι),Edge R x y →
      ∀ a:A.Fiber ι x,∀ t ∈ segment ℝ (x:ℂ) y,
        ‖A.directHol w n x a t l‖ ≤ R^N:= by
  induction l with
  | nil =>
    exact ⟨0,fun _ _ _ _ _ _ _ _ => by simp [directHol_nil]⟩
  | cons i l ih =>
    obtain ⟨m,hm⟩:= A.exists_core_growth ι (A.ω.symm (w i))
    obtain ⟨k,hk⟩:= ih (le_of_lt hl)
    refine ⟨m+k+3,fun R hR x y e a t ht => ?_⟩
    have hR0:0 ≤ R:= by linarith
    have c:= convex_segment (𝕜:= ℝ) (x:ℂ) y
    have hx:= left_mem_segment ℝ (x:ℂ) y
    have core (s:ℂ) (hs:s ∈ segment ℝ (x:ℂ) y) :
        InCore (2*R) (A.proj ι (A.directSection x a s)):= by
      apply e.segment_core
      change A.z _ ∈ _
      rwa [A.z_directSection a (e.segment_subset hs)]
    have ht':‖t‖ ≤ 2*R:= by
      simpa only [show (A.proj ι (A.directSection x a t):ℂ) = t from
        A.z_directSection a (e.segment_subset ht)] using (core t ht).norm_le
    have ht'':‖t - x.val‖ ≤ R^3 :=
      (norm_sub_le ..).trans (by
        have:2^2 ≤ R^2:= by gcongr
        nlinarith [e.source.norm_le])
    rw [pow_add,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht'' (by positivity))
    rw [← sub_zero (A.directHol w n x a t (i::l)),
      ← show A.directHol w n x a x (i::l) = 0 by simp [directHol_self]]
    refine c.norm_image_sub_le_of_norm_hasDerivWithin_le (f:= fun s => A.directHol w n x a s (i::l))
      (fun s hs => (A.directHol_deriv w n x a
        ((c.segment_subset hx hs).trans e.segment_subset) i hl).hasDerivWithinAt) ?_ hx ht
    intro s hs
    rw [norm_mul]
    exact mul_le_mul (hm R hR _ (core s hs)) (hk R hR x y e a s hs)
      (norm_nonneg _) (by positivity)
theorem holMat_growth [Finite α] [DecidableEq α] (ι:k →+* ℂ) :
    ∃ N:ℕ,∀ R:ℝ,2 ≤ R→ ∀ x y:U (L.poles ι),Edge R x y →
      ∀ (a:A.Fiber ι x) i j,
        ‖(holMat w n (A.lift (direct x y) a)).val i j‖ ≤ R^N:= by
  choose N h using fun l:Word α n => A.directHol_growth w n ι l.val l.2
  obtain ⟨M,hM⟩:= (Set.finite_range N).bddAbove
  refine ⟨M,fun R hR x y e a i j => ?_⟩
  rw [← forward_coe,forward_val]
  by_cases he:j.val <:+ i.val
  · obtain ⟨l,he⟩:= he
    rw [Series.leftMatrix_eq_of_append _ he]
    have hl:l.length ≤ n:= le_trans (by rw [←he,List.length_append]; omega)
      (show i.val.length ≤ n from i.2)
    exact (h ⟨l,hl⟩ R hR x y e a y (right_mem_segment ..)).trans
      (pow_le_pow_right₀ (by linarith) (hM (mem_range_self _)))
  · rw [Series.leftMatrix_eq_of_non_suffix _ he,norm_zero]
    positivity
end Cover
end OAT.Curves
end
end
end

-- Curves.Taylor.TransferChart
section
section
noncomputable section
namespace OAT.Curves.Cover
open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
namespace Transfer
variable (T:A.Transfer)
section
variable {ι:k →+* ℂ} {S:Type} [Fintype S]
public def chart {w:U (L.poles ι)} (e:S ≃ A.Fiber ι w) (x:U (L.poles ι)) :
    Coord S (A.Fiber ι x) ℂ where
  mat:= Matrix.of fun s p => T.K true p.val (e s).val
  inv:= Matrix.of fun p s => T.K false p.val (e s).val
  mat_inv:= by
    intro d
    ext i j
    rw [one_apply,mul_apply]
    simpa using T.sum_sheet true (L.eval_isUnit_coe ι x).ne_zero (e i) (e j)
  inv_mat:= by
    intro d
    ext i j
    rw [one_apply,mul_apply,← Equiv.sum_comp e.symm]
    by_cases h:i = j <;> simpa [h] using T.sum_slot false (L.eval_isUnit_coe ι w).ne_zero i j
lemma analytic_K_direct (b) (x:U (L.poles ι)) (p:A.Fiber ι x) (q:A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (A.directSection x p z) q) (x:ℂ) :=
  T.analyticAt_K (A.analytic_directSection p (by simp)) b q
lemma taylor_K_direct (b) (x:U (L.poles ι)) (p:A.Fiber ι x) (q:A.Pt ι) :
    taylorSeries x (fun z => T.K b (A.directSection x p z) q) = T.series b p.val q:= by
  rw [T.taylorSeries_K _ (A.analytic_directSection p (by simp))]
  · rw [directSection_coe,direct_refl,monodromy_refl]; rfl
  · filter_upwards [(isOpen_U _).eventually_mem x.property] with z hz
    exact A.z_directSection p hz
end
public structure Bound (ρ:k →+* qbar) (a:k) (Z:Finset qbar) (n:ℕ) (C H:ℝ):Prop where
  height (m:ℕ):affineHeight (T.coeffs ρ a Z m) ≤ H + C * m * log n
  core {ι:k →+* ℂ} {x:U (L.poles ι)} (b)
    (p:A.Fiber ι x) (q:A.Fiber ι (ι a)) {r:ℝ}
    (hr:0 ≤ r) (hx:InCore (exp r) x) :
    ‖T.K b p.val q.val‖ ≤ exp (H + C * r)
lemma Bound.chart_small {ρ a Z n C H} {T:A.Transfer} (h:T.Bound ρ a Z n C H)
    {ι:k →+* ℂ} {S:Type} [Fintype S] {w:U (L.poles ι)} (hw:(w:ℂ) = ι a)
    (e:S ≃ A.Fiber ι w) {x:U (L.poles ι)} {r:ℝ}
    (hr:0 ≤ r) (hx:InCore (exp r) x) :
    (T.chart e x).Small (H + C * r) :=
  let q (s):A.Fiber ι (ι a):= ⟨(e s).val,(e s).property.trans hw⟩
  ⟨fun s p => h.core true p (q s) hr hx,fun p s => h.core false p (q s) hr hx⟩
end Transfer
lemma HasTransfer.eventually_bound [NumberField k] {Q:Prop} (h:HasTransfer Q)
    (L:Line k) (ρ:k →+* qbar) (a:k) (ha:L.d.eval a ≠ 0)
    (Z:Finset qbar) (d:ℕ) :
    ∀ᶠ C:ℕ in atTop,∀ {n:ℕ},1 ≤ n →
      ∀ {A B:Cover L},A.SplitBy B→ B.Regular→ A.deg + B.deg + 2 ≤ n^d →
        ∃ (T:A.Transfer) (H:ℝ),1 ≤ H ∧ (Q→ H ≤ (n:ℝ)^C) ∧ T.Bound ρ a Z n C H:= by
  obtain ⟨c,_,h'⟩:= h L ρ a ha Z
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (d * c)]
    with C hc hd n hn A B hs hr hg
  obtain ⟨H,hH,hQ,T,ht⟩:= h' hs hr
  have hn':(1:ℝ) ≤ n:= by exact_mod_cast hn
  have hg':(A.deg:ℝ) + B.deg + 2 ≤ (n:ℝ)^d:= by exact_mod_cast hg
  refine ⟨T,H,hH,fun q => (hQ q).trans ?_,⟨fun m => (ht.height m).trans ?_,?_⟩⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn' hd)
    rw [pow_mul]; gcongr
  · apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hg')
      (by positivity)) ?_
    rw [Real.log_pow,← mul_assoc,mul_comm _ (d:ℝ),← mul_assoc]
    have:= Real.log_nonneg hn'
    gcongr
    exact_mod_cast hd
  · intro ι x b p q r hr hx
    refine (ht.arch _ _ _ q hr ?_ ?_).trans ?_
    · rw [p.property]; exact hx.norm_le
    · intro z hz
      rw [p.property,← dist_eq_norm,Real.exp_neg,← one_div]
      exact hx.le_dist hz
    · gcongr
end OAT.Curves.Cover
end
end
end

-- Arc.Route
section
section
noncomputable section
namespace OAT.Arc
open Curves Matrix KaehlerDifferential
variable {k α V:Type} [Field k] {L:Line k} {A:Cover L} {n:ℕ}
public def revLen (w:Word α n):ℕ:= n - w.val.length
public structure Family (A:Cover L) (α V:Type) where
  H:Type
  [field:Field H]
  f:k →+* H
  σ:V→ (H →+* ℂ)
  ι:V→ (k →+* ℂ)
  restrict (v) (e:k):σ v (f e) = ι v e
  dense:DenseRange (fun e v => σ v e)
  ω:α→ Ω[A⁄k]
  basis:IsFormBasis ω
  b:∀ v,PathBasis (A.Pt (ι v)) α
  a:Sol (RingHom.id k) A
public noncomputable instance _inst_973b_field_1:{k:Type}→ [inst:Field.{0} k]→ {L:OAT.Curves.Line k}→ {A:OAT.Curves.Cover L}→ {α V:Type}→ (self:OAT.Arc.Family A α V)→ Field.{0} self.H:= @_root_.OAT.Arc.Family.field
namespace Family
variable (F:Family A α V) [Finite α] [DecidableEq α]
public def p (n:ℕ) (v:V) (z:Sol (RingHom.id k) A) :=
  (F.b v).compGL F.ω n (F.a.extend (F.ι v)) (z.extend _)
public def transport (n:ℕ) (v:V) {x y:A.Pt (F.ι v)} (q:πpath x y) :=
  (F.b v).transportGL ℤ n (F.b v) (F.a.extend (F.ι v)) q
public def o (n:ℕ) (v v':V) (τ:GQ) (z:Sol (RingHom.id k) A) (m:ℕ) [NeZero m] :=
  GeneralLinearGroup.map (ZHat.mod m)
    ((F.b v).galMatrix n (F.b v') (F.a.extend (F.ι v)) (z.extend _)
      (F.a.extend (F.ι v')) (z.extend _) (liftGQ τ))
public structure Reads (v v':V) (τ:GQ) (z:Sol (RingHom.id k) A)
    (e:Endpoint (Word α n)):Prop where
  period:e.period τ = F.p n v' z
  orient (m:ℕ) [NeZero m]:e.orient τ m = F.o n v v' τ z m
public structure Route (t:Transition (Word α n)) where
  x:Sol (RingHom.id k) A
  y:Sol (RingHom.id k) A
  γ:∀ v,πpath (x.extend (F.ι v)) (y.extend _)
  r:F.H →+* qbar
  mem (e):(r e:ℂ) ∈ t.K
  delta:t.delta = r (F.f (A.z x)) - r (F.f (A.z y))
  grade:t.grade = revLen
  low:GQ→ V
  commute {τ}:t.valid τ→ ∀ e,emb τ (r e) = F.σ (low τ) e
  high:V
  valid (g:GK t.K):t.valid g
  low_gk (g:GK t.K):low g = high
  src {τ}:t.valid τ→ F.Reads high (low τ) τ x t.src
  dst {τ}:t.valid τ→ F.Reads high (low τ) τ y t.dst
  target:t.target = F.transport n high (γ high)
  moves {τ}:t.valid τ →
    ∀ q:πpath (x.extend (F.ι (low τ))) (y.extend _),
      F.transport n (low τ) q ∈ t.moves τ
variable {F} {t:Transition (Word α n)} (R:F.Route t)
namespace Route
public def ρ:k →+* qbar:= R.r.comp F.f
theorem ρ_mem (e):(R.ρ e:ℂ) ∈ t.K:= R.mem _
@[simp] theorem low_one:R.low 1 = R.high:= R.low_gk 1
theorem commute_low {τ} (h:t.valid τ) (e:k) :
    emb τ (R.ρ e) = F.ι (R.low τ) e :=
  (R.commute h _).trans (F.restrict ..)
theorem commute_high (e:k):(R.ρ e:ℂ) = F.ι R.high e:= by
  rw [← R.low_one]
  exact R.commute_low (R.valid 1) e
include R in
theorem finite_periods [Finite V] :
    {g | ∃ τ,t.valid τ ∧ (g = t.src.period τ ∨ g = t.dst.period τ)}.Finite:= by
  apply ((Set.finite_range (fun v => F.p n v R.x)).union
    (Set.finite_range (fun v => F.p n v R.y))).subset
  rintro _ ⟨τ,h,rfl | rfl⟩
  · exact .inl ⟨_,(R.src h).period.symm⟩
  · exact .inr ⟨_,(R.dst h).period.symm⟩
end Route
end Family
end OAT.Arc
end
end
end

-- Curves.Paths.Sheets
section
section
noncomputable section
namespace OAT.Curves
open Series Matrix Function
variable {k:Type} [Field k] {L:Line k}
namespace Cover
public structure FrameSheet (A:Cover L) (a:Sol (RingHom.id k) A) (α:Type)
    [Finite α] [DecidableEq α] (n m:ℕ) [NeZero m] where
  E:Cover L
  proj:A →ₐ[L.R] E
  tag {ι:k →+* ℂ} (b:PathBasis (A.Pt ι) α) (u:E.Pt ι):GL (Word α n) (ZMod m)
  bijective {ι:k →+* ℂ} (b:PathBasis (A.Pt ι) α) :
    Bijective fun u => (pull proj u,tag b u)
  tag_tr {ι:k →+* ℂ} (b:PathBasis (A.Pt ι) α) {u v:E.Pt ι} (p:ProPath u v) :
    tag b v = labelGL (b.proLabel (ZMod m) n (p.map (pullC proj ι))) * tag b u
  tag_conj {ι ι':k →+* ℂ} (b:PathBasis (A.Pt ι) α) (b':PathBasis (A.Pt ι') α)
      {σ:Gal(ℂ/ℚ)} {u:E.Pt ι} {u':E.Pt ι'} (h:Sol.Conj σ u u') :
    tag b' u' = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (pull proj u) (a.extend ι') (pull proj u') σ) * tag b u
  split:∃ T:Cover L,T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ A.deg.factorial * m ^ (Nat.card (Word α n) ^ 2 * A.deg)
public class FrameSheets:Prop where
  nonempty {k:Type} [Field k] [NumberField k] {L:Line k} {A:Cover L} {α:Type}
    [Finite α] [DecidableEq α] {ι:k →+* ℂ} (b:PathBasis (A.Pt ι) α)
    (a:Sol (RingHom.id k) A) (n m:ℕ) [NeZero m] :
    Nonempty (A.FrameSheet a α n m)
namespace FrameSheet
variable {A:Cover L} {a:Sol (RingHom.id k) A} {α:Type}
  [Finite α] [DecidableEq α] {n m:ℕ} [NeZero m]
variable (s:A.FrameSheet a α n m)
  {ι:k →+* ℂ} (b b':PathBasis (A.Pt ι) α)
public def label (z:ℂ) :
    s.E.Fiber ι z ≃ A.Fiber ι z × GL (Word α n) (ZMod m) :=
  Equiv.ofBijective (fun u => (pullFiber s.proj u,s.tag b u.val)) (by
    constructor
    · intro u v h
      exact Subtype.ext ((s.bijective b).1 (congrArg (fun t => (t.1.val,t.2)) h))
    · rintro ⟨x,g⟩
      obtain ⟨u,h⟩:= (s.bijective b).2 (x.val,g)
      have hx:pull s.proj u = x.val:= congrArg Prod.fst h
      have hz:s.E.z u = z:= by rw [← z_pull s.proj,hx,x.property]
      have hg:s.tag b u = g:= congrArg Prod.snd h
      exact ⟨⟨u,hz⟩,Prod.ext (Subtype.ext hx) hg⟩)
@[simp] theorem label_apply (z) (u:s.E.Fiber ι z) :
    s.label b z u = (pullFiber s.proj u,s.tag b u.val):= rfl
@[simp] theorem pullFiber_label_symm (z) (xg) :
    pullFiber s.proj ((s.label b z).symm xg) = xg.1 :=
  congrArg Prod.fst ((s.label b z).apply_symm_apply xg)
@[simp] theorem tag_label_symm (z) (xg) :
    s.tag b ((s.label b z).symm xg).val = xg.2 :=
  congrArg Prod.snd ((s.label b z).apply_symm_apply xg)
include b in
theorem deg_eq :
    s.E.deg = A.deg * Nat.card (GL (Word α n) (ZMod m)):= by
  have hz:= (A.eval_isUnit (a.extend ι)).ne_zero
  have h:= Nat.card_congr (s.label b (A.z (a.extend ι)))
  rw [Nat.card_prod,Nat.card_eq_fintype_card,s.E.card_fiber hz,
    Nat.card_eq_fintype_card,A.card_fiber hz] at h
  exact h
theorem tag_proMonodromy {x y:U (L.poles ι)} (p:ProPath x y) (u:s.E.Fiber ι x) :
    s.tag b (s.E.proMonodromy p u).val =
      labelGL (b.proLabel (ZMod m) n (A.proLift p (pullFiber s.proj u))) * s.tag b u.val:= by
  rw [s.tag_tr b (s.E.proLift p u),proLift_pull]
  congr 2
  exact Subtype.ext (b.proBetti_cast ..).symm
theorem tag_change [ProGalois] (u:s.E.Pt ι) :
    s.tag b' u =
      b.transportGL (ZMod m) n b' (a.extend ι) (.refl (pull s.proj u)) * s.tag b u:= by
  have h:= s.tag_conj b b' (.one u)
  rwa [PathBasis.galMatrix_change,PathBasis.map_transportGL] at h
theorem tag_monodromy_same {x y:U (L.poles ι)} (p:πpath x y) (u:s.E.Fiber ι x) :
    s.tag b (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val:= by
  rw [← proMonodromy_of,tag_proMonodromy,proLift_of,PathBasis.transportGL_same_eq]
  congr 2
  apply Subtype.ext
  simp
theorem tag_monodromy [ProGalois]
    {x y:U (L.poles ι)} (p:πpath x y) (u:s.E.Fiber ι x) :
    s.tag b' (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b' (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val:= by
  rw [tag_monodromy_same,s.tag_change b b',← mul_assoc]
  erw [PathBasis.transportGL_mul,Path.Homotopic.Quotient.refl_trans]
  rfl
end FrameSheet
end Cover
public abbrev Cover.asFinEt (E:Cover L):FinEt k L.R where
  carrier:= E
namespace Cover
variable (E:Cover L)
section
variable {M:Type} [CommRing M] {ι:k →+* M}
public def fiberOfSolEq (x:Sol ι L.R) (z:M) (e:x L.t = z) :
    Sol x.toRingHom E ≃ E.Fiber ι z :=
  (Sol.restrictFiberEquiv E x).symm.trans <| Equiv.subtypeEquiv (.refl _) <|
    fun _ => ⟨fun h => (congrArg (fun v:Sol ι L.R => v L.t) h).trans e,
      fun h => L.sol_ext (h.trans e.symm)⟩
public def fiberOfSol (x:Sol ι L.R) :
    Sol x.toRingHom E ≃ E.Fiber ι (x L.t) :=
  E.fiberOfSolEq x (x L.t) rfl
@[simp] theorem fiberOfSolEq_apply (x:Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e u).val a = u a:= rfl
@[simp] theorem fiberOfSolEq_symm_apply (x:Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e).symm u a = u.val a:= rfl
@[simp] theorem fiberOfSol_apply (x:Sol ι L.R) (u a) :
    (E.fiberOfSol x u).val a = u a:= rfl
@[simp] theorem fiberOfSol_symm_apply (x:Sol ι L.R) (u a) :
    (E.fiberOfSol x).symm u a = u.val a:= rfl
end
variable {ι:k →+* ℂ} {x y:Sol ι L.R} {z w:U (L.poles ι)}
theorem fiberOfSolEq_tr (hx:x L.t = z) (hy:y L.t = w)
    (p:ProPath x y) (q:ProPath z w)
    (h:q = (p.map (L.solEquiv ι:C(Sol ι L.R,U (L.poles ι)))).cast
      (Subtype.ext hx.symm) (Subtype.ext hy.symm))
    (u:E.asFinEt.Fiber x) :
    E.fiberOfSolEq y w hy (E.asFinEt.tr p u) =
      E.proMonodromy q (E.fiberOfSolEq x z hx u):= by
  obtain ⟨r,hr⟩:= (E.asFinEt.tr_eq_iff p u _).mp rfl
  refine (E.proMonodromy_eq q _ _ r ?_).symm
  erw [ProPath.map_comp r (E.asFinEt.proj ι) (L.solEquiv ι:C(Sol ι L.R,U (L.poles ι))),
    hr,ProPath.map_cast,h,ProPath.cast_cast]
  rfl
theorem fiberOfSol_tr (p:ProPath x y) (u:E.asFinEt.Fiber x) :
    E.fiberOfSol y (E.asFinEt.tr p u) =
      E.proMonodromy (p.map (L.solEquiv ι:C(Sol ι L.R,U (L.poles ι)))) (E.fiberOfSol x u) :=
  E.fiberOfSolEq_tr (z:= L.solEquiv ι x) (w:= L.solEquiv ι y) rfl rfl p _ rfl u
theorem card_asFinEt_fiber (x:Sol ι L.R) :
    Nat.card (E.asFinEt.Fiber x) = E.deg:= by
  exact (Nat.card_congr (E.fiberOfSol x)).trans (by
    rw [Nat.card_eq_fintype_card,E.card_fiber (L.eval_isUnit x).ne_zero])
end Cover
namespace Line
public structure PathSheet (L:Line k) (a:Sol (RingHom.id k) L.R) (α:Type)
    [Finite α] [DecidableEq α] (n m:ℕ) [NeZero m] where
  E:Cover L
  label {ι:k →+* ℂ} (b:PathBasis (Sol ι L.R) α) (x:Sol ι L.R) :
    E.asFinEt.Fiber x ≃ magnusImage (ZMod m) α n
  label_tr {ι:k →+* ℂ} (b:PathBasis (Sol ι L.R) α) {x y:Sol ι L.R}
      (p:ProPath x y) (u:E.asFinEt.Fiber x) :
    label b y (E.asFinEt.tr p u) = b.proLabel (ZMod m) n p * label b x u
  label_conj {ι ι':k →+* ℂ} (b:PathBasis (Sol ι L.R) α)
      (b':PathBasis (Sol ι' L.R) α)
      {x:Sol ι L.R} {x':Sol ι' L.R} {σ:Gal(ℂ/ℚ)}
      {u:E.asFinEt.Fiber x} {u':E.asFinEt.Fiber x'} (h:Sol.Conj σ u u') :
    (label b' x' u').val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') x' σ)).val *ᵥ (label b x u).val.coeff
  regular {K:Type} [Field K] [IsAlgClosed K] (ι:k →+* K):(E.map ι).Regular
  split:∃ T:Cover L,T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ m ^ (Nat.card (Word α n) ^ 2)
public class PathSheets:Prop where
  nonempty {k:Type} [Field k] [NumberField k] {L:Line k} {α:Type}
    [Finite α] [DecidableEq α] {ι:k →+* ℂ} (b:PathBasis (Sol ι L.R) α)
    (a:Sol (RingHom.id k) L.R) (n m:ℕ) [NeZero m] :
    Nonempty (L.PathSheet a α n m)
namespace PathSheet
variable {a:Sol (RingHom.id k) L.R} {α:Type} [Finite α] [DecidableEq α]
  {n m:ℕ} [NeZero m] (s:L.PathSheet a α n m)
  {ι:k →+* ℂ} (b:PathBasis (Sol ι L.R) α) {x y:Sol ι L.R}
include b
theorem deg_eq :
    s.E.deg = Nat.card (magnusImage (ZMod m) α n) :=
  (s.E.card_asFinEt_fiber (a.extend ι)).symm.trans (Nat.card_congr (s.label b _))
theorem deg_dvd:s.E.deg ∣ m ^ Nat.card (Word α n):= by
  rw [s.deg_eq b]
  simpa only [Nat.card_eq_fintype_card,ZMod.card] using
    card_magnusImage_dvd (R:= ZMod m) (α:= α) (n:= n)
theorem exists_tr (u:s.E.asFinEt.Fiber x) (v:s.E.asFinEt.Fiber y) :
    ∃ p,s.E.asFinEt.tr p u = v:= by
  obtain ⟨p,hp⟩:= b.proLabel_surjective (x:= x) (y:= y)
    (s.label b y v * (s.label b x u)⁻¹)
  exact ⟨p,(s.label b y).injective (by rw [s.label_tr,hp]; simp)⟩
theorem tr_eq_tr_iff (p q:ProPath x y) (u:s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = s.E.asFinEt.tr q u ↔
      b.proBetti (ZMod m) n p = b.proBetti (ZMod m) n q:= by
  rw [← (s.label b y).injective.eq_iff,s.label_tr,s.label_tr,mul_left_inj]
  exact Subtype.val_injective.eq_iff.symm
theorem tr_eq_self_iff (p:ProPath x x) (u:s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = u ↔ b.proBetti (ZMod m) n p = 1:= by
  simpa using s.tr_eq_tr_iff b p (.refl _) u
end PathSheet
end Line
end OAT.Curves
end
end
end

-- Curves.Paths.ArithmeticBridge
section
section
noncomputable section
namespace OAT.Curves.ArithmeticBridge
open Set Function Topology
open scoped TensorProduct
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
section Descent
variable [Algebra k ℂ]
private def twist (σ:Gal(ℂ/k)):ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)
private lemma twist_mul (σ τ:Gal(ℂ/k)) (z:ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z:= by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add,map_add,map_add,h,g]
  | tmul => simp [twist]
private lemma twist_one (z:ℂ ⊗[k] A):twist 1 z = z:= by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add,h,g]
  | tmul => simp [twist]
private lemma descend (z:ℂ ⊗[k] A) (h:∀ σ,twist σ z = z) :
    ∃ a:A,(1:ℂ) ⊗ₜ[k] a = z:= by
  have:= (algebraMap k ℂ).charZero
  let b:= Module.Free.chooseBasis k A
  let d:= b.baseChange ℂ
  have hb (i) (σ:Gal(ℂ/k)) (w:ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i:= by
    induction w with
    | zero => simp
    | add _ _ e g => simp only [map_add,Finsupp.add_apply,e,g]
    | tmul => simp [d,twist]; rw [Algebra.smul_def,map_mul,AlgEquiv.commutes,Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight:A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r,e⟩:= IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb,h]))
  rw [← e,algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i,?_⟩
  simp
private def satIdeal (e:ℂ ⊗[k] A):Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)
private lemma saturated [Algebra.FiniteType k A] (e:ℂ ⊗[k] A) (he:IsIdempotentElem e) :
    ∃ a:A,IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e:= by
  have mem (σ):twist σ e ∈ satIdeal e:= Ideal.subset_span ⟨_,rfl⟩
  have h:satIdeal e ≤ satIdeal e * satIdeal e:= by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have:= Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r,hr,g⟩:= Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ):twist σ r ∈ satIdeal e:= by
    have:satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e):= by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ,rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a,rfl⟩:= descend r (fun σ => by
    have:= congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul,twist_mul,mul_inv_cancel,twist_one,mul_comm,g _ (t σ)] at this)
  refine ⟨a,?_,hr,g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr
end Descent
variable {ι:k →+* ℂ}
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y:Sol ι A)
    (h:∀ a,IsIdempotentElem a→ x a = y a) :
    ∃ (σ:Gal(ℂ/ℚ)) (z:Sol ι A),Sol.Conj σ x z ∧ Joined z y:= by
  let:= ι.toAlgebra
  let f:Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A:= Sol.tensorHomeomorph
  have tm (w) (c:ℂ) (a:A):f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e,he,cut⟩:= CurveComponents.cut (f.symm y)
  obtain ⟨a,ha,ma,g⟩:= saturated e he
  have h₁:f.symm y e ≠ 0:= (cut _).mpr (.refl _)
  have h₂:f.symm x (1 ⊗ₜ a) ≠ 0:= by
    rw [tm,h a ha,← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul,g]; exact h₁)
  obtain ⟨τ,hτ⟩:∃ τ:Gal(ℂ/k),f.symm x (twist τ e) ≠ 0:= by
    by_contra! k
    have:satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ,rfl⟩; exact k τ)
    exact h₂ (this ma)
  have:= ι.charZero
  let σ:Gal(ℂ/ℚ):= τ.symm.restrictScalars ℚ
  let z:= Sol.conj σ (fun a => τ.symm.commutes a:∀ a,σ (ι a) = ι a) x
  have tw (b):f.symm x (twist τ b) = τ (f.symm z b):= by
    induction b with
    | zero => simp
    | add _ _ h g => simp only [map_add,h,g]
    | tmul c d =>
      have:τ (z d) = x d:= τ.apply_symm_apply _
      simp [twist,tm,this]
  rw [tw,map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ,z,fun _ => rfl,?_⟩
  have j:Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j
variable (x:Sol ι A)
public structure Actions (G:Type*) [TopologicalSpace G] where
  act (B:FinEt k A):G→ Equiv.Perm (B.Fiber x)
  lc (B) (u):IsLocallyConstant (fun g => act B g u)
  natural {B D} (f:D.carrier →ₐ[A] B.carrier) (g:G) (u:B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f
namespace Actions
variable {x} {G H:Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r:Actions x G)
set_option maxHeartbeats 800000 in
lemma preserves_idempotent (B:FinEt k A) (g:G) (u:B.Fiber x)
    (a:B) (ha:IsIdempotentElem a) :
    u a = r.act B g u a:= by
  have nz (a:B) (ha:IsIdempotentElem a) (h:u a ≠ 0) :
      r.act B g u a ≠ 0:= by
    have hu:IsUnit (u.toRingHom a):= isUnit_iff_ne_zero.mpr h
    let D:FinEt k A :=
      { carrier:= Localization.Away a
        etale:= Algebra.Etale.comp A B _
        finite:= .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i:B →ₐ[A] D:= IsScalarTower.toAlgHom ..
    let v:D.Fiber x:= ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    rw [show u = v.comp i from Sol.ext fun b => (IsLocalization.Away.lift_eq a hu b).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n:= nz _ ha.one_sub (by simp [h])
    rw [map_sub,map_one,sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm
public def Complete:Prop :=
  ∀ (B:FinEt k A) (u v:B.Fiber x),
    (∀ a,IsIdempotentElem a→ u a = v a)→ ∃ g:G,r.act B g u = v
lemma exists_match [CompactSpace G] (c:r.Complete)
    (s:Actions x H) (h:H):∃ g:G,∀ B,r.act B g = s.act B h:= by
  let I:= (B:FinEt k A) × B.Fiber x
  have:Nonempty I:= ⟨FinEt.trivial k A,x.toRingHom,fun _ => rfl⟩
  let t (i:I):= {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i:(t i).Nonempty:= c _ _ _ (s.preserves_idempotent _ h _)
  have cl i:IsClosed (t i):= ((r.lc _ _).isClopen_fiber _).isClosed
  have d:Directed (· ⊇ ·) t:= by
    have sub {B D:FinEt k A} (f:D →ₐ[A] B) (u:B.Fiber x) (v:D.Fiber x)
        (e:u.comp f = v):t ⟨B,u⟩ ⊆ t ⟨D,v⟩:= by
      intro g (m:r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e,r.natural,s.natural,m]
    rintro ⟨B,u⟩ ⟨D,v⟩
    exact ⟨⟨B.tensor D,u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g,hg⟩:= IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g,fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B,u⟩⟩
end Actions
section Et
public abbrev point:= OverPoint.ofRing x.toRingHom
public abbrev Γ:= EtPath (point x) (point x)
public def cmp (B:FinEt k A):Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)
variable [ConnectedSpace (PrimeSpectrum A)]
open Site.FPath
public def perm (B:FinEt k A):Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)
lemma lc_perm (B:FinEt k A):IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))
public def et:Actions x (Γ x) where
  act B:= perm x B
  lc B u:= (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u:= congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)
lemma et_complete:(et x).Complete:= by
  intro B u v h
  let P w:= ∃ g,perm x B g u = w
  have inv (g) (w):P w→ P (perm x B g w):= by
    rintro ⟨k,rfl⟩
    exact ⟨g*k,by rw [map_mul]; rfl⟩
  have iff (g) (w):P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a,inv g w⟩
  obtain ⟨a,ha,d⟩:= EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w):P w ↔ w a = 1:= by
    have e:= d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl,Equiv.refl_apply,Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k,← h a ha,← k]
  exact ⟨1,by simp⟩
lemma full (B D:FinEt k A) (f:B.Fiber x→ D.Fiber x)
    (hf:∀ g u,perm x D g (f u) = f (perm x B g u)) :
    ∃ φ:D →ₐ[A] B,∀ u:B.Fiber x,u.comp φ = f u:= by
  obtain ⟨φ,h⟩:= EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ,fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩
lemma realize {I:Type} [Finite I] (r:Γ x →* Equiv.Perm I) (hc:IsLocallyConstant r) :
    ∃ (B:FinEt k A) (e:B.Fiber x ≃ I),∀ g u,e (perm x B g u) = r g (e u):= by
  obtain ⟨E,_,_,_,_,e,h⟩:= EtSite.realize (x:=point x) r hc
  let:Algebra k E:= Algebra.compHom E (algebraMap k A)
  let:IsScalarTower k A E:= IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B:= FinEt.of k A E
  refine ⟨B,(e.trans (cmp x B)).symm,fun g u => ?_⟩
  change e.symm (g.trSol _) = r g (e.symm ((cmp x B).symm u))
  erw [Equiv.symm_apply_eq,← h,Equiv.apply_symm_apply]
end Et
section Pairs
public structure Pair where
  σ:Gal(ℂ/ℚ)
  fix:Sol.Conj σ x x
  p:ProPath x x
namespace Pair
variable {x}
public def key (g:Pair x):GQ × ProPath x x:= (galRes g.σ,g.p)
public instance:TopologicalSpace (Pair x):= .induced key inferInstance
lemma inducing:IsInducing (key (x:=x)):= ⟨rfl⟩
lemma continuous_p:Continuous (p (x:=x)):= inducing.continuous.snd
lemma continuous_σ:Continuous (galRes ∘ σ (x:=x)):= inducing.continuous.fst
lemma compact (hx:x.Algebraic):CompactSpace (Pair x):= by
  let q (a:A):qbar:= ⟨x a,hx a⟩
  have e:range (key (x:=x)) = ⋂ a,{z | z.1 (q a) = q a}:= by
    ext ⟨s,p⟩
    obtain ⟨σ,rfl⟩:= galRes_surjective s
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · rintro ⟨g,m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ,fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)),p⟩,rfl⟩
  constructor
  rw [inducing.isCompact_iff,image_univ,e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc:IsLocallyConstant (fun s:GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)
public def move (g:Pair x) (B:FinEt k A):Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)
public def family (hx:x.Algebraic):Actions x (Pair x) where
  act B g:= g.move B
  lc B u:= by
    have c:= (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j:∀ᶠ g' in 𝓝 g,Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u:= FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)
lemma complete [SmoothCurve k A] [CurveComponents]
    (a:Sol (RingHom.id k) A) (hx:(a.extend ι).Algebraic):(family hx).Complete:= by
  intro B u v h
  obtain ⟨σ,z,c,j⟩:= conjugate_joined (B.point u) (B.point v) h
  have ha:= a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p,hp⟩:= (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ,ha,p⟩,hp⟩
lemma sigma_eq (g h:Pair x) (e:∀ B,g.move B = h.move B):galRes g.σ = galRes h.σ:= by
  have:= ι.charZero
  let:= ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes,coe_galRes]
  have hz:IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L:= IntermediateField.adjoin k ({(z:ℂ)}:Set ℂ)
  have:Module.Finite k L:= IntermediateField.adjoin.finiteDimensional hz
  have:Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B:FinEt k A:= { carrier:= A ⊗[k] L }
  let w:Sol ι (A ⊗[k] L):= x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u:B.Fiber x:= ⟨w.toRingHom,fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z':L:= ⟨_,IntermediateField.subset_adjoin k _ rfl⟩
  let r:L →ₐ[k] B:= Algebra.TensorProduct.includeRight
  let f:Sol ι B→ Sol ι L:= fun s => s.comp r
  have fc:Continuous f:= (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have:Finite (Sol ι L):= Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d:Pair x):d.move B u (r z') = d.σ z:= by
    have j:Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p,rfl⟩
    have eq:= (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0,(j.somePath.map fc).source⟩ ⟨1,(j.somePath.map fc).target⟩
    have:w (r z') = z:= by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl,Sol.tensorLift_tmul,map_one,one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv,← mv,e]
variable [ProGalois] [SmoothCurve k A]
lemma p_eq (hx:x.Algebraic) (g h:Pair x) (e:∀ B,g.move B = h.move B):g.p = h.p:= by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u,rfl⟩:= (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e,(show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl
public def mul (g h:Pair x):Pair x :=
  ⟨g.σ*h.σ,h.fix.trans g.fix,(ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩
lemma move_mul (g h:Pair x) (B):(g.mul h).move B = g.move B * h.move B:= by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans,(ProPath.galRel ..).tr_conj]
end Pair
variable [ConnectedSpace (PrimeSpectrum A)] {x}
public def Match (g:Pair x) (γ:Γ x):Prop:= ∀ B,g.move B = perm x B γ
lemma Pair.exists_match (hx:x.Algebraic) (g:Pair x):∃ γ,Match g γ:= by
  obtain ⟨γ,e⟩:= (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ,fun B => (e B).symm⟩
variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a:Sol (RingHom.id k) A)
lemma exists_match (γ:Γ (a.extend ι)):∃ g,Match g γ:= by
  have hx:= a.algebraic_extend ι
  have:= Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ
variable [ProGalois]
lemma descend_pair {H:Type} [Group H]
    (f:Pair (a.extend ι)→ H) (c:IsLocallyConstant f)
    (mul:∀ g h,f (g.mul h) = f g * f h)
    (ext:∀ g h,galRes g.σ = galRes h.σ→ g.p = h.p→ f g = f h) :
    ∃ r:Γ (a.extend ι) →* H,IsLocallyConstant r ∧ ∀ g γ,Match g γ→ f g = r γ:= by
  have hx:= a.algebraic_extend ι
  have:= Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m:Match g γ):f g = f (p γ) :=
    have e B:= (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_,?_,eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul,eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul,hp γ B,hp δ B,map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl:IsClosed {z:Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2}:= by
      simp only [Match,Equiv.ext_iff,ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff,← preimage_compl]
    have e:(f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ,γ),⟨hp γ,h⟩,rfl⟩) (by
        rintro _ ⟨⟨g,γ⟩,⟨m,n⟩,rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k:IsClosed (f ⁻¹' sᶜ):= (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
end Pairs
lemma perm_as_tr [CurveComponents] [IsAlgClosed k] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] (γ:Γ x) :
    ∃ p:ProPath x x,∀ B,perm x B γ = B.tr p:= by
  obtain ⟨p,h⟩:= ProPath.exists_tr_of_natural (x:=x) (y:=x)
    (fun B => perm x B γ) (fun _ _ f u => (et x).natural f γ u)
  exact ⟨p,fun B => Equiv.ext (fun u => (h B u).symm)⟩
end OAT.Curves.ArithmeticBridge
end
end
end

-- Exponential.Transport.LoopDress
section
section
noncomputable section
namespace OAT.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker
variable {α β γ Y:Type*} {m n k:ℕ} {R R':Type*}
public abbrev Wire (α Y:Type*) (m:ℕ):= (α × Y) × Fin m
public def swap:Wire α Y m ≃ (α × Fin m) × Y where
  toFun i:= ((i.1.1,i.2),i.1.2)
  invFun i:= ((i.1.1,i.2),i.1.2)
section
variable [CommRing R]
public def acts (α:Type*) [DecidableEq α] (m:ℕ) (C:Matrix Y Y R) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  (1 ⊗ₖ C) ⊗ₖ 1
section
variable [DecidableEq α]
lemma acts_swap (C:Matrix Y Y R) :
    acts α m C = ((1:Matrix (α × Fin m) (α × Fin m) R) ⊗ₖ C).submatrix swap swap:= by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h:i = j <;> by_cases g:k = l <;>
    simp [acts,swap,h,g]
lemma acts_mul [Fintype α] [Fintype Y] (C D:Matrix Y Y R) :
    acts α m (C * D) = acts α m C * acts α m D:= by
  unfold acts
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp
lemma acts_one [DecidableEq Y] :
    acts α m (1:Matrix Y Y R) = 1:= by
  simp [acts]
lemma map_acts [CommRing R'] (φ:R →+* R') (C:Matrix Y Y R) :
    (acts α m C).map φ = acts α m (C.map φ):= by
  simp [acts,map_kronecker]
end
open scoped PowerSeries
public def widen (Y:Type*) [DecidableEq Y]
    (S:Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y m) (Wire α Y n) R :=
  (S ⊗ₖ (1:Matrix Y Y R)).submatrix swap swap
section
variable [DecidableEq Y]
lemma widen_sub (S S':Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S-S') = widen Y S - widen Y S':= by
  unfold widen
  rw [sub_kronecker]
  rfl
lemma widen_mul [Fintype β] [Fintype Y]
    (S:Matrix (γ × Fin k) (β × Fin m) R) (T:Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S * T) = widen Y S * widen Y T:= by
  unfold widen
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,one_mul]
lemma widen_kron (P:Matrix β α R) (T:Matrix (Fin m) (Fin n) R) :
    widen Y (P ⊗ₖ T) = (P ⊗ₖ (1:Matrix Y Y R)) ⊗ₖ T:= by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  exact mul_right_comm ..
lemma widen_jet (A:Matrix β α R⟦X⟧) :
    widen Y (jetMat m A) = jetMat m (A ⊗ₖ (1:Matrix Y Y R⟦X⟧)):= by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h:i' = j' <;>
    simp [widen,swap,jetMat_apply',h]
lemma map_widen [CommRing R'] (φ:R →+* R')
    (S:Matrix (β × Fin m) (α × Fin n) R) :
    (widen Y S).map φ = widen Y (S.map φ):= by
  simp [widen,← Matrix.submatrix_map,map_kronecker]
lemma acts_widen [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] [Fintype Y]
    (S:Matrix (β × Fin m) (α × Fin n) R) (C:Matrix Y Y R) :
    acts β m C * widen Y S = widen Y S * acts α n C:= by
  rw [acts_swap,acts_swap,widen,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp
end
public def band (α:Type*) [DecidableEq α] (m:ℕ) (H:Matrix Y Y R⟦X⟧) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  jetMat m ((1:Matrix α α _) ⊗ₖ H)
section
variable [DecidableEq α]
lemma map_band [CommRing R'] (φ:R →+* R') (H:Matrix Y Y R⟦X⟧) :
    (band α m H).map φ = band α m (H.map (PowerSeries.map φ)):= by
  simp [band,← jetMat_map,map_kronecker]
lemma band_const (C:Matrix Y Y R) :
    band α m (C.map PowerSeries.C) = acts α m C:= by
  rw [acts,← jetMat_C]
  simp [band,map_kronecker]
lemma band_mul [Fintype α] [Fintype Y] (H K:Matrix Y Y R⟦X⟧) :
    band α m (H * K) = band α m H * band α m K:= by
  simp [band,← jetMat_mul,← Matrix.mul_kronecker_mul]
end
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq Y]
omit [Fintype α] in
lemma band_mul_jet [DecidableEq β]
    (J:Matrix β α R⟦X⟧) (H:Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (jetMat m J) = jetMat m (J ⊗ₖ H):= by
  simp [band,widen_jet,← jetMat_mul,← Matrix.mul_kronecker_mul]
omit [Fintype β] in
lemma jet_mul_band [DecidableEq α]
    (J:Matrix β α R⟦X⟧) (H:Matrix Y Y R⟦X⟧) :
    widen Y (jetMat m J) * band α m H = jetMat m (J ⊗ₖ H):= by
  simp [band,widen_jet,← jetMat_mul,← Matrix.mul_kronecker_mul]
lemma band_mul_sheet [DecidableEq α] [DecidableEq β]
    (P:Matrix β α R) (H:Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (P ⊗ₖ (1:Matrix (Fin m) (Fin m) R)) =
    widen Y (P ⊗ₖ (1:Matrix (Fin m) (Fin m) R)) * band α m H:= by
  rw [← jetMat_C,band_mul_jet,jet_mul_band]
variable [DecidableEq α] [DecidableEq β]
public def enrich (H K:Matrix Y Y R⟦X⟧) (S:Matrix (β × Fin m) (α × Fin n) R) :=
  band β m K * widen Y S * band α n H
lemma map_enrich [CommRing R'] (φ:R →+* R')
    (H K:Matrix Y Y R⟦X⟧) (S:Matrix (β × Fin m) (α × Fin n) R) :
    (enrich H K S).map φ =
      enrich (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ):= by
  simp [enrich,Matrix.map_mul,map_band,map_widen]
omit [DecidableEq Y] in
lemma acts_band {C:Matrix Y Y R} {H:Matrix Y Y R⟦X⟧}
    (h:Commute (C.map PowerSeries.C) H) :
    acts α m C * band α m H = band α m H * acts α m C:= by
  rw [← band_const,← band_mul,h.eq,band_mul]
lemma acts_enrich {H K:Matrix Y Y R⟦X⟧} {C:Matrix Y Y R}
    (h:Commute (C.map PowerSeries.C) H)
    (g:Commute (C.map PowerSeries.C) K)
    (S:Matrix (β × Fin m) (α × Fin n) R) :
    acts β m C * enrich H K S = enrich H K S * acts α n C:= by
  rw [enrich,← Matrix.mul_assoc,← Matrix.mul_assoc,acts_band g,
    Matrix.mul_assoc (band β m K),acts_widen,
    ← Matrix.mul_assoc (band β m K),Matrix.mul_assoc,acts_band h,← Matrix.mul_assoc]
end
section crop
public def crop (h:k ≤ m) (A:Matrix (β × Fin m) (α × Fin m) R) :
    Matrix (β × Fin k) (α × Fin k) R :=
  A.submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h))
lemma crop_kron [CommRing R] (h:k ≤ m)
    (P:Matrix β α R) (T:Matrix (Fin m) (Fin m) R) :
    crop h (P ⊗ₖ T) = P ⊗ₖ (T.submatrix (Fin.castLE h) (Fin.castLE h)) :=
  rfl
lemma crop_wire [CommRing R] (h:k ≤ m) (P:Matrix β α R) :
    crop h (P ⊗ₖ 1) = P ⊗ₖ 1:= by
  rw [crop_kron,Matrix.submatrix_one _ (Fin.castLE_injective h)]
lemma through_crop [CommRing R] [Fintype α] [Fintype β]
    (h:k ≤ m) {A:Matrix (β × Fin m) (α × Fin m) R}
    {P:Matrix β β R} {Q:Matrix α α R}
    (hc:(P ⊗ₖ (1:Matrix (Fin m) (Fin m) R)) * A = A * (Q ⊗ₖ (1:Matrix (Fin m) (Fin m) R))) :
    (P ⊗ₖ (1:Matrix (Fin k) (Fin k) R)) * crop h A = crop h A * (Q ⊗ₖ (1:Matrix (Fin k) (Fin k) R)):= by
  ext ⟨u,i⟩ ⟨v,j⟩
  simpa [crop,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]
    using congrFun (congrFun hc (u,Fin.castLE h i)) (v,Fin.castLE h j)
end crop
section
open scoped PowerSeries
variable [CommRing R]
variable [Fintype α] [Fintype β] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq Y]
public def run (h:k ≤ m) (d:R)
    (H K:Matrix Y Y R⟦X⟧) (S:Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y k) (Wire α Y k) R :=
  crop h (cut d (enrich H K S))
lemma map_run [CommRing R'] (φ:R →+* R') (h:k ≤ m) (d:R)
    (H K:Matrix Y Y R⟦X⟧) (S:Matrix (β × Fin m) (α × Fin n) R) :
    (run h d H K S).map φ =
      run h (φ d) (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ):= by
  simp [run,crop,← Matrix.submatrix_map,cut_map,map_enrich]
lemma acts_run (h:k ≤ m) (d:R)
    {H K:Matrix Y Y R⟦X⟧} {C:Matrix Y Y R}
    (h₁:Commute (C.map PowerSeries.C) H)
    (h₂:Commute (C.map PowerSeries.C) K)
    (S:Matrix (β × Fin m) (α × Fin n) R) :
    acts β k C * run h d H K S = run h d H K S * acts α k C:= by
  apply through_crop
  rw [← acts]
  rw [cut,← Matrix.mul_assoc,acts_enrich h₁ h₂,Matrix.mul_assoc,Matrix.mul_assoc]
  congr 1
  simp [acts,← Matrix.mul_kronecker_mul]
end
section
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq Y]
variable {A:Finset ℂ} (s:System A γ) (t:System A Y)
public def tensorSystem:System A (γ × Y) where
  T p:= s.T p ⊗ₖ t.T p
  refl x:= by simp [s.refl,t.refl]
  trans p q:= by rw [s.trans,t.trans,Matrix.mul_kronecker_mul]
  analytic x i j:= (s.analytic x _ _).mul (t.analytic x _ _)
  analytic_rev x i j:= (s.analytic_rev x _ _).mul (t.analytic_rev x _ _)
lemma H_tensorSystem (x) :
    (tensorSystem s t).H x = s.H x ⊗ₖ t.H x:= by
  ext i j:1
  exact taylorSeries_fun_mul (s.analytic x i.1 j.1) (t.analytic x i.2 j.2)
lemma I_tensorSystem (x) :
    (tensorSystem s t).I x = s.I x ⊗ₖ t.I x:= by
  ext i j:1
  exact taylorSeries_fun_mul (s.analytic_rev x i.1 j.1) (t.analytic_rev x i.2 j.2)
lemma enrich_full (m r:ℕ) (z:ℕ→ U A) :
    enrich (t.H (z 0)) (t.I (z r)) (s.full m r z) = (tensorSystem s t).full m r z:= by
  rw [enrich,System.full,System.full,H_tensorSystem,I_tensorSystem,widen_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (widen Y (jetMat _ _)),jet_mul_band]
  rw [widen_mul,← Matrix.mul_assoc,band_mul_jet,widen_kron,Matrix.one_kronecker_one]
lemma enrich_fullG (m r:ℕ) (z:ℕ→ U A)
    (a:Matrix γ α ℂ) (b:Matrix β γ ℂ) :
    enrich (t.H (z 0)) (t.I (z r)) (s.fullG m r z a b) =
      (tensorSystem s t).fullG m r z (a ⊗ₖ 1) (b ⊗ₖ 1):= by
  rw [System.fullG,System.fullG,← enrich_full]
  unfold enrich
  rw [widen_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (widen Y (a ⊗ₖ 1)),← band_mul_sheet,
    widen_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,band_mul_sheet,widen_kron,widen_kron]
  simp only [Matrix.mul_assoc]
end
lemma lowRank_enrich
    [Field R] [Fintype α] [Fintype β] [Fintype Y]
    [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (H K:Matrix Y Y (PowerSeries R))
    {S S':Matrix (β × Fin m) (α × Fin n) R}
    {w:ℝ} (h:LowRank w (S - S')) :
    LowRank (w * Fintype.card Y) (enrich H K S - enrich H K S'):= by
  rw [enrich,enrich,← Matrix.sub_mul,← Matrix.mul_sub,← widen_sub]
  apply LowRank.mul_right
  apply LowRank.mul_left
  exact (h.kronecker (LowRank.width (1:Matrix Y Y R))).submatrix _ _
section span
lemma kron_mem {D:Set (Matrix β α ℂ)} {P:Matrix β α ℂ}
    (h:P ∈ D) (B:Matrix (Fin m) (Fin n) ℂ) :
    P ⊗ₖ B ∈ allowed m n D :=
  Submodule.subset_span ⟨P,h,B,rfl⟩
lemma allowed_mono {D D':Set (Matrix β α ℂ)} (h:D ⊆ D') :
    allowed m n D ≤ allowed m n D' :=
  Submodule.span_mono (by rintro _ ⟨_,h₁,_,rfl⟩; exact ⟨_,h h₁,_,rfl⟩)
lemma allowed_mul [Fintype β]
    {D:Set (Matrix β α ℂ)} {D':Set (Matrix γ β ℂ)} {D'':Set (Matrix γ α ℂ)}
    (h:∀ P ∈ D',∀ Q ∈ D,P * Q ∈ D'')
    {A:Matrix (γ × Fin k) (β × Fin m) ℂ} {B:Matrix (β × Fin m) (α × Fin n) ℂ}
    (hA:A ∈ allowed k m D') (hB:B ∈ allowed m n D) :
    A * B ∈ allowed k n D'':= by
  induction hA using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih jh => rw [Matrix.add_mul]; exact add_mem ih jh
  | smul _ _ _ ih => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ih
  | mem _ hp =>
    induction hB using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih jh => rw [Matrix.mul_add]; exact add_mem ih jh
    | smul _ _ _ ih => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ih
    | mem _ hq =>
      obtain ⟨_,hp,_,rfl⟩:= hp
      obtain ⟨_,hq,_,rfl⟩:= hq
      rw [← Matrix.mul_kronecker_mul]
      exact kron_mem (h _ hp _ hq) _
lemma crop_allowed {D:Set (Matrix β α ℂ)} {A:Matrix (β × Fin m) (α × Fin m) ℂ}
    (hA:A ∈ allowed m m D) (h:k ≤ m):crop h A ∈ allowed k k D:= by
  induction hA using Submodule.span_induction with
  | zero => exact (allowed k k D).zero_mem
  | add _ _ _ _ ih jh => exact (allowed k k D).add_mem ih jh
  | smul c _ _ ih => exact (allowed k k D).smul_mem c ih
  | mem _ hp =>
    obtain ⟨_,hp,_,rfl⟩:= hp
    rw [crop_kron]
    exact kron_mem hp _
end span
section
lemma low_model [Fintype α] [DecidableEq α] (hk:k ≤ m)
    {F G:Matrix (β × Fin m) (α × Fin n) ℂ}
    {a e w w' j:ℝ} {D:Set (Matrix β α ℂ)} {P:Matrix β α ℂ} {d:ℂ}
    (h:HasModel a e w j D d P F) (hG:LowRank w' (G-F))
    {b:ℝ} (hb:0 ≤ b) (hd:‖d‖ ≤ Real.exp b) :
    ∃ M ∈ allowed k k D,MatSmall j (M - P ⊗ₖ (1:Matrix (Fin k) (Fin k) ℂ)) ∧
      Near (w+w') (e + (1+b)*m + Real.log (Fintype.card (α × Fin n))) (crop hk (cut d G)) M:= by
  obtain ⟨_,_,M,hM,_,hJ,hF⟩:= h
  refine ⟨_,crop_allowed (cut_allowed hM d) hk,?_,?_⟩
  · rw [← crop_wire hk]; exact hJ.submatrix _ _
  have hN:= (hF.symm.trans_lowRank (by simpa using hG.neg)).symm
  exact (cut_near hN hb hd).submatrix _ _
end
section padic
open PowerSeries
open Real (exp)
variable [NormedField R] [IsUltrametricDist R]
lemma disk_translateMat {d:R} (hd:‖d‖ ≤ 1):MatSmall 0 (translateMat m n d):= by
  intro i j
  rw [translateMat_apply,Real.exp_zero,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans (pow_le_one₀ (norm_nonneg _) hd)
variable {r:ℝ} [Fact (0 < r)]
private lemma small_copies (α:Type*) [DecidableEq α]
    {a:ℝ} {H:Matrix Y Y (Tate R r)} (h:MatSmall a H) :
    MatSmall a ((1:Matrix α α _) ⊗ₖ H):= by
  intro i j
  rw [Matrix.kroneckerMap_apply,Matrix.one_apply]
  split
  · rw [one_mul]; exact h _ _
  rw [zero_mul,norm_zero]; exact Real.exp_nonneg _
private lemma small_band (α:Type*) [DecidableEq α]
    {a t:ℝ} (ht:0 ≤ t) (hr:Real.exp (-(t/10)) ≤ r)
    {H:Matrix Y Y (Tate R r)} (h:MatSmall a H) (m:ℕ) :
    MatSmall (a + m * (t/10)) (band α m (H.map Tate.forget)):= by
  simpa [band,map_kronecker] using TateJet.small hr (by positivity) (small_copies α h) m
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
variable {a t:ℝ} {P:Matrix β α R} {d:R}
variable [CompleteSpace R]
private lemma shift_sheet
    (ht:0 ≤ t) (hr:Real.exp (-(t/10)) ≤ r) (hr₁:r ≤ 1)
    (hd:‖d‖ ≤ r) (hdt:‖d‖ ≤ Real.exp (-t)) (hP:MatSmall 0 P)
    {H:Matrix Y Y (Tate R r)} (h:MatSmall a H) (hn:n = 2*m) :
    Near 0 (a + (t/10)*n - t*(n-m))
      (widen Y (P ⊗ₖ translateMat m n d) * band α n (H.map Tate.forget))
      (band β m ((H.map (Tate.translate hd)).map Tate.forget) *
       widen Y (P ⊗ₖ translateMat m n d)):= by
  have hw:widen Y (P ⊗ₖ translateMat m n d) =
      widen Y (P ⊗ₖ (1:Matrix (Fin m) (Fin m) R)) *
      ((1:Matrix (α × Y) (α × Y) R) ⊗ₖ translateMat m n d):= by
    simp [widen_kron,← Matrix.mul_kronecker_mul]
  rw [hw,Matrix.mul_assoc,← Matrix.mul_assoc (band β m _),band_mul_sheet,
    Matrix.mul_assoc,← zero_add (a + _ - _)]
  refine Near.mul_left_ultra ?_ ?_
  · simpa [band,map_kronecker] using
      (TateJet.move hr hr₁ (by linarith) hd hdt (small_copies α h) (show m ≤ n by omega)).near
  · rw [widen_kron]
    exact ((hP.kronecker MatSmall.one).kronecker MatSmall.one).mono (by simp)
omit [Fact (0 < r)] [DecidableEq Y] [CompleteSpace R] in
private lemma compose_frame
    (K H:Matrix Y Y (Tate R r)) (D:Matrix Y Y R)
    (h:K * H = D.map (algebraMap R _)) :
    band β m (K.map Tate.forget) * band β m (H.map Tate.forget) =
      acts β m D:= by
  rw [← band_mul,← Matrix.map_mul,h,← band_const]
  congr 1
omit [IsUltrametricDist R] [CompleteSpace R] in
private lemma exact_cut (P:Matrix β α R) (D:Matrix Y Y R) (d:R) (hmn:m ≤ n) :
    cut (-d) (acts β m D * widen Y (P ⊗ₖ translateMat m n d)) =
      (P ⊗ₖ D) ⊗ₖ 1:= by
  simp [cut,acts,widen_kron,← Matrix.mul_kronecker_mul,translateMat_mul hmn]
lemma disk_run
    (ht:0 ≤ t) (hr:Real.exp (-(t/10)) ≤ r) (hr₁:r ≤ 1)
    (hd:‖d‖ ≤ r) (hdt:‖d‖ ≤ Real.exp (-t))
    (hn:n = 2*m) (hk:k ≤ m)
    (hP:MatSmall 0 P)
    {H K:Matrix Y Y (Tate R r)} (hH:MatSmall a H) (hK:MatSmall a K)
    {D:Matrix Y Y R} (hD:K * H.map (Tate.translate hd) = D.map (algebraMap R _))
    {w:ℝ} {S:Matrix (β × Fin m) (α × Fin n) R}
    (hS:Near w (-t*m) S (P ⊗ₖ translateMat m n d)) :
    Near (w * Fintype.card Y) (2*a - t/2*m)
      (run hk (-d) (H.map Tate.forget) (K.map Tate.forget) S)
      ((P ⊗ₖ D) ⊗ₖ 1):= by
  have hw:Near (w * Fintype.card Y) (-t*m)
      (widen Y S) (widen Y (P ⊗ₖ translateMat m n d)):= by
    rw [← add_zero (-t * _)]
    exact (hS.kronecker_right MatSmall.one).submatrix _ _
  have hw:= hw.mul_right_ultra (small_band α ht hr hH n)
  have hm:= shift_sheet ht hr hr₁ hd hdt hP hH hn
  rw [show a + t/10*n - t*(n-m) = -t*m + (a+n*(t/10))
      by rw [hn,Nat.cast_mul,Nat.cast_ofNat]; ring] at hm
  have he:= (hw.trans_ultra hm).mul_left_ultra (small_band β ht hr hK m)
  rw [add_zero,← Matrix.mul_assoc,← Matrix.mul_assoc,compose_frame _ _ _ hD] at he
  rw [run,← crop_wire hk,← exact_cut P D d (show m ≤ n by omega)]
  have hb:‖-d‖ ≤ 1:= by rw [norm_neg]; exact hd.trans hr₁
  unfold crop
  apply Near.submatrix
  refine (he.mul_right_ultra (MatSmall.one.kronecker (disk_translateMat hb))).mono le_rfl ?_
  rw [hn,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith
end padic
section height
open Arith
open Real (log)
open scoped PowerSeries
variable [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
lemma height_widen (Y:Type*) [DecidableEq Y] {S:Matrix (β × Fin m) (α × Fin n) R}
    {a:ℝ} (h:SmallHeight a S):SmallHeight a (widen Y S):= by
  rw [← add_zero a]
  exact (h.kronecker SmallHeight.one).submatrix _ _
lemma height_band (α:Type*) [DecidableEq α] [Finite Y] {H:Matrix Y Y R⟦X⟧} {a:ℝ}
    (h:affineHeight (fun t:(Y × Y) × Fin (m+1) =>
      PowerSeries.coeff t.2 (H t.1.1 t.1.2)) ≤ a) :
    SmallHeight a (band α m H):= by
  refine ⟨_,(Emb.budget_logsAff (Set.finite_range _)).mono h,fun v _ i j => ?_⟩
  simp only [band,jetMat_apply]
  split
  · rw [Matrix.kroneckerMap_apply,Matrix.one_apply]
    split
    · rw [one_mul]
      exact v.abv_le_exp_logsAff (Set.finite_range (fun t:(Y × Y) × Fin (m+1) =>
        PowerSeries.coeff t.2 (H t.1.1 t.1.2)))
        ((i.1.2,j.1.2),⟨i.2.val-j.2.val,by omega⟩)
    · rw [zero_mul,map_zero,map_zero]; exact Real.exp_nonneg _
  rw [map_zero]; exact Real.exp_nonneg _
lemma height_run
    [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (hk:k ≤ m)
    {d:R} {H K:Matrix Y Y R⟦X⟧}
    {S:Matrix (β × Fin m) (α × Fin n) R} {a:ℝ}
    (hd:(1 + height d)*m ≤ a)
    (hH:SmallHeight a (band α n H))
    (hK:SmallHeight a (band β m K))
    (hS:SmallHeight a S)
    (ha:log (Fintype.card (Wire α Y n)) ≤ a)
    (hb:log (Fintype.card (Wire β Y m)) ≤ a) :
    SmallHeight (7*a) (run hk d H K S):= by
  refine SmallHeight.submatrix
    ((cut_height ((hK.mul (height_widen Y hS)).mul hH) d).mono ?_) _ _
  unfold Wire at *
  linarith
end height
end OAT.Exponential.Transport.Loop
end
end
end

-- Arc.Arithmetic
section
section
noncomputable section
namespace OAT.Arc
open Matrix Groups MatrixApprox Arith Curves.Continuation
open scoped Kronecker MvPolynomialNorm
variable {ι J:Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J]
    {k c n a m d:ℕ} [NeZero n]
    {t:Transition ι} {h h':Hol ι} {p:Poly ι J}
public abbrev Index (ι:Type) [DecidableEq ι] [Fintype ι] (n:ℕ) (J:Type) (m:ℕ) :=
  (Sheet ι n × J) × Fin m
variable (R:Realization t h h' k c n a m)
public def Realization.square (p:Poly ι J):Matrix (Index ι n J m) (Index ι n J m) qbar :=
  cut t.delta (sandwich p h h' R.F)
lemma Light.map (hh:Light t c h) (σ:GK t.K) :
    GeneralLinearGroup.map (PowerSeries.map ((σ:GQ).toAlgHom.toRingHom)) h = h:= by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro l
  change PowerSeries.coeff l (PowerSeries.map (σ:GQ).toAlgHom.toRingHom (h.val i j)) = _
  rw [PowerSeries.coeff_map]
  exact (mem_GK _).mp σ.property _ (hh.inField (false,i,j) l)
section
variable {S I I' J₀ J' H:Type*} [CommSemiring S]
lemma onLast_perm [DecidableEq H] (e:Equiv.Perm H) (M:Matrix (I × J₀) (I' × J') S) :
    (onLast H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _)) = onLast H M:= by
  ext
  simp [onLast_apply]
lemma onSides_perm [DecidableEq H] (e:Equiv.Perm I) (f:Equiv.Perm I')
    (M:Matrix (I × J₀) (I' × J') S) :
    (onSides H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr f (.refl _)) (.refl _)) =
        onSides H (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))):= by
  ext
  rw [submatrix_apply,onSides_apply,onSides_apply]
  rfl
lemma cut_perm [DecidableEq I'] [Fintype I'] {l:ℕ} (z:S)
    (M:Matrix (I × Fin m) (I' × Fin l) S) (e:Equiv.Perm I) (f:Equiv.Perm I') :
    (cut z M).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _)) =
      cut z (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))):= by
  rw [cut,cut,← submatrix_mul_equiv _ _ _ (Equiv.prodCongr f (.refl _))]
  congr 1
  ext
  simp [one_apply]
end
public def Endpoint.perm (x:Endpoint ι) (σ:GQ):Equiv.Perm (Index ι n J m) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.mulLeft (x.orient σ n)) (.refl _)) (.refl _)
lemma Realization.sandwich_invariant (hh:Light t c h) (hh':Light t c h')
    (σ:GK t.K) :
    (sandwich p h h' R.F).map (σ:GQ).toAlgHom.toRingHom =
      (sandwich p h h' R.F).submatrix (t.dst.perm σ) (t.src.perm σ):= by
  rw [map_sandwich,hh.map,hh'.map,sandwich,
    ← submatrix_mul_equiv _ _ _ (t.src.perm σ),
    ← submatrix_mul_equiv _ _ _ (t.dst.perm σ)]
  unfold Endpoint.perm
  rw [onLast_perm,onLast_perm,onSides_perm]
  congr 3
  exact Matrix.ext fun _ _ => R.invariant σ _ _ _ _
lemma Realization.square_invariant (hh:Light t c h) (hh':Light t c h')
    (hd:(t.delta:ℂ) ∈ t.K) (σ:GK t.K) :
    (R.square p).map (σ:GQ) =
      (R.square p).submatrix (t.dst.perm σ) (t.src.perm σ):= by
  have hz:(σ:GQ).toAlgHom.toRingHom t.delta = t.delta :=
    (mem_GK _).mp σ.property _ hd
  change (R.square p).map (σ:GQ).toAlgHom.toRingHom = _
  rw [square,cut_map,sandwich_invariant R hh hh',hz]
  exact (cut_perm ..).symm
section
variable {S I I' J₀ J':Type*} [Field S] [CharZero S] [Algebra.IsAlgebraic ℚ S]
    (H:Type*) [DecidableEq H]
    {M:Matrix (I × J₀) (I' × J') S} {c:ℝ}
lemma height_onLast (h:SmallHeight c M):SmallHeight c (onLast H M):= by
  apply h.restrict
  intro i j
  rw [onLast_apply]
  split
  · exact fun _ => ⟨_,_,rfl⟩
  · simp
lemma height_onSides (h:SmallHeight c M):SmallHeight c (onSides H M):= by
  exact (height_onLast H h).reindex ..
end
public def jetCost (c d m:ℕ):ℝ :=
  (d:ℝ) + d + m + ((d:ℝ)*c + c * m * (1 + Real.log d))
private lemma jetMat_coeffs_height {S I I':Type*} [Field S] [CharZero S]
    [Algebra.IsAlgebraic ℚ S] [Finite I] [Finite I']
    (f:Matrix I I' (PowerSeries S)) (m:ℕ) :
    SmallHeight (affineHeight (jetCoeffs m (fun ij:I × I' => f ij.1 ij.2))) (jetMat m f):= by
  apply jetMat_height (Set.finite_range _)
  exact fun i j l hl => ⟨((i,j),⟨l,by omega⟩),rfl⟩
omit [DecidableEq J] [Fintype J] in
lemma run_apply {S:Type} [CommRing S] [alg:Algebra ℤ S] (p:Poly ι J) (g:GL ι S) (i j) :
    run p g i j = MvPolynomial.aeval (glEntries g) (p i j):= by
  have h:alg = Ring.toIntAlgebra S:= Subsingleton.elim _ _
  subst alg
  rfl
lemma Light.jet_height (hh:Light t c h) (hp:Test t.grade d p) (m:ℕ) :
    SmallHeight (jetCost c d m) (jetMat m (run p h)):= by
  let x:= glEntries h
  have hx (l:ℕ) (_:l ≤ m):affineHeight (jetCoeffs l x) ≤ c + (c:ℝ) * l:= by
    exact (hh.height (l+1)).trans (by push_cast; exact le_of_eq (by ring))
  have he:= affineHeight_jetCoeffs_aeval_linear m (by positivity) hx
    (p:= fun ij:J × J => p ij.1 ij.2)
    (fun _ => hp.degree _ _) (by positivity) (fun _ => hp.norm _ _)
  apply (jetMat_coeffs_height _ _).mono
  simp_rw [run_apply p h]
  exact he
public def logIndex (ι:Type) [DecidableEq ι] [Fintype ι] (n:ℕ) [NeZero n]
    (J:Type) [Fintype J] (m:ℕ):ℝ :=
  Real.log (Fintype.card (Index ι n J m))
lemma Realization.sandwich_height (hh:Light t c h) (hh':Light t c h')
    (hp:Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l) (sandwich p h h' R.F) :=
  ((height_onLast _ (hh'.jet_height hp m)).mul
    (height_onSides _ (smallHeight_iff.mpr R.height))).mul
    (height_onLast _ (hh.jet_height hp R.l))
lemma Realization.square_height (hh:Light t c h) (hh':Light t c h')
    (hp:Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l +
      (1 + Arith.height t.delta) * m + logIndex ι n J R.l) (R.square p) :=
  cut_height (R.sandwich_height hh hh' hp) _
lemma Realization.square_ref (hp:Test t.grade d p)
    (hd:1 ≤ d) (hm:(n*a)^c * d ≤ m) (ht:t.valid 1) (ha:2 ≤ a) :
    MatSmall (-((k:ℝ)*m))
      ((R.square p).map qbar.val -
        (simultaneous t 1 n p t.target ⊗ₖ (1:Matrix (Fin m) (Fin m) ℂ))):= by
  obtain ⟨T,he,h⟩:= R.model 1 hd hm hp ht ha le_rfl
  change MatSmall _ ((R.square p).map (emb 1) - _)
  rw [square,cut_map,← he rfl]
  exact h.2.1
lemma Realization.square_loc (hp:Test t.grade d p)
    (hd:1 ≤ d) (hm:(n*a)^c * d ≤ m) (σ:GQ) (ht:t.valid σ)
    {b:ℕ} (hb:2 ≤ b) (hba:b ≤ a)
    {u:ℝ} (hu:0 ≤ u) (hu':‖emb σ t.delta‖ ≤ Real.exp u) :
    ∃ L ∈ allowed m m
        (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g}),
      Near ((Fintype.card (Index ι n J m):ℝ) / b)
        (-((b:ℝ)*m) + (1+u)*m + logIndex ι n J R.l)
        ((R.square p).map (emb σ)) L:= by
  obtain ⟨_,_,_,_,M,hs,_,_,h⟩:= R.model σ hd hm hp ht hb hba
  rw [square,cut_map]
  refine ⟨_,cut_allowed hs (emb σ t.delta),?_⟩
  have hn:= cut_near h hu hu'
  simpa only [logIndex,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hn
omit [DecidableEq J] [Fintype J] in
lemma allowed_register {σ:GQ} {s:Set (GL ι ℤ)} {l:ℕ}
    {M:Matrix (Index ι n J m) (Index ι n J l) ℂ}
    (h:M ∈ allowed m l (simultaneous t σ n p '' s))
    (u' u:Sheet ι n) (b':Fin m) (b:Fin l) :
    M.submatrix (fun j => ((u',j),b')) (fun j => ((u,j),b)) ∈
      Submodule.span ℂ
        ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}):= by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_,⟨g,hg,rfl⟩,L,rfl⟩:= h
    by_cases hu:u' = t.step σ n g * u
    · have hm:run p (t.dR σ g) ∈ Submodule.span ℂ
          ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) :=
        Submodule.subset_span ⟨g,⟨hg,hu⟩,rfl⟩
      convert Submodule.smul_mem _ (L b' b) hm using 1
      ext
      simp [simultaneous,hu,mul_comm]
    · convert (Submodule.zero_mem _) using 1
      ext
      simp [simultaneous,hu]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ _ h => exact Submodule.smul_mem _ _ h
end OAT.Arc
end
end
end

-- Arc.Cyclic
section
section
noncomputable section
namespace OAT.Arc
open Curves Matrix Curves.Series
variable (α:Type) [Finite α] [DecidableEq α]
public def nilVec (n:ℕ):Word α n→ ℤ :=
  (1:TWords ℤ α n).coeff
omit [Finite α] [DecidableEq α] in
lemma nilVec_cast (n:ℕ) (R:Type) [CommRing R] :
    (fun i => (nilVec α n i:R)) = (1:TWords R α n).coeff:= by
  ext i
  simp [nilVec]
namespace Family
variable {α} {k V:Type} [Field k] {L:Line k} {A:Cover L}
variable (F:Family A α V) (n:ℕ) (v:V)
lemma span (x y:A.Pt (F.ι v)) :
    Submodule.span ℤ (Set.range fun q:πpath x y =>
      (F.transport n v q).val *ᵥ nilVec α n) = ⊤:= by
  simp only [transport,PathBasis.transportGL_same,nilVec,leftMatrix_mulVec,mul_one]
  exact (F.b v).span_betti_coeff ..
lemma o_fixed [ProGalois] (v':V) (τ:GQ)
    (h:∀ r,liftGQ τ (F.ι v r) = F.ι v' r) (m:ℕ) [NeZero m] :
    (F.o n v v' τ F.a m).val *ᵥ (fun i => (nilVec α n i:ZMod m)) =
      fun i => (nilVec α n i:ZMod m):= by
  rw [nilVec_cast,o]
  simpa using (F.b v).mod_galMatrix_proBetti n (F.b v') m (.refl (F.a.conj_extend h))
lemma p_fixed [Curves.Perfect] [CurveTopo] :
    (F.p n v F.a).val *ᵥ (fun i => (nilVec α n i:ℂ)) =
      fun i => (nilVec α n i:ℂ):= by
  rw [nilVec_cast,p]
  let:IsAnalyticCurve (A.Pt (F.ι v)):= analyticCurve
  simpa [regularHolonomy] using (F.b v).compGL_betti F.basis n (.refl (F.a.extend (F.ι v)))
end Family
end OAT.Arc
end
end
end

-- Arc.RouteHol
section
section
noncomputable section
namespace OAT
open Curves Matrix Arith Groups
lemma Groups.glEntries_inv {ι R:Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g:GL ι R) (v) :
    glEntries g⁻¹ v = glEntries g (!v.1,v.2):= by
  rcases v with ⟨_ | _,_⟩ <;> rfl
namespace Arc
section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
lemma Light.inv {t:Transition ι} {c:ℕ} {h:Hol ι}
    (hh:Light t c h):Light t c h⁻¹ where
  upper:= hh.upper.left_inverse (Units.inv_mul h)
  constant:= by rw [map_inv,hh.constant,inv_one]
  inField v j:= by rw [glEntries_inv]; exact hh.inField ..
  height N:= by
    refine le_trans (affineHeight_mono (Set.finite_range _) ?_) (hh.height N)
    rintro _ ⟨⟨v,i⟩,rfl⟩
    simp only [glEntries_inv]
    exact ⟨(_,i),rfl⟩
lemma taylorSeries_glEntries {x:ℂ} {g:ℂ→ GL ι ℂ}
    {G:GL ι (PowerSeries ℂ)}
    (ha:∀ i j,AnalyticAt ℂ (fun z => (g z).val i j) x)
    (ht:∀ i j,taylorSeries x (fun z => (g z).val i j) = G.val i j)
    (v):taylorSeries x (fun z => glEntries (g z) v) = glEntries G v:= by
  rcases v with ⟨_ | _,i,j⟩
  · exact ht i j
  let M:= Matrix.of fun i j => taylorSeries x (fun z => ((g z)⁻¹).val i j)
  change M i j = _
  suffices G.val * M = 1 by
    rw [← Units.inv_eq_of_mul_eq_one_right this]
    rfl
  have hb:= analyticAt_GL_inv g ha
  ext a b:1
  simp only [mul_apply,← ht,M,of_apply]
  simp_rw [← taylorSeries_fun_mul (ha _ _) (hb _ _)]
  rw [← taylorSeries_fun_sum (fun _ _ => (ha _ _).fun_mul (hb _ _))]
  simp only [← mul_apply,Units.mul_inv,taylorSeries_const]
  simp [one_apply,apply_ite PowerSeries.C]
end
variable {k α V:Type} [Field k] [Finite α] [DecidableEq α] {L:Line k}
variable {A:Cover L} {n:ℕ}
open Curves.Series
omit [Finite α] [DecidableEq α] in
lemma revLen_lt {u v:Word α n}:revLen u < revLen v ↔ v.val.length < u.val.length:= by
  have:= u.length_le
  have:= v.length_le
  unfold revLen
  omega
lemma tri_leftMatrix {R:Type} [CommRing R] (f:TWords R α n) (h:aug f = 1) :
    (leftMatrix f).BlockUnitriangular revLen :=
  (blockUnitriangular_leftMatrix f h).mono (fun _ _ hv => revLen_lt.mpr hv)
namespace Family
variable (F:Family A α V)
lemma p_tri [Curves.Perfect] [CurveTopo] (n) (v) (z):(F.p n v z).val.BlockTriangular revLen:= by
  intro i j h
  exact (F.b v).compGL_triangular F.basis n _ _ i j (revLen_lt.mp h)
variable {v:V} {x y:A.Pt (F.ι v)} (q:πpath x y)
lemma transport_tri (n):(F.transport n v q).val.BlockUnitriangular revLen:= by
  rw [transport,PathBasis.transportGL_same]
  exact tri_leftMatrix _ (by simp)
lemma holMat_tri (n):(holMat F.ω n q).val.BlockUnitriangular revLen:= by
  rw [holMat_val]
  exact tri_leftMatrix _ (by simp [regularHolonomy])
@[simp] lemma transport_symm (n):F.transport n v q.symm = (F.transport n v q)⁻¹ :=
  PathBasis.transportGL_symm ..
namespace Route
variable {F} {t:Transition (Word α n)} (R:F.Route t) {τ:GQ}
lemma dR_transport [Curves.Perfect] [CurveTopo] (h:t.valid τ)
    (q:πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _)) :
    t.dR τ (F.transport n _ q) = holMat F.ω n q:= by
  rw [Transition.dR,(R.dst h).period,(R.src h).period,transport,PathBasis.map_transportGL,
    mul_inv_eq_iff_eq_mul]
  apply Units.ext
  exact (F.b _).compGL_transport _ F.basis n _ q
variable (z:Sol (RingHom.id k) A)
public def hol:Hol (Word α n):= A.holMatSeries F.ω n (z.extend R.ρ)
lemma map_hol {B:Type} [Field B] (g:qbar →+* B) {j:k →+* B}
    (hj:∀ e,g (R.ρ e) = j e) :
    GeneralLinearGroup.map (PowerSeries.map g) (R.hol z) =
      A.holMatSeries F.ω n (z.extend j):= by
  obtain rfl:g.comp R.ρ = j:= RingHom.ext hj
  exact A.map_holMatSeries ..
lemma hol_inField (v) (l:ℕ) :
    qbar.val (PowerSeries.coeff l (glEntries (R.hol z) v)) ∈ t.K:= by
  have:R.hol z =
      GeneralLinearGroup.map (PowerSeries.map R.ρ) (A.holMatSeries F.ω n z) :=
    (A.map_holMatSeries ..).symm
  rw [this,glEntries_map,Function.comp_apply,PowerSeries.coeff_map]
  exact R.ρ_mem _
lemma eventually_light [Cover.WindowKit] :
    ∀ᶠ c:ℕ in Filter.atTop,Light t c (R.hol z):= by
  obtain ⟨C,hC,h⟩:= LinearJetHeight.family (F:= glEntries (R.hol z)) (by
    rintro ⟨_ | _,i,j⟩
    · exact A.holMatSeries_height ..
    · exact A.holMatSeries_inv_height ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop C)]
    with c (hc:C ≤ (c:ℝ))
  refine ⟨?_,A.constant_holMatSeries ..,R.hol_inField z,?_⟩
  · rw [R.grade,hol,A.holMatSeries_val]
    exact tri_leftMatrix _ (by rw [Cover.holSeries,FormalHol.aug_frame])
  · rintro (_ | N)
    · refine le_trans (congrArg affineHeight (Subsingleton.elim _ 0)).le ?_
      simp
    · push_cast
      exact (h N).trans (mul_le_mul_of_nonneg_right hc (by positivity))
end Route
public def mark (v:V) (z:Sol (RingHom.id k) A):U (L.poles (F.ι v)) :=
  A.proj (F.ι v) (z.extend _)
public def pin (v:V) (z:Sol (RingHom.id k) A):A.Fiber (F.ι v) (F.mark v z) :=
  ⟨z.extend _,rfl⟩
variable {F} {t:Transition (Word α n)} (R:F.Route t) {τ:GQ}
lemma Route.taylor_forward (h:t.valid τ) (z:Sol (RingHom.id k) A) (u) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries (A.forward F.ω n _ (F.pin (R.low τ) z) w) u) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) u):= by
  have hm:= R.map_hol z (emb τ) (R.commute_low h)
  rw [taylorSeries_glEntries (A.analytic_forward _ _ _ _ (by simp)) (A.taylor_forward _ _ _ _)]
  rw [pin,← hm,glEntries_map]
  rfl
end Family
end Arc
end OAT
end
end
end

-- Curves.Paths.FiniteLabels
section
section
noncomputable section
namespace OAT.Curves.FiniteLabels
open Set Function Topology Matrix
open ArithmeticBridge Series
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'':k →+* ℂ}
public structure Arrow (x:Sol ι A) (y:Sol ι' A) where
  σ:Gal(ℂ/ℚ)
  mid:Sol ι' A
  conj:Sol.Conj σ x mid
  p:ProPath mid y
variable {x:Sol ι A} {y:Sol ι' A} {z:Sol ι'' A}
public def Arrow.act (f:Arrow x y) (B:FinEt k A):B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)
variable {α:Type} [Finite α] [DecidableEq α]
public abbrev GroupMat (α:Type) [Finite α] [DecidableEq α] (n m:ℕ) :=
  GL (Word α n) (ZMod m)
variable (a:Sol (RingHom.id k) A) (n m:ℕ) [NeZero m]
    (b:PathBasis (Sol ι A) α) (b':PathBasis (Sol ι' A) α)
    (b'':PathBasis (Sol ι'' A) α)
public def mat (f:Arrow x y):GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)
variable [SmoothCurve k A] [ProGalois]
public def thenArrow (f:Arrow x y) (g:Arrow y z)
    (w:Sol ι'' A) (hw:Sol.Conj g.σ f.mid w):Arrow x z :=
  ⟨_,w,f.conj.trans hw,(ProPath.gal g.σ hw g.conj f.p).trans g.p⟩
lemma act_thenArrow (f:Arrow x y) (g:Arrow y z)
    (w:Sol ι'' A) (hw:Sol.Conj g.σ f.mid w) (B) (u:B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u):= by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans,(ProPath.galRel ..).tr_conj]
  rfl
lemma mat_thenArrow (f:Arrow x y) (g:Arrow y z)
    (w:Sol ι'' A) (hw:Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f:= by
  have e:= a.conj_extend g.conj.base
  have tr:= b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat,thenArrow,PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul,map_mul,mul_assoc,← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)),← tr]
  simp only [mul_assoc]
variable [NumberField k]
omit [ProGalois] in
lemma conjugate (ι ι':k →+* ℂ):∃ σ:Gal(ℂ/ℚ),∀ t,σ (ι t) = ι' t:= by
  let i:k →ₐ[ℚ] ℂ:= ⟨ι,by simp⟩
  let j:k →ₐ[ℚ] ℂ:= ⟨ι',by simp⟩
  let e:k ≃ₐ[ℚ] i.fieldRange:= AlgEquiv.ofInjectiveField i
  obtain ⟨σ,h⟩:= Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq,trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ,fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩
omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty:Nonempty (Arrow x y):= by
  obtain ⟨σ,h⟩:= conjugate ι ι'
  exact ⟨σ,Sol.conj σ h x,Sol.Conj.conj σ h x,.of (b'.refPath _ _)⟩
public def loop (g:Pair x):Arrow x x:= ⟨g.σ,x,g.fix,g.p⟩
variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
lemma etRep :
    ∃ r:Γ (a.extend ι) →* GroupMat α n m,IsLocallyConstant r ∧
      ∀ g γ,Match g γ→ mat a n m b b (loop g) = r γ:= by
  apply descend_pair
  · unfold mat loop
    have hx:= a.algebraic_extend ι
    have gp:= b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx:= a.algebraic_extend ι
    simp only [mat,loop,b.galMatrix_ext n b hx hx g.fix g.fix e,hp]
variable {X J:Type}
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i:J ↪ X) (p:Equiv.Perm X)
    (h:∀ j,p (i j) ∈ range i) :
    ∃ e:Equiv.Perm J,∀ j,i (e j) = p (i j):= by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf,← hf,he])),hf⟩
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Finite J] (i:J ↪ X) (r:Γ x →* Equiv.Perm X)
    (hc:IsLocallyConstant r) (h:∀ γ j,r γ (i j) ∈ range i) :
    ∃ (B:FinEt k A) (e:B.Fiber x ≃ J),
      ∀ γ u,i (e (perm x B γ u)) = r γ (i (e u)):= by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d:Γ x →* Equiv.Perm J:= MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp,Equiv.Perm.mul_apply,hp,hp,map_mul]; rfl))
  have lc:IsLocallyConstant p:= by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp,hp,h])
  obtain ⟨B,e,m⟩:= realize x d lc
  exact ⟨B,e,fun γ u => by rw [m]; exact hp γ _⟩
public def Stable (i:J ↪ X) (r:GroupMat α n m →* Equiv.Perm X):Prop :=
  ∀ {ι ι'} (b:PathBasis (Sol ι A) α) (b':PathBasis (Sol ι' A) α)
    {x:Sol ι A} {y:Sol ι' A} (f:Arrow x y) (j:J),
    r (mat a n m b b' f) (i j) ∈ range i
lemma label_base [Finite J] (i:J ↪ X) (r:GroupMat α n m →* Equiv.Perm X)
    (h:Stable a n m i r) :
    ∃ (B:FinEt k A) (e:B.Fiber (a.extend ι) ≃ J),
      ∀ f:Arrow (a.extend ι) (a.extend ι),∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)):= by
  obtain ⟨d,lc,hd⟩:= etRep a n m b
  obtain ⟨B,e,g⟩:= realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p,hp⟩:= exists_match a γ
    rw [MonoidHom.comp_apply,← hd p γ hp]
    exact h b b _ j)
  refine ⟨B,e,?_⟩
  rintro ⟨σ,w,t,p⟩ u
  have e':w = a.extend ι:= Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q:Pair (a.extend ι):= ⟨σ,t,p⟩
  obtain ⟨γ,hm⟩:= Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm,hm B]
  exact g _ _
lemma labels [Finite J] (i:J ↪ X) (r:GroupMat α n m →* Equiv.Perm X)
    (h:Stable a n m i r)
    (b₀:PathBasis (Sol ι A) α) :
    ∃ (B:FinEt k A) (e:∀ {s} (_:PathBasis (Sol s A) α) (x:Sol s A),B.Fiber x ≃ J),
      ∀ {s t} (b:PathBasis (Sol s A) α) (b':PathBasis (Sol t A) α)
        {x:Sol s A} {y:Sol t A} (f:Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)):= by
  obtain ⟨B,d,hd⟩:= label_base a n m b₀ i r h
  have step {s} (b:PathBasis (Sol s A) α) (x:Sol s A) :
      ∃ e:B.Fiber x ≃ J,∀ f:Arrow (a.extend ι) x,∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)):= by
    obtain ⟨g⟩:Nonempty (Arrow x (a.extend ι)):= arrow_nonempty b₀
    obtain ⟨p,hp⟩:= restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm),fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k:= hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀,act_thenArrow,map_mul] at k
    rwa [← hp,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B,e,?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩:Nonempty (Arrow (a.extend ι) x):= arrow_nonempty b
  obtain ⟨u,rfl⟩:= (g.act B).surjective u
  have k:= he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow,mat_thenArrow a n m b₀ b b',map_mul] at k
  rw [he b x]
  exact k
public structure FrameTag (a:Sol (RingHom.id k) A)
    (α:Type) [Finite α] [DecidableEq α] (n m:ℕ) [NeZero m] (B:FinEt k A) where
  label {s} (c:PathBasis (Sol s A) α) (x:Sol s A):B.Fiber x ≃ GroupMat α n m
  rule {s t} (b:PathBasis (Sol s A) α) (b':PathBasis (Sol t A) α)
      {x:Sol s A} {y:Sol t A} (f:Arrow x y) (u) :
    label b' y (f.act B u) = mat a n m b b' f * label b x u
include b in
lemma exists_frameTag:∃ B,Nonempty (FrameTag a α n m B):= by
  let r:= MulAction.toPermHom (GroupMat α n m) (GroupMat α n m)
  obtain ⟨B,e,h⟩:= labels a n m (Embedding.refl _) r
    (by intro _ _ _ _ _ _ _ _; exact ⟨_,rfl⟩) b
  exact ⟨B,⟨e,@h⟩⟩
public structure PathTag (a:Sol (RingHom.id k) A)
    (α:Type) [Finite α] [DecidableEq α] (n m:ℕ) [NeZero m] (B:FinEt k A) where
  label {s} (c:PathBasis (Sol s A) α) (x:Sol s A):B.Fiber x ≃ magnusImage (ZMod m) α n
  rule {s t} (b:PathBasis (Sol s A) α) (b':PathBasis (Sol t A) α)
      {x:Sol s A} {y:Sol t A} (f:Arrow x y) (u) :
    (label b' y (f.act B u)).val.coeff = (mat a n m b b' f).val *ᵥ (label b x u).val.coeff
include b in
lemma exists_pathTag:∃ B,Nonempty (PathTag a α n m B):= by
  let r:= MulAction.toPermHom (GroupMat α n m) (Word α n→ ZMod m)
  let i:magnusImage (ZMod m) α n ↪ (Word α n→ ZMod m) :=
    ⟨fun j => j.val.coeff,fun _ _ h => Subtype.ext (coeff_injective h)⟩
  have st:Stable a n m i r:= by
    intro s t d d' x y f j
    obtain ⟨p,rfl⟩:= d.proLabel_surjective (x:=a.extend s) (y:=x) j
    have c:= a.conj_extend f.conj.base
    refine ⟨d'.proLabel _ _ ((ProPath.gal _ c f.conj p).trans f.p),?_⟩
    change (d'.proBetti (ZMod m) n _).coeff = (mat a n m d d' f).val *ᵥ (d.proBetti _ _ p).coeff
    rw [d'.proBetti_trans,mat,Units.val_mul,← mulVec_mulVec,
      d.mod_galMatrix_proBetti n d' m (ProPath.galRel _ c f.conj p),labelGL_val,leftMatrix_mulVec]
    rfl
  obtain ⟨B,e,h⟩:= labels a n m i r st b
  exact ⟨B,⟨e,@h⟩⟩
omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
namespace PathTag
variable {a n m} {B:FinEt k A}
    (T:PathTag a α n m B)
lemma tr {z:Sol ι A} (p:ProPath x z) (u) :
    T.label b z (B.tr p u) = b.proLabel (ZMod m) n p * T.label b x u:= by
  have h:= T.rule b b ⟨1,x,.one _,p⟩ u
  simp only [mat,PathBasis.galMatrix_one,map_one,mul_one,labelGL_val,leftMatrix_mulVec] at h
  exact Subtype.ext (coeff_injective h)
omit [SmoothCurve k A] [ProGalois] in
lemma conj {σ:Gal(ℂ/ℚ)} {u:B.Fiber x} {v:B.Fiber y} (c:Sol.Conj σ u v) :
    (T.label b' y v).val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') y σ)).val *ᵥ
          (T.label b x u).val.coeff:= by
  have h:= T.rule b b' ⟨σ,y,c.base,.refl y⟩ u
  simp only [Arrow.act,Equiv.trans_apply,B.tr_refl,Equiv.refl_apply,
    mat,b'.proLabel_refl,map_one,one_mul] at h
  rwa [c.conj_eq] at h
end PathTag
namespace FrameTag
variable {a n m} {B:FinEt k A}
    (T:FrameTag a α n m B)
public def tag (u:Sol ι B):GroupMat α n m :=
  T.label b (B.proj ι u) (B.fiberEquiv _ ⟨u,rfl⟩)
omit [SmoothCurve k A] [ProGalois] in
lemma bijective:Bijective fun u => (B.proj ι u,T.tag b u):= by
  have aux (x) (u) (h:B.proj ι u = x) :
      T.tag b u = T.label b x (B.fiberEquiv _ ⟨u,h⟩):= by
    subst x
    rfl
  constructor
  · intro u v h
    have hu:B.proj ι u = B.proj ι v:= congrArg Prod.fst h
    have k:T.tag b u = T.tag b v:= congrArg Prod.snd h
    rw [aux _ u hu,aux _ v rfl] at k
    exact congrArg Subtype.val ((B.fiberEquiv _).injective ((T.label b _).injective k))
  · rintro ⟨x,g⟩
    obtain ⟨u,rfl⟩:= (T.label b x).surjective g
    obtain ⟨⟨w,h⟩,rfl⟩:= (B.fiberEquiv _).surjective u
    exact ⟨w,Prod.ext h (aux _ _ h)⟩
lemma tag_tr {u v:Sol ι B} (p:ProPath u v) :
    T.tag b v = labelGL (b.proLabel (ZMod m) n (p.map (B.proj ι))) * T.tag b u:= by
  have h:= T.rule b b ⟨1,_,.one _,p.map (B.proj ι)⟩ (B.fiberEquiv _ ⟨u,rfl⟩)
  simp only [mat,b.galMatrix_one,map_one,mul_one] at h
  have e:(Arrow.mk 1 _ (.one (B.proj ι u)) (p.map (B.proj ι))).act B
      (B.fiberEquiv _ ⟨u,rfl⟩) = B.fiberEquiv _ ⟨v,rfl⟩ :=
    (B.tr_eq_iff _ (B.fiberEquiv _ ⟨u,rfl⟩) _).mpr ⟨p,rfl⟩
  rw [e] at h
  exact h
omit [SmoothCurve k A] [ProGalois] in
lemma tag_conj {σ:Gal(ℂ/ℚ)} {u:Sol ι B} {v:Sol ι' B}
    (c:Sol.Conj σ u v) :
    T.tag b' v = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (B.proj ι u) (a.extend ι') (B.proj ι' v) σ) * T.tag b u:= by
  have c':Sol.Conj σ (B.fiberEquiv _ ⟨u,rfl⟩) (B.fiberEquiv _ ⟨v,rfl⟩):= c
  have h:= T.rule b b' ⟨_,_,c'.base,.refl _⟩ (B.fiberEquiv _ ⟨u,rfl⟩)
  simp only [Arrow.act,Equiv.trans_apply,B.tr_refl,Equiv.refl_apply,
    mat,b'.proLabel_refl,map_one,one_mul] at h
  rw [c'.conj_eq] at h
  exact h
end FrameTag
end OAT.Curves.FiniteLabels
end
end
end

-- Arc.SlotGate
section
section
noncomputable section
namespace OAT.Arc
open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker
section
variable {S H R:Type*} [Fintype S] [CommRing R] {m l:ℕ}
public def wrap (w:Matrix S H (PowerSeries R)) (r:Matrix H S (PowerSeries R))
    (t:Matrix (Fin m) (Fin l) R):Matrix (H × Fin m) (H × Fin l) R :=
  jetMat m r * ((1:Matrix S S R) ⊗ₖ t) * jetMat l w
lemma wrap_def [DecidableEq S] (w:Matrix S H (PowerSeries R))
    (r:Matrix H S (PowerSeries R)) (t:Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1:Matrix S S R) ⊗ₖ t) * jetMat l w:= by
  have he:‹DecidableEq S› = Classical.typeDecidableEq S:= Subsingleton.elim _ _
  rw [he]
  rfl
variable (w:Matrix S H (PowerSeries R)) (r:Matrix H S (PowerSeries R))
    (t:Matrix (Fin m) (Fin l) R)
lemma map_wrap {R':Type*} [CommRing R'] (f:R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f):= by
  simp [wrap,Matrix.map_mul,jetMat_map,MatrixApprox.map_kronecker]
lemma wrap_relabel {H' S':Type*} [Fintype S'] (e:S' ≃ S) (i j:H'→ H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id):= by
  rw [wrap,wrap,← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1:Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1:Matrix S' S' R) ⊗ₖ t:= by
    ext; simp [one_apply]
  rw [he]
  rfl
variable {J:Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
open Exponential.Transport.Loop in
lemma wrap_tensor (M M':Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t:= by
  have hl (m) (M:Matrix J J (PowerSeries R)):onLast H (jetMat m M) = band H m M:= by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h:i = j <;> simp [band,onLast_apply,jetMat_apply',h]
  have hs:onSides J (wrap w r t) = widen J (wrap w r t):= by
    ext
    simp [onSides_apply,widen,Exponential.Transport.Loop.swap,one_apply]
  rw [hl,hl,hs,wrap_def,wrap_def,widen_mul,widen_mul,widen_kron,
      one_kronecker_one,← band_mul_jet,← jet_mul_band]
  simp only [Matrix.mul_assoc]
end
variable {ι:Type} [DecidableEq ι] [Fintype ι] {n:ℕ} [NeZero n]
namespace Slot
public def gate (s:Slot ι n) (m l:ℕ) (w:ℕ→ qbar) :=
  wrap s.write s.read (tau m l w)
variable {s:Slot ι n} {t:Transition ι} {w:ℕ→ qbar} {C H:ℝ}
lemma Controlled.gate_invariant (h:s.Controlled t C H) (hw:∀ i,(w i:ℂ) ∈ t.K)
    (m l:ℕ) (σ:GK t.K) (u' b' u b) :
    (σ:GQ) (s.gate m l w (u',b') (u,b)) =
      s.gate m l w (t.dst.orient σ n * u',b') (t.src.orient σ n * u,b):= by
  obtain ⟨e,ha,hb⟩:= h.invariant σ
  let f:= (σ:GQ).toAlgHom.toRingHom
  have he:(fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl:s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr:s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u',b') (u,b) = _
  rw [gate,map_wrap,hl,hr,map_tau,he,wrap_relabel]
  rfl
public def lifted (σ:GQ) (h:Hol ι):GL ι (PowerSeries ℂ) :=
  GeneralLinearGroup.map (PowerSeries.map (emb σ)) h
lemma map_sandwich_gate {J:Type} [DecidableEq J] [Fintype J] (p:Poly ι J)
    (σ:GQ) (h h':Hol ι) (m l:ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))):= by
  rw [map_sandwich,gate,map_wrap,map_tau,wrap_tensor]
  rfl
open Real (log exp)
lemma gate_height (t:Transition ι) (l:ℕ) (w:ℕ→ qbar) (C:ℝ) :
    ∃ B:ℝ,∀ n:ℕ,[NeZero n]→ 2 ≤ n →
      ∀ (s:Slot ι n) (H:ℝ),s.Controlled t C H →
      ∀ m:ℕ,(Fintype.card s.S:ℝ) ≤ m→ H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w):= by
  obtain ⟨c,hc,hτ⟩:= tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k:ℕ):log (Fintype.card (s.S × Fin k)) ≤ (m:ℝ) + k:= by
    by_cases hz:Fintype.card (s.S × Fin k) = 0
    · rw [hz,Nat.cast_zero,Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have hexp (x:ℝ):x ≤ exp x:= by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd:0 < log 2:= Real.log_pos (by norm_num)
  have hq:(1:ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he:= hlog (len m l)
  have eq:(len m l:ℝ) = 2 ^ l * m:= by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH,hlog m,he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m:ℝ) by positivity)]
end Slot
end OAT.Arc
end
end
end

-- Arc.RouteLabels
section
section
noncomputable section
namespace OAT.Arc.Family
open Curves Matrix Cover
variable {k α V:Type} [Field k] {L:Line k} {A:Cover L}
variable [Finite α] [DecidableEq α] {n m:ℕ} [NeZero m]
section
variable (F:Family A α V) (s:A.FrameSheet F.a α n m)
public def label (v:V) (z:Sol (RingHom.id k) A) (u:Sheet (Word α n) m) :
    s.E.Fiber (F.ι v) (F.mark v z) :=
  (s.label (F.b v) _).symm (F.pin v z,u)
@[simp] lemma pullFiber_label (v z u) :
    pullFiber s.proj (F.label s v z u) = F.pin v z :=
  s.pullFiber_label_symm ..
@[simp] lemma tag_label (v z u) :
    s.tag (F.b v) (F.label s v z u).val = u :=
  s.tag_label_symm ..
lemma pull_label (v z u) :
    pull s.proj (F.label s v z u).val = z.extend (F.ι v) :=
  congrArg Subtype.val (F.pullFiber_label ..)
end
namespace Route
variable {F:Family A α V} {t:Transition (Word α n)}
variable (R:F.Route t) (s:A.FrameSheet F.a α n m) {τ:GQ}
public abbrev Spot (z:Sol (RingHom.id k) A) :=
  s.E.Fiber R.ρ (R.ρ (A.z z))
public def view (h:t.valid τ) (z:Sol (RingHom.id k) A) :
    R.Spot s z ≃ s.E.Fiber (F.ι (R.low τ)) (F.mark (R.low τ) z) :=
  s.E.mapFiberOf (emb τ) (RingHom.ext (R.commute_low h)) (R.commute_low h _)
lemma view_apply (h:t.valid τ) (z q b) :
    (R.view s h z q).val b = emb τ (q.val b) :=
  s.E.mapFiberOf_apply ..
public def tag (z:Sol (RingHom.id k) A) (u:Sheet (Word α n) m) :
    R.Spot s z :=
  (s.E.mapFiberOf qbar.val.toRingHom (RingHom.ext R.commute_high) (R.commute_high _)).symm
    (F.label s R.high z u)
lemma tag_high (z u b) :
    ((R.tag s z u).val b:ℂ) = (F.label s R.high z u).val b :=
  s.E.mapFiberOf_symm_apply qbar.val.toRingHom
    (RingHom.ext R.commute_high) (R.commute_high (A.z z)) (F.label s R.high z u) b
lemma pull_tag (z u):pull s.proj (R.tag s z u).val = z.extend R.ρ:= by
  apply Sol.ext; intro a; apply Subtype.ext
  rw [pull_apply,tag_high,← pull_apply,pull_label]
  exact (R.commute_high _).symm
lemma view_tag (h:t.valid τ) {z e} (he:F.Reads R.high (R.low τ) τ z e)
    (u:Sheet (Word α n) m) :
    R.view s h z (R.tag s z u) =
      F.label s (R.low τ) z (e.orient τ m * u):= by
  have hc:Sol.Conj (liftGQ τ) (F.label s R.high z u).val
      (R.view s h z (R.tag s z u)).val:= by
    intro b
    rw [← R.tag_high,← coe_galRes,galRes_liftGQ,R.view_apply,emb_apply]
  have hp:pull s.proj (R.view s h z (R.tag s z u)).val = z.extend _:= by
    apply Sol.ext; intro a
    rw [pull_apply,view_apply,← pull_apply,pull_tag]
    exact R.commute_low h _
  apply Subtype.ext
  apply (s.bijective (F.b (R.low τ))).injective
  dsimp only
  rw [s.tag_conj (F.b R.high) _ hc,hp,pull_label,pull_label,tag_label,tag_label,he.orient]
  rfl
lemma tag_low (h:t.valid τ) {z e} (he:F.Reads R.high (R.low τ) τ z e) (u b) :
    emb τ ((R.tag s z u).val b) =
      (F.label s (R.low τ) z (e.orient τ m * u)).val b:= by
  rw [← R.view_tag s h he,view_apply]
variable (g:GK t.K)
lemma ρ_fixed (a):(g:GQ) (R.ρ a) = R.ρ a :=
  g.property ⟨_,R.ρ_mem a⟩
public def spotsPerm (z):Equiv.Perm (R.Spot s z) :=
  s.E.mapFiberOf (g:GQ).toAlgHom.toRingHom (RingHom.ext (R.ρ_fixed g)) (R.ρ_fixed g _)
lemma spotsPerm_apply (z q b):(R.spotsPerm s g z q).val b = (g:GQ) (q.val b) :=
  s.E.mapFiberOf_apply ..
lemma tag_gk {z e} (he:F.Reads R.high (R.low g) g z e) (u b) :
    (g:GQ) ((R.tag s z u).val b) = (R.tag s z (e.orient g m * u)).val b:= by
  apply Subtype.val_injective
  rw [tag_high]
  rw [← R.low_gk g]
  exact R.tag_low s (R.valid g) he u b
end Route
end OAT.Arc.Family
end
end
end

-- Curves.Paths.SheetBounds
section
section
noncomputable section
namespace OAT.Curves.FiniteLabels
open ArithmeticBridge Function Series
variable {k:Type} [Field k] {ι:k →+* ℂ} {L:Line k}
public def coverOf (B:FinEt k L.R):Cover L:= by
  letI:= Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier:= B,towerPoly:= .of_algebraMap_eq fun _ => rfl }
section Split
variable (x:Sol ι L.R)
public abbrev F (E:Cover L):= E.asFinEt.Fiber x
local instance finiteF (E:Cover L):Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm
public abbrev action (E:Cover L):Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt
lemma splits (E T:Cover L) (f:F x T→ Equiv.Perm (F x E))
    (h:∀ γ u i,action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T:= by
  let:= Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u,rfl⟩:= (T.fiberOfSol x).surjective t
    intro i j e
    have:u.comp (g i) = u.comp (g j):= (E.fiberOfSol x).injective e
    rw [hg,hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x
lemma regular {G:Type} [Group G] (T:Cover L) (e:F x T ≃ G)
    (h:∀ γ,∃ g:G,∀ u,e (action x T γ u) = g * e u) :
    T.Regular:= by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g,hg⟩:= h γ
    apply e.injective
    simp [hg]
  · have:Nonempty (F x T):= ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'
lemma closure_exists (E:Cover L) :
    ∃ T:Cover L,T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range:= by
  let G:= (action x E).range
  let π:= (action x E).rangeRestrict
  have lc:IsLocallyConstant π:= by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r:= MulAction.toPermHom G G
  obtain ⟨B,e,h⟩:= realize x (r.comp π) (lc.comp r)
  let T:= coverOf B
  change F x T ≃ G at e
  change ∀ γ u,e (action x T γ u) = π γ * e u at h
  refine ⟨T,regular x T e (fun γ => ⟨_,h γ⟩),splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl
end Split
noncomputable local instance _linst_43f3_finiteF_1:∀ {k:Type} [inst:Field.{0} k] {ι:RingHom.{0,0} k ℂ} {L:OAT.Curves.Line k} (x:OAT.Sol.{0,0,0} ι L.R) (E:OAT.Curves.Cover L),Finite.{1} (OAT.Curves.FiniteLabels.F x E):= @_root_.OAT.Curves.FiniteLabels.finiteF
section Wreath
variable (x:Sol ι L.R)
lemma wreath {G:Type} [Group G] [Finite G]
    (A E:Cover L) (π:A →ₐ[L.R] E) (tag:E.Pt ι→ G)
    (bij:Bijective fun u => (Cover.pull π u,tag u))
    (act:∀ g,∃ φ:E →ₐ[L.R] E,∀ u:E.Pt ι,
      Cover.pull π (Cover.pull φ u) = Cover.pull π u ∧ tag (Cover.pull φ u) = tag u * g) :
    Nat.card (action x E).range ≤ A.deg.factorial * Nat.card G ^ A.deg:= by
  let p:F x E→ F x A:= fun u => u.comp π
  let t:F x E→ G:= fun u => tag (E.asFinEt.point u)
  have pt (T:Cover L):Injective (T.asFinEt.point (x:=x)):= by
    intro u v e
    exact (T.asFinEt.fiberEquiv x).symm.injective (Subtype.ext e)
  have ext (u v:F x E) (h:p u = p v) (k:t u = t v):u = v:= by
    have eq:E.asFinEt.point u = E.asFinEt.point v :=
      bij.1 (Prod.ext (congrArg A.asFinEt.point h) k)
    exact pt _ eq
  have h₀ (i:F x A):∃ u,p u = i ∧ t u = 1:= by
    obtain ⟨w,hw⟩:= bij.2 (A.asFinEt.point i,1)
    have e:Cover.pull π w = A.asFinEt.point i:= congrArg Prod.fst hw
    refine ⟨⟨w.toRingHom,fun b => ?_⟩,pt _ e,congrArg Prod.snd hw⟩
    rw [← π.commutes]
    exact (DFunLike.congr_fun e _).trans (i.commutes b)
  choose u₀ pu tu using h₀
  choose γ hy using fun g:(action x E).range => g.property
  let r g:= (action x A (γ g),fun i => t (g.val (u₀ i)))
  have inj:Injective r:= by
    intro g h e
    have rr (i):g.val (u₀ i) = h.val (u₀ i):= by
      refine ext _ _ ?_ (congrFun (congrArg Prod.snd e) i)
      rw [← hy,← hy]
      change ((et x).act E.asFinEt _ _).comp π = ((et x).act E.asFinEt _ _).comp π
      rw [← (et x).natural (D:=A.asFinEt),← (et x).natural (D:=A.asFinEt)]
      exact DFunLike.congr_fun (congrArg Prod.fst e) _
    apply Subtype.ext
    refine Equiv.ext fun v => ?_
    obtain ⟨φ,hφ⟩:= act (t v)
    let w:= u₀ (p v)
    have hw:w.comp φ = v:= by
      have f:= hφ (E.asFinEt.point w)
      have wt:t w = 1:= tu _
      exact ext _ _ ((pt A (a₁:=p (w.comp φ)) (a₂:=p w) f.1).trans (pu _))
        (f.2.trans (show t w * t v = t v by rw [wt,one_mul]))
    rw [← hw,← hy,← hy]
    change (et x).act E.asFinEt _ _ = (et x).act E.asFinEt _ _
    rw [(et x).natural (B:=E.asFinEt),(et x).natural (B:=E.asFinEt)]
    change (action x E _ w).comp φ = (action x E _ w).comp φ
    rw [hy,hy,rr]
  have perm:Nat.card (Equiv.Perm (F x A)) = (Nat.card (F x A)).factorial:= by
    classical
    let:= Fintype.ofFinite (F x A)
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Nat.card_eq_fintype_card]
  simpa [perm,Nat.card_prod,Nat.card_fun,A.card_asFinEt_fiber x] using
    Nat.card_le_card_of_injective r inj
end Wreath
variable {α:Type} [Finite α] [DecidableEq α] {n m:ℕ} [NeZero m]
lemma card_mat:Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2):= by
  have h:= Nat.card_le_card_of_injective (Units.val:GroupMat α n m→ _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n→ Word α n→ ZMod m) at h
  simpa [Nat.card_fun,← pow_mul,pow_two] using h
variable [NumberField k] [CurveComponents]
lemma PathTag.split {a:Sol (RingHom.id k) L.R} {B:FinEt k L.R}
    (s:PathTag a α n m B) (b:PathBasis (Sol ι L.R) α) :
    ∃ T:Cover L,T.Regular ∧ (coverOf B).SplitBy T ∧
      T.deg ≤ m ^ (Nat.card (Word α n) ^ 2):= by
  let x:= a.extend ι
  obtain ⟨T,h,r,d⟩:= closure_exists x (coverOf B)
  refine ⟨T,h,r,d.trans_le (le_trans ?_ card_mat)⟩
  change Nat.card (perm x B).range ≤ _
  choose γ hy using fun g:(perm x B).range => g.property
  choose p hp using fun g => exists_match a (γ g)
  refine Nat.card_le_card_of_injective (fun g => mat a n m b b (loop (p g))) ?_
  intro g h e
  refine Subtype.ext (Equiv.ext fun u => (s.label b x).injective
    (Subtype.ext (coeff_injective ?_)))
  rw [← hy,← hy,← hp g B,← hp h B]
  beta_reduce at e
  exact (s.rule b b (loop (p g)) u).trans (by rw [e]; exact (s.rule b b (loop (p h)) u).symm)
namespace FrameTag
variable {A:Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] {a:Sol (RingHom.id k) A}
    {B:FinEt k A}
lemma shift (s:FrameTag a α n m B) (b:PathBasis (Sol ι A) α)
    (g:GroupMat α n m) :
    ∃ φ:B →ₐ[A] B,∀ y u,s.label b y (u.comp φ) = s.label b y u * g:= by
  let x:= a.extend ι
  let l:= s.label b x
  let f:= fun u => l.symm (l u * g)
  have hf u:s.label b x (f u) = l u * g:= l.apply_symm_apply _
  obtain ⟨φ,hφ⟩:= full x B B f (by
    intro γ u
    obtain ⟨p,hp⟩:= exists_match a γ
    rw [← hp B]
    change (loop p).act B (f u) = f ((loop p).act B u)
    apply (s.label b x).injective
    rw [s.rule,hf,hf]
    unfold l
    rw [s.rule,mul_assoc])
  refine ⟨φ,fun y u => ?_⟩
  let p:ProPath x y:= .of (b.refPath _ _)
  let q:Arrow x y:= ⟨1,x,.one x,p⟩
  obtain ⟨u,rfl⟩:= (B.tr p).surjective u
  rw [← FinEt.tr_comp]
  change s.label b y (q.act B (u.comp φ)) = s.label b y (q.act B u) * g
  rw [s.rule,s.rule,hφ,hf,← mul_assoc]
end FrameTag
omit [Finite α] [DecidableEq α] [NumberField k] [CurveComponents] in
private lemma connected_spectrum (A:Cover L) (b:PathBasis (A.Pt ι) α)
    (x:A.Pt ι):ConnectedSpace (PrimeSpectrum A):= by
  refine { toNonempty:= PrimeSpectrum.nonempty_iff_nontrivial.mpr
             x.toRingHom.domain_nontrivial
           toPreconnectedSpace:= preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
  obtain ⟨e,he,rfl⟩:= PrimeSpectrum.isClopen_iff.mp hS
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h|h
  · have:e = 0:= A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he,h,map_zero]
    simp [this]
  · have:e = 1:= A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he,h,map_one]
    simp [this]
variable [ProGalois]
lemma frameSheet (A:Cover L) (b:PathBasis (A.Pt ι) α)
    (a:Sol (RingHom.id k) A) :
    Nonempty (A.FrameSheet a α n m):= by
  have:= connected_spectrum A b (a.extend ι)
  obtain ⟨B,⟨s⟩⟩:= exists_frameTag a n m b
  let:= Algebra.compHom B (algebraMap L.R A)
  let:IsScalarTower L.R A B:= .of_algebraMap_eq fun _ => rfl
  let:IsScalarTower k L.R B:= .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply k A B x).trans (by
      rw [IsScalarTower.algebraMap_apply k L.R A x]; rfl)
  let D:FinEt k L.R:= {
    carrier:= B
    etale:= .comp _ A _
    finite:= .trans A _
  }
  let E:= coverOf D
  let π:A →ₐ[L.R] E:= IsScalarTower.toAlgHom L.R A B
  refine ⟨{
    E:= E
    proj:= π
    tag c:= s.tag c
    bijective c:= s.bijective c
    tag_tr c:= fun p => s.tag_tr c p
    tag_conj c d:= fun h => s.tag_conj c d h
    split:= ?_
  }⟩
  let x:= A.res (a.extend ι)
  obtain ⟨T,r,h,d⟩:= closure_exists x E
  refine ⟨T,r,h,d.trans_le ((wreath x A E π (s.tag b) (s.bijective b) ?_).trans ?_)⟩
  · intro g
    obtain ⟨φ,hφ⟩:= s.shift b g
    refine ⟨(φ.restrictScalars L.R:B →ₐ[L.R] B),fun u => ?_⟩
    let u:Sol ι B:= u
    let v:= u.comp (φ.restrictScalars k)
    have e:B.proj ι v = B.proj ι u:= Sol.ext fun a => congrArg _ (φ.commutes a)
    refine ⟨e,?_⟩
    have aux (y) (hy:B.proj ι v = y) :
        s.tag b v = s.label b y (B.fiberEquiv _ ⟨v,hy⟩):= by
      subst y
      rfl
    exact (aux _ e).trans (hφ _ (B.fiberEquiv _ ⟨u,rfl⟩))
  · rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mat _)
namespace PathTag
variable {a:Sol (RingHom.id k) L.R} {B:FinEt k L.R}
    (s:PathTag a α n m B)
include s
omit [NumberField k] in
lemma regular_at {K:Type} [Field K] [IsAlgClosed K]
    (σ:k →+* K) (τ:K →+* ℂ)
    (b:PathBasis (Sol (τ.comp σ) L.R) α) :
    ((coverOf B).map σ).Regular:= by
  let M:= L.map σ
  let E:Cover M:= (coverOf B).map σ
  let d:= (coverOf B).change σ
  let φ:= d.line.hom
  let f:C(Sol τ M.R,Sol (τ.comp σ) L.R) :=
    ⟨d.line.isChange.sol τ,(Sol.continuous_iff _).mpr (fun t => Sol.continuous_apply (φ t))⟩
  let x:Sol τ M.R:= (d.line.isChange.sol τ).symm (a.extend _)
  let e:F x E ≃ B.Fiber (f x):= d.isChangeR.sol x.toRingHom
  refine regular x E (e.trans (s.label b (f x))) ?_
  intro γ
  obtain ⟨p,h⟩:= perm_as_tr x γ
  refine ⟨b.proLabel (ZMod m) n (p.map f),fun u => ?_⟩
  rw [action,h E.asFinEt,Equiv.trans_apply,Equiv.trans_apply,← s.tr]
  exact congrArg _ (Sol.ext fun z => (E.asFinEt.tr_natural B f φ (fun _ _ => rfl)
    d.toRingHom d.map_L p u (e u) (fun _ => rfl) z).symm)
omit [NumberField k] in
lemma regular_all (b:PathBasis (Sol ι L.R) α)
    {K:Type} [Field K] [IsAlgClosed K] (σ:k →+* K) :
    ((coverOf B).map σ).Regular:= by
  let σ₀:= algebraMap k (AlgebraicClosure k)
  have r:((coverOf B).map σ₀).Regular:= by
    let:= ι.toAlgebra
    let τ:AlgebraicClosure k →ₐ[k] ℂ:= IsAlgClosed.lift
    exact s.regular_at σ₀ τ.toRingHom
      ((show ι = τ.toRingHom.comp σ₀ from RingHom.ext (fun z => (τ.commutes z).symm)) ▸ b)
  let:= σ.toAlgebra
  let τ:AlgebraicClosure k →ₐ[k] K:= IsAlgClosed.lift
  have c:σ = τ.toRingHom.comp σ₀:= RingHom.ext (fun z => (τ.commutes z).symm)
  let d:Line.Change τ.toRingHom (L.map σ₀) (L.map σ):= by
    rw [c,← L.map_map]
    exact Line.change ..
  let f:= ((coverOf B).map σ₀).changeTo d
  let g:= (f.comp ((coverOf B).change σ₀)).ofEq c.symm
  exact (r.change f).change (.ofEquiv (g.compare ((coverOf B).change σ)))
end PathTag
lemma pathSheet (b:PathBasis (Sol ι L.R) α) (a:Sol (RingHom.id k) L.R) :
    Nonempty (L.PathSheet a α n m):= by
  obtain ⟨B,⟨s⟩⟩:= exists_pathTag a n m b
  exact ⟨{
    E:= coverOf B
    label c:= s.label c
    label_tr c:= fun p u => s.tr c p u
    label_conj c d:= fun h => s.conj c d h
    regular σ:= s.regular_all b σ
    split:= s.split b
  }⟩
end OAT.Curves.FiniteLabels
namespace OAT.Curves
theorem Cover.FrameSheets.assemblyStep [CurveComponents] [ProGalois] :
    Cover.FrameSheets where
  nonempty b a _ _:= FiniteLabels.frameSheet _ b a
theorem Line.PathSheets.assemblyStep [CurveComponents] [ProGalois] :
    Line.PathSheets where
  nonempty b a _ _:= FiniteLabels.pathSheet b a
end OAT.Curves
end
end
end

-- Arc.Scene
section
section
noncomputable section
namespace OAT.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm
variable {ι J:Type} [DecidableEq ι] [Fintype ι]
variable {gr:ι→ ℕ} {C H:ℝ}
lemma analytic_entries {f:ℂ→ GL ι ℂ} {x:ℂ}
    (hf:∀ i j,AnalyticAt ℂ (fun z => (f z).val i j) x)
    (v):AnalyticAt ℂ (fun z => glEntries (f z) v) x:= by
  rcases v with ⟨_|_,i,j⟩
  · exact hf i j
  · exact analyticAt_GL_inv f hf i j
lemma analytic_run {f:ℂ→ GL ι ℂ} {x:ℂ}
    (hf:∀ i j,AnalyticAt ℂ (fun z => (f z).val i j) x)
    (p:Poly ι J) (i j) :
    AnalyticAt ℂ (fun z => run p (f z) i j) x:= by
  simp_rw [run_apply]
  exact .aeval_mvPolynomial (analytic_entries hf) _
lemma taylorSeries_run {f:ℂ→ GL ι ℂ} {x:ℂ}
    (hf:∀ i j,AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F:GL ι (PowerSeries ℂ)}
    (he:∀ v,taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p:Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j:= by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf),funext he]
variable {d:ℕ} [Fintype J] [DecidableEq J] {p:Poly ι J}
lemma Test.small_run (hp:Test gr d p)
    {g:GL ι ℂ} {u:ℝ} (hu:0 ≤ u) (hg:MatSmall u g.val) (hg':MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g):= by
  have he:∀ v,‖glEntries g v‖ ≤ exp u:= by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb:= Real.one_le_exp hu
  intro i j
  rw [run_apply,MvPolynomial.aeval_def,Real.exp_add,Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]
namespace Terrain
variable {A:Finset ℂ} {S:Type} [Fintype S] {T:Terrain ι S A}
variable {x y:U A}
public def test (T:Terrain ι S A) (p:Poly ι J):Wreath T.F S J where
  chart:= T.chart
  act:= T.act
  block q i:= run p (T.tr q i)
namespace Moderate
variable (h:T.Moderate gr C H)
include h
lemma tr_inv (q:πpath x y) (i) :
    T.tr q.symm (T.act q i) = (T.tr q i)⁻¹:= by
  rw [eq_inv_iff_mul_eq_one,← h.trans_tr,Path.Homotopic.Quotient.trans_symm,h.refl_tr]
lemma analytic_inv (x u i j) :
    AnalyticAt ℂ (fun z => (T.localMat x u z)⁻¹.val i j) (x:ℂ) :=
  analyticAt_GL_inv _ (h.analytic x u) i j
lemma test_sound (hp:Test gr d p):(T.test p).Sound where
  refl:= h.refl
  trans:= h.trans
  refl_block x i:= by simp [test,h.refl_tr,hp.one]
  trans_block q q' i:= by
    simp only [test]
    rw [h.trans_tr,hp.mul _ _ (h.upper _ _) (h.upper _ _)]
  analytic_chart x s i:= h.analytic_write x i s
  analytic_block x i:= analytic_run (h.analytic x i) p
  analytic_chart_rev:= h.analytic_read
  analytic_block_rev x i a b:= by
    simp only [test,h.tr_inv]
    exact analytic_run (h.analytic_inv x i) p a b
lemma block_small (hp:Test gr d p) {r:ℝ} (hr:1 ≤ r) (hC:0 ≤ C)
    (he:Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i):= by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv,direct_symm]
  exact h.tr_small _ hr he.symm
end Moderate
end Terrain
namespace Slot.Scene
variable {n:ℕ} [NeZero n] {t:Transition ι} {s:Slot ι n} {h h':Hol ι}
    {σ:GQ} {R δ:ℝ} {l:ℕ} {w:ℕ→ qbar}
variable (P:s.Scene t h h' σ R δ l w C H)
public def D (p:Poly ι J):= (P.T.test p).display
lemma sound (hp:Test t.grade d p):(P.D p).Sound :=
  (P.moderate.test_sound hp).display
public def ins (p:Poly ι J):Matrix (s.S × J) (Sheet ι n × J) ℂ :=
  (P.D p).ins (Prod.map P.a id)
public def out (p:Poly ι J):Matrix (Sheet ι n × J) (s.S × J) ℂ :=
  (P.D p).out (Prod.map P.b id)
lemma page (hp:Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h):= by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted,glEntries_map]; exact P.hol u v) p
lemma scan (hp:Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'):= by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test,P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted,glEntries_map]; exact P.hol' u v) p
lemma full_gate (hp:Test t.grade d p) (m:ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ):= by
  rw [ins,out,(P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp,P.page hp,map_sandwich_gate,wrap_def,funext P.base]
public def thru (p:Poly ι J) (q:πpath P.x P.y):Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  ((P.D p).move q).submatrix (Prod.map P.b id) (Prod.map P.a id)
lemma out_transfer_ins (hp:Test t.grade d p) (q:πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target
section
omit [DecidableEq J]
variable (p) in
lemma thru_apply (q:πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl
lemma thru_of_match (p:Poly ι J) {q:πpath P.x P.y} {g:GL ι ℤ}
    (hm:P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g:= by
  ext i j
  simp only [thru_apply,hm.update,hm.matrix]
  rfl
lemma thru_moves (p:Poly ι J) (q:πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ,P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g:= by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply,if_neg (e _ _)]
    rfl
  · exact Or.inr ⟨_,hg,hm,P.thru_of_match p hm⟩
end
lemma thru_target (hp:Test t.grade d p) (hσ:σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target:= by
  rw [P.out_transfer_ins hp,P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)
section
omit [DecidableEq J]
lemma ins_small (p:Poly ι J):MatSmall (H + C * R) (P.ins p):= by
  have hx:InCore R P.x:= P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx':= hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _
lemma out_small (p:Poly ι J):MatSmall (H + C * R) (P.out p):= by
  have hy:InCore R P.y:= P.traces.target ▸ P.chain.inCore le_rfl
  have hy':= hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _
end
lemma growth (hp:Test t.grade d p) {r b:ℝ}
    (hr:R ≤ r) (hC:1 ≤ C) (hH:0 ≤ H) (hd:1 ≤ (d:ℝ))
    (hb:8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J):ℝ) ≤ exp b ∧
    (∀ {x y},Edge (exp r) x y→ MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p):= by
  have hs:= Nat.cast_nonneg (α:= ℝ) (Fintype.card s.S)
  have hr':= P.geom.one_le.trans hr
  have hcr:= one_le_mul_of_one_le_of_one_le hC hr'
  have h₁:= le_mul_of_one_le_right (by positivity:(0:ℝ) ≤ d) hcr
  have h₂:= le_mul_of_one_le_left (by positivity:0 ≤ C * r) hd
  have hcard:(Fintype.card (s.S × J):ℝ) ≤ exp (Fintype.card s.S + d):= by
    rw [Fintype.card_prod,Nat.cast_mul,Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog:log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d:= by
    by_cases hz:Fintype.card (s.S × J) = 0
    · rw [hz,Nat.cast_zero,Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio:H + C * R ≤ b:= by
    linarith only [hb,hs,hH,hcr,h₂,mul_le_mul_of_nonneg_left hr (by positivity:0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb,hs,hH,hd,h₁])),?_,
    (P.ins_small p).mono hio,(P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card,← ((P.D p).chart x).card]
  linarith only [hlog,hb,hH,hs,hd,h₁,h₂]
end Slot.Scene
end OAT.Arc
end
end
end

-- Arc.RouteScene
section
section
noncomputable section
namespace OAT.Arc.Family
open Curves Matrix Cover
variable {k α V:Type} [Field k] {L:Line k} {A:Cover L}
variable [Finite α] [DecidableEq α] {n m:ℕ} [NeZero m]
open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)
public def EdgeBound (F:Family A α V) (n:ℕ) (v:V) (C:ℝ):Prop :=
  ∀ {x y:U (L.poles (F.ι v))} {r} (u:A.Fiber (F.ι v) x),
    1 ≤ r→ Edge (exp r) x y →
      MatSmall (C * r) (holMat F.ω n (A.lift (direct x y) u)).val
lemma eventually_edgeBound (F:Family A α V) (n) (v) :
    ∀ᶠ C:ℕ in atTop,F.EdgeBound n v C:= by
  obtain ⟨c,hc⟩:= A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h:2 ≤ exp r:= by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)
namespace Route
variable {F:Family A α V} {t:Transition (Word α n)}
variable (R:F.Route t) (s:A.FrameSheet F.a α n m) {τ:GQ}
public def centers:Finset qbar:= {R.ρ (A.z R.x),R.ρ (A.z R.y)}
lemma source_ne:L.d.eval (A.z R.x) ≠ 0:= (A.eval_isUnit R.x).ne_zero
variable (T:s.E.Transfer) {C H:ℝ}
public abbrev Tame (C H:ℝ) :=
  T.Bound R.ρ (A.z R.x) R.centers m C H
public def slot:Slot (Word α n) m where
  S:= R.Spot s R.x
  write:= Matrix.of fun i u => T.series true (R.tag s R.x u).val i.val
  read:= Matrix.of fun u i => T.series false (R.tag s R.y u).val i.val
lemma slot_card:Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m):= by
  have hs:= s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high),Nat.card_eq_fintype_card] at hs
  exact hs
lemma slot_controlled (hc:(A.deg:ℝ) ≤ C) (ht:R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card:= by rw [slot_card,Nat.cast_mul]; gcongr
  height_write l:= by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l:= by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _,fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩
variable (h:t.valid τ)
public def terrain (h:t.valid τ) :
    Terrain (Word α n) (R.slot s T).S (L.poles (F.ι (R.low τ))) where
  F x:= s.E.Fiber (F.ι (R.low τ)) x
  chart:= T.chart (R.view s h R.x)
  act p:= s.E.monodromy p
  tr p u:= holMat F.ω n (A.lift p (pullFiber s.proj u))
lemma moderate (ht:R.Tame s T C H) (he:F.EdgeBound n (R.low τ) C) :
    (R.terrain s T h).Moderate t.grade C H where
  refl:= s.E.monodromy_refl
  trans p q:= Equiv.ext (s.E.monodromy_trans p q)
  refl_tr x u:= by
    simp only [terrain,lift_refl,holMat_cast,holMat_refl]
  trans_tr p q u:= by
    change holMat F.ω n (A.lift _ (pullFiber s.proj u)) =
      holMat F.ω n (A.lift q (pullFiber s.proj (s.E.monodromy p u))) * holMat F.ω n (A.lift p _)
    erw [lift_trans,holMat_cast,holMat_trans,← monodromy_pull]
  upper p u:= by rw [R.grade]; exact F.holMat_tri _ _
  analytic_write x u i:= T.analytic_K_direct true x u (R.view s h _ i).val
  analytic_read x u i:= T.analytic_K_direct false x u (R.view s h _ i).val
  analytic x u:= A.analytic_forward F.ω n x (pullFiber s.proj u) (by simp)
  chart_small hr hx:= ht.chart_small rfl (R.view s h _) (zero_le_one.trans hr) hx
  tr_small u:= he (pullFiber s.proj u)
omit [NeZero m] in
lemma transportGL_cast {v:V} {x y x' y':A.Pt (F.ι v)}
    (p:πpath x y) (hx:x' = x) (hy:y' = y) (a) :
    (F.b v).transportGL (ZMod m) n (F.b v) a (p.cast hx hy) =
    (F.b v).transportGL (ZMod m) n (F.b v) a p:= by
  subst x' y'; simp
public def entrance (τ:GQ) (z:Sol (RingHom.id k) A) (e:Endpoint (Word α n))
    (u:Sheet (Word α n) m) :=
  F.label s (R.low τ) z (e.orient τ m * u)
variable (p:πpath (F.mark (R.low τ) R.x) (F.mark (R.low τ) R.y))
section
variable [Curves.Perfect] [CurveTopo]
lemma matches_projection
    (q:πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _))
    (hq:q.map (A.projC _) = p) :
    (R.terrain s T h).Match (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p
      (F.transport n _ q):= by
  have hs:q.map (A.projC _) = p.cast rfl rfl:= by simpa using hq
  have hl:= A.lift_unique p (F.pin _ _) (F.pin _ _) q hs
  have hm:= A.monodromy_eq p (F.pin _ _) (F.pin _ _) q hs
  constructor
  · intro u
    change holMat F.ω n (A.lift p (pullFiber s.proj (F.label s _ R.x _))) = _
    erw [pullFiber_label,hl,holMat_cast]
    exact (R.dR_transport h q).symm
  · intro u' u
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) ↔ _
    rw [← (s.label (F.b (R.low τ)) _).injective.eq_iff,
      FrameSheet.label_apply,FrameSheet.label_apply,
      ← monodromy_pull,FrameSheet.tag_monodromy_same,pullFiber_label,pullFiber_label,
      tag_label,tag_label,hl,Prod.mk.injEq,and_iff_right hm.symm]
    erw [transportGL_cast (F:= F) (n:= n) (m:= m) q _ _ _]
    rw [Transition.step,transport,PathBasis.map_transportGL,mul_assoc,mul_assoc,
      eq_inv_mul_iff_mul_eq]
lemma matches_or :
     (∀ u' u,R.entrance s τ R.y t.dst u' ≠
        (R.terrain s T h).act p (R.entrance s τ R.x t.src u)) ∨
      ∃ g ∈ t.moves τ,(R.terrain s T h).Match
        (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p g:= by
  by_cases he:A.monodromy p (F.pin _ R.x) = F.pin _ R.y
  · let q:= (A.lift p (F.pin _ R.x)).cast rfl (congrArg Subtype.val he.symm)
    right
    refine ⟨_,R.moves h q,R.matches_projection s T h p q ?_⟩
    change q.map _ = _
    dsimp only [q]
    rw [Path.Homotopic.Quotient.map_cast,proj_lift,Path.Homotopic.Quotient.cast_cast]
    change p.cast rfl rfl = p
    simp
  · left
    intro u' u e
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) at e
    have:= congrArg (pullFiber s.proj) e.symm
    rw [← monodromy_pull,pullFiber_label,pullFiber_label] at this
    exact he this
end
lemma taylor_local (z e u v) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries ((R.terrain s T h).localMat _ (R.entrance s τ z e u) w) v) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) v):= by
  change taylorSeries _
    (fun w => glEntries (A.forward F.ω n _ (pullFiber s.proj (F.label s _ z _)) w) v) = _
  rw [pullFiber_label]
  exact R.taylor_forward h z v
lemma taylor_write (i u) :
    taylorSeries (F.mark (R.low τ) R.x)
      ((R.terrain s T h).localWrite _ (R.entrance s τ R.x t.src u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).write i u) :=
  (T.taylor_K_direct true _ _ _).trans (T.map_series_of (emb τ) true _ _ _ _
    (R.tag_low s h (R.src h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
lemma taylor_read (u i) :
    taylorSeries (F.mark (R.low τ) R.y)
      ((R.terrain s T h).localRead _ (R.entrance s τ R.y t.dst u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).read u i) :=
  (T.taylor_K_direct false _ _ _).trans (T.map_series_of (emb τ) false _ _ _ _
    (R.tag_low s h (R.dst h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
public def linePath (v):πpath (F.mark v R.x) (F.mark v R.y) :=
  (R.γ v).map (A.projC _)
public def scene [Curves.Perfect] [CurveTopo] (h:t.valid τ)
    (ht:R.Tame s T C H) (he:F.EdgeBound n (R.low τ) C)
    {B δ:ℝ} (hg:Geometry (L.poles (F.ι (R.low τ))) B)
    {l:ℕ} {w:ℕ→ qbar} {z:ℕ→ U (L.poles (F.ι (R.low τ)))}
    (hw:∀ i,emb τ (w i) = z i) (hc:Chain B δ l z)
    (hz:Traces (R.linePath (R.low τ)) l z) :
    (R.slot s T).Scene t (R.hol R.x) (R.hol R.y)⁻¹ τ B δ l w C H where
  A:= _
  geom:= hg
  T:= R.terrain s T h
  moderate:= R.moderate s T h ht he
  x:= _
  y:= _
  a:= R.entrance s τ R.x t.src
  b:= R.entrance s τ R.y t.dst
  z:= z
  chain:= hc
  base:= hw
  path:= _
  traces:= hz
  target e:= by
    have hg':t.target = F.transport n (R.low τ) (R.γ _):= by rw [R.target,e,low_one]
    rw [hg']
    exact R.matches_projection s T h _ _ rfl
  moves p:= R.matches_or s T h p
  write:= R.taylor_write s T h
  read:= R.taylor_read s T h
  hol:= R.taylor_local s T h R.x t.src
  hol' u v:= by
    simp only [glEntries_inv]
    exact R.taylor_local s T h R.y t.dst u _
end Route
end OAT.Arc.Family
end
end
end

-- Arc.Short
section
section
noncomputable section
namespace OAT.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator
variable {ι:Type} [DecidableEq ι] [Fintype ι]
namespace Terrain.Moderate
variable {gr:ι→ ℕ} {C H R:ℝ}
variable {A:Finset ℂ} {S:Type} [Fintype S] {T:Terrain ι S A}
variable {x y:U A} {q:πpath x y} {N:ℕ}
private lemma tr_list (h:T.Moderate gr C H) (hR:1 ≤ R)
    (hq:Short R N q) (u:T.F x) :
    ∃ l:List (Matrix ι ι ℂ),l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l,M.BlockUnitriangular gr ∧ MatSmall (C * R) M:= by
  induction hq with
  | refl =>
    exact ⟨[],rfl,by rw [h.refl_tr]; rfl,by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l,hl,hq,hb⟩:= ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l,by simp [hl],by simp [hq],?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper ..,h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM
private def trBound (ι:Type) [Fintype ι] (C R:ℝ) (N:ℕ):ℝ :=
  Fintype.card ι * (1 + N * (Fintype.card ι * exp (C * R))) ^ Fintype.card ι
private lemma tr_le (h:T.Moderate gr C H) (hR:1 ≤ R)
    (hq:Short R N q) (u:T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N:= by
  obtain ⟨l,hl,e,hb⟩:= h.tr_list hR hq u
  rw [← e,trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)
end Terrain.Moderate
open Terrain.Moderate
private lemma isSmall_of_le {g:GL ι ℤ} {b:ℕ}
    (h:‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h':‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g:= by
  intro v
  have e:‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b:= by
    rcases v with ⟨_|_,i,j⟩
    · exact (entry_le_opNorm _ i j).trans h
    · exact (entry_le_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α:= ℝ)]
  simpa [glEntries_map] using e
private lemma norm_three {B M:ℝ} {L R T:GL ι ℂ}
    (hL:‖L.val‖ ≤ B) (hR:‖R.val‖ ≤ B) (hT:‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B:= by
  have hB:= (norm_nonneg _).trans hL
  have hM:= (norm_nonneg _).trans hT
  rw [Units.val_mul,Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)
lemma eventually_matches_small {t:Transition ι}
    (ht:{g | ∃ σ,t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D:ℝ) (hR:1 ≤ R) :
    ∀ᶠ c:ℕ in atTop,∀ b:ℕ,2 ≤ b →
      ∀ {S:Type} [Fintype S] {A H} {T:Terrain ι S A} (_:T.Moderate t.grade C H)
        {x y} {n:ℕ} [NeZero n] {a:Sheet ι n→ T.F x} {a':Sheet ι n→ T.F y}
        {p:πpath x y} {σ} (_:t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p→ T.Match a a' t σ p g→ IsSmall (b^c) g:= by
  obtain ⟨B,hB⟩:= (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow:PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x):= by
    unfold trBound
    exact ((PowBound.const B).mul ((PowBound.const _).mul
      (((PowBound.const 1).add (((((PowBound.const D).mul PowBound.arg).pow 20).ceil).mul
        (PowBound.const _))).pow _))).mul (PowBound.const B)
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs,hs'⟩:= max_le_iff.mp (hB ⟨_,⟨σ,hσ,.inl rfl⟩,rfl⟩)
  obtain ⟨hd,hd'⟩:= max_le_iff.mp (hB ⟨_,⟨σ,hσ,.inr rfl⟩,rfl⟩)
  specialize hc (b:ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq:GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ:= by
    rw [hm.matrix,Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← h.tr_inv,← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc
end OAT.Arc
end
end
end

-- Arc.Available
section
section
noncomputable section
open Filter
namespace OAT.Curves.Continuation
lemma HasModel.widen_span {X Y:Type*} [Fintype Y] [DecidableEq Y]
    {m n:ℕ} {h p r j:ℝ} {S S':Set (Matrix X Y ℂ)} {d:ℂ} {g:Matrix X Y ℂ}
    {F:Matrix (X × Fin m) (Y × Fin n) ℂ}
    (hf:HasModel h p r j S d g F) (hs:S ⊆ Submodule.span ℂ S') :
    HasModel h p r j S' d g F:= by
  obtain ⟨h1,h2,M,h3,h4⟩:= hf
  exact ⟨h1,h2,M,mem_allowed_iff.mpr fun i k =>
    (Submodule.span_le.mpr hs) (mem_allowed_iff.mp h3 i k),h4⟩
end OAT.Curves.Continuation
namespace OAT.Arc
open Matrix MatrixApprox Curves Kernel Continuation
open scoped Classical
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {t:Transition ι}
lemma Light.mono {h:Hol ι} {c c':ℕ} (hh:Light t c h) (hle:c ≤ c') :
    Light t c' h where
  upper:= hh.upper
  constant:= hh.constant
  inField:= hh.inField
  height N:= (hh.height N).trans (by gcongr)
private lemma scale (Q:Prop) {D:ℝ} (hD:1 ≤ D) {C:ℕ} (hC:1 ≤ (C:ℝ))
    (t:Transition ι) :
    ∀ᶠ c:ℕ in atTop,∀ (n a:ℕ) [NeZero n] (_:2 ≤ n) (_:2 ≤ a)
      (s:Slot ι n) (H:ℝ) (_:1 ≤ H) (_:Q→ H ≤ (n:ℝ)^C)
      (_:s.Controlled t C H),
      ∃ e:ℕ,(Q→ e = 0) ∧ ∀ m:ℕ,e ≤ m →
        ∀ b d:ℕ,2 ≤ b→ b ≤ a→ 1 ≤ d→ (n*a)^c * d ≤ m →
        let r:= (D * b)^20
        (Fintype.card s.S:ℝ) ≤ m ∧ H ≤ m ∧ r ≤ m ∧
        8 * (H + Fintype.card s.S + d * (C * r)) ≤ m / r:= by
  let f:= Fintype.card ι * Fintype.card ι
  let r (x:ℝ):= (D*x)^20
  have h₁:PowBound (fun x => (24 * x^C) * r x) (fun x => x):= by
    unfold r; exact ((PowBound.const 24).mul (PowBound.arg.pow C)).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₂:PowBound (fun x => (24 * (C * x^f)) * r x) (fun x => x):= by
    unfold r; exact ((PowBound.const 24).mul ((PowBound.const (C:ℝ)).mul (PowBound.arg.pow f))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₃:PowBound (fun x => (24 * (C * r x)) * r x) (fun x => x):= by
    unfold r; exact ((PowBound.const 24).mul ((PowBound.const (C:ℝ)).mul (((PowBound.const D).mul PowBound.arg).pow 20))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  filter_upwards [h₁.bound,h₂.bound,h₃.bound] with c hc₁ hc₂ hc₃
  intro n a _ hn ha s H hH hQ hs
  let y:ℝ:= ((n*a:ℕ):ℝ)
  have hnya:n ≤ n*a:= Nat.le_mul_of_pos_right _ (by omega)
  have haya:a ≤ n*a:= Nat.le_mul_of_pos_left _ (by omega)
  have hny:(n:ℝ) ≤ y:= Nat.cast_le.mpr hnya
  have hy:2 ≤ y:= le_trans (by exact_mod_cast hn) hny
  refine ⟨if Q then 0 else ⌈24 * H * r y⌉₊,fun h => if_pos h,
    fun m he b d hb hba hd hm' => ?_⟩
  have hd':1 ≤ (d:ℝ):= by exact_mod_cast hd
  have hm:y^c * d ≤ m:= by unfold y; exact_mod_cast hm'
  have hm₀:y^c ≤ (m:ℝ):= (le_mul_of_one_le_right (by positivity) hd').trans hm
  have hr:1 ≤ r b :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast (by omega:1 ≤ b)))
  have hr':r b ≤ r y:= by unfold r; gcongr; exact Nat.cast_le.mpr (hba.trans haya)
  have hh:24 * H * r b ≤ m:= by
    by_cases h:Q
    · refine le_trans ?_ ((hc₁ y hy).trans hm₀)
      have hu:= (hQ h).trans (pow_le_pow_left₀ (by positivity) hny C)
      gcongr
    · rw [if_neg h] at he
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans (Nat.ceil_le.mp he)
  have hs':24 * Fintype.card s.S * r b ≤ m:= by
    have hsheet:(Fintype.card (Sheet ι n):ℝ) ≤ (n:ℝ)^f:= by
      exact_mod_cast card_sheet_le ι n
    have hs'':(Fintype.card s.S:ℝ) ≤ C * y^f :=
      hs.card.trans (mul_le_mul_of_nonneg_left
        (hsheet.trans (pow_le_pow_left₀ (by positivity) hny _)) (by positivity))
    refine le_trans ?_ ((hc₂ y hy).trans hm₀)
    gcongr
  have hc:(24 * (C * r b)) * r b * d ≤ m:= by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hc₃ y hy) (by positivity)).trans hm)
    have hry:= hr.trans hr'
    gcongr
  have aux {x:ℝ} (hx:0 ≤ x):x ≤ 24 * x * r b :=
    (le_mul_of_one_le_left hx (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  refine ⟨(aux (by positivity)).trans hs',(aux (by positivity)).trans hh,
    (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_mul_of_one_le_of_one_le
      (by norm_num) hH)).trans hh,?_⟩
  change 8 * (H + Fintype.card s.S + d * (C * r b)) ≤ m / r b
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh,hs',hc]
private lemma rank_budget {n:ℕ} [NeZero n] {s:Slot ι n} {C D H:ℝ}
    (hs:s.Controlled t C H) (hD:0 < D) (hCD:C ≤ D)
    (J:Type) [Fintype J] (m b:ℕ) :
    Fintype.card (s.S × J) * (m:ℝ) / (D * b) ≤
      Fintype.card (Sheet ι n × J) * (m:ℝ) / b:= by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' hD).mpr ?_) (by positivity)
  simp only [Fintype.card_prod,Nat.cast_mul]
  rw [← mul_assoc D,← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hs.card.trans (mul_le_mul_of_nonneg_right hCD (by positivity))) (by positivity)
lemma Prepared.available (hc:ContinuationClaim) {Q:Prop}
    (hp:Prepared t Q):Available t Q:= by
  intro k
  obtain ⟨hf,R,hR₀,prep⟩:= hp
  have hR:1 ≤ R:= by linarith only [hR₀]
  obtain ⟨δ,hδ,cont⟩:= hc R (k+1) hR₀ (by simp)
  obtain ⟨l,w,C,h,h',hw,hdelta,hC,hh,hh',prep⟩:= prep δ hδ
  obtain ⟨U,_,hcont⟩:= cont l
  obtain ⟨X₀,kont⟩:= eventually_atTop.1 hcont
  obtain ⟨D,hDC,hDR,hDX⟩ :=
    ((eventually_ge_atTop (C:ℝ)).and
      ((eventually_ge_atTop R).and (eventually_ge_atTop X₀))).exists
  have hD:= hR.trans hDR
  have hC':1 ≤ (C:ℝ):= by exact_mod_cast hC
  obtain ⟨B,hB⟩:= Slot.gate_height t l w C
  obtain ⟨c,hc2,hcl,hcC,hcB,hcU,scl,short⟩ :=
    ((eventually_ge_atTop 2).and <|
     (eventually_ge_atTop (2^l)).and <|
     (eventually_ge_atTop C).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and <|
     (scale Q hD hC' t).and
       (eventually_matches_small hf C (4*R) D (by linarith only [hR]))).exists
  refine ⟨c,h,h',hc2,hh.mono hcC,hh'.mono hcC,?_⟩
  intro n a _ hn ha
  obtain ⟨s,H,hH,hQ,hs,scenes⟩:= prep n hn
  obtain ⟨e,he,scl⟩:= scl n a hn ha s H hH hQ hs
  refine ⟨e,he,?_⟩
  intro m hm he
  refine ⟨{
    l:= len m l
    le:= by rw [len_eq]; exact Nat.mul_le_mul_right m hcl
    ge:= le_len _ _
    F:= s.gate m l w
    height:= ?_
    invariant:= hs.gate_invariant hw _ _
    model:= ?_ }⟩
  · obtain ⟨hs',hh',-⟩:= scl m he a 1 ha le_rfl le_rfl (by rwa [mul_one])
    exact smallHeight_iff.mp ((hB n hn s H hs m hs' hh').mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity))
      (Real.log_natCast_nonneg n)))
  · intro J _ _ p d b σ hd hmd hp hσ hb hba
    obtain ⟨_,_,hmr,hbudget⟩:= scl m he b d hb hba hd hmd
    obtain ⟨P⟩:= scenes σ hσ
    have hDb:D ≤ D * b :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega:1 ≤ b))
    obtain ⟨u,v,y,z⟩:= P.growth hp
      (hDR.trans (hDb.trans (le_self_pow₀ (hD.trans hDb) (by norm_num))))
      hC' (by positivity) (by exact_mod_cast hd) hbudget
    have M:= kont _ (hDX.trans hDb) m hmr P.geom (P.sound hp).system P.z P.chain
      (P.ins p) (P.out p) u v y z
    refine ⟨_,P.thru_target hp,?_⟩
    rw [← P.full_gate hp,hdelta,map_sub,P.base,P.base]
    refine (M.mono (mul_le_mul_of_nonneg_right hcU (by positivity)) ?_
      (rank_budget hs (by positivity) hDC J m b) ?_).widen_span ?_
    · rw [neg_mul,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hD) (by positivity)
    · rw [neg_mul,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
    · rintro _ ⟨q,hq,rfl⟩
      rw [P.out_transfer_ins hp]
      rcases P.thru_moves p (q.cast P.traces.source.symm P.traces.target.symm)
        with e|⟨g,hg,hm,e⟩
      · rw [e]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g,⟨hg,short b hb P.moderate hσ (hq.cast ..) hm⟩,e.symm⟩
end OAT.Arc
end
end
end

-- Arc.RouteAvailable
section
section
namespace OAT.Arc.Family.Route
open Curves Cover Continuation Kernel Filter
variable {k α V:Type} [Field k] {L:Line k} {A:Cover L}
variable [Finite α] [DecidableEq α] {n:ℕ}
variable {F:Family A α V} {t:Transition (Word α n)} (R:F.Route t) {Q:Prop}
include R in
private lemma split_bound :
    ∃ d:ℕ,∀ m:ℕ,[NeZero m]→ 2 ≤ m→ ∀ s:A.FrameSheet F.a α n m,
      ∃ B:Cover L,s.E.SplitBy B ∧ B.Regular ∧ s.E.deg + B.deg + 2 ≤ m^d:= by
  let l:= Fintype.card (Word α n)
  let e:= Nat.card (Word α n) ^ 2 * A.deg
  have h:PowBound (fun x => (A.deg:ℝ) * x^(l*l) +
    A.deg.factorial * x^e + 2) (fun x => x) :=
    (((PowBound.const (A.deg:ℝ)).mul (PowBound.arg.pow (l*l))).add ((PowBound.const (A.deg.factorial:ℝ)).mul (PowBound.arg.pow e))).add (PowBound.const 2)
  obtain ⟨d,hd⟩:= h.bound.exists
  refine ⟨d,fun m _ hm s => ?_⟩
  obtain ⟨B,hr,hs,hB⟩:= s.split
  have hE:s.E.deg ≤ A.deg * m ^ (l*l):= by
    rw [s.deg_eq (F.b R.high),Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (card_sheet_le _ _)
  refine ⟨B,hs,hr,le_trans (Nat.add_le_add_right (Nat.add_le_add hE hB) _) ?_⟩
  exact_mod_cast hd m (by exact_mod_cast hm)
variable [NumberField k] [Finite V] [FrameSheets] [Curves.Perfect] [CurveTopo] [WindowKit]
include R
theorem prepared (hT:HasTransfer Q):Prepared t Q:= by
  have ha (z v):F.σ v (F.f (A.z z)) = (F.mark v z:ℂ):= F.restrict ..
  obtain ⟨B,hB,hg,trace⟩:= ((eventually_ge_atTop (100:ℝ)).and <|
    (eventually_all.mpr (fun v => eventually_geometry (L.poles (F.ι v)))).and <|
    eventually_tracing_pi F.dense (ha R.x) (ha R.y) R.linePath).exists
  obtain ⟨d,hd⟩:= R.split_bound
  obtain ⟨C,hC,hA,hx,hy,he,hT'⟩:= ((eventually_ge_atTop 1).and <|
    (eventually_ge_atTop A.deg).and <|
    (R.eventually_light R.x).and <|
    (R.eventually_light R.y).and <|
    (eventually_all.mpr (F.eventually_edgeBound n)).and <|
    hT.eventually_bound L R.ρ (A.z R.x) R.source_ne R.centers d).exists
  refine ⟨R.finite_periods,B,hB,fun δ hδ => ?_⟩
  obtain ⟨l,w,w₀,w₁,hw⟩:= (trace δ hδ).exists
  refine ⟨l,fun i => R.r (w i),C,_,_,fun i => R.mem _,?_,hC,hx,hy.inv,?_⟩
  · simp only [w₀,w₁,R.delta]
  intro m _ hm
  obtain ⟨s⟩:= FrameSheets.nonempty (F.b R.high) F.a n m
  obtain ⟨_,hs,hr,hb⟩:= hd m hm s
  obtain ⟨T,H,hH,hQ,ht⟩:= hT' (by omega:1 ≤ m) hs hr hb
  refine ⟨_,H,hH,hQ,R.slot_controlled s T (Nat.cast_le.mpr hA) ht,fun τ h => ?_⟩
  obtain ⟨z,heq,hc,hz⟩:= hw (R.low τ)
  exact ⟨R.scene s T h ht (he _) (hg _)
    (fun i => (R.commute h _).trans (heq i)) hc hz⟩
theorem available (hT:HasTransfer Q) (hc:ContinuationClaim):Available t Q :=
  Prepared.available hc (R.prepared hT)
end OAT.Arc.Family.Route
end
end

-- CurvePeriods.Armory.Path
section
section
noncomputable section
namespace OAT
open NumberField Arith
lemma Arith.RootI.denseRange_embedding_pi {K:Type*} [Field K] [NumberField K] (i:RootI K) :
    DenseRange (fun x v => i.embedding v x):= by
  let e (v:InfinitePlace K) :=
    (Place.Infinity.equivMathlib v).symm.toRingEquiv.trans (i.equiv v)
  have h:= NumberField.InfiniteAdeleRing.denseRange_algebraMap K
  have hs:Function.Surjective (fun x:∀ v:InfinitePlace K,v.Completion =>
      fun v => e v (x v)) :=
    fun z => ⟨fun v => (e v).symm (z v),funext fun _ => RingEquiv.apply_symm_apply ..⟩
  have he (v:InfinitePlace K):Isometry (e v) :=
    (i.isometry_equiv v).comp (Isometry.of_dist_eq fun _ _ => rfl)
  exact hs.denseRange.comp h (continuous_pi fun v => (he v).continuous.comp (continuous_apply v))
namespace CurvePeriods
open Arc Curves Matrix KaehlerDifferential
variable {α:Type}
section
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {K:Type} [Field K] [NumberField K]
public structure LoopFrames (A:Cover L) (α:Type) where
  x:Sol (RingHom.id k) A
  b:∀ ι:k →+* ℂ,PathBasis (A.Pt ι) α
  ω:α→ Ω[A⁄k]
  basis:IsFormBasis ω
namespace LoopFrames
variable (F:LoopFrames A α) (n:ℕ) (i:RootI K) (f:k →+* K)
public def family:Family A α (InfinitePlace K) where
  H:= K
  f:= f
  σ:= i.embedding
  ι v:= (i.embedding v).comp f
  restrict _ _:= rfl
  dense:= i.denseRange_embedding_pi
  ω:= F.ω
  basis:= F.basis
  b _:= F.b _
  a:= F.x
variable [Finite α] [DecidableEq α]
public def cmp (ι:k →+* ℂ):= (F.b ι).compGL F.ω n (F.x.extend ι) (F.x.extend ι)
public abbrev Loop (v) :=
  πpath (F.x.extend ((F.family i f).ι v)) (F.x.extend _)
open scoped Classical in
public def orient (v:InfinitePlace K) (σ:qbar →+* ℂ) (m:ℕ) [NeZero m]:Sheet (Word α n) m :=
  if RootI.Good σ then
    (F.family i f).o n v (i.move v σ) (galOfEmbedding σ) F.x m
  else 1
variable [ProGalois]
lemma orient_fixed (v) (σ:qbar →+* ℂ) (m:ℕ) [NeZero m] :
    (F.orient n i f v σ m).val *ᵥ (fun w => (nilVec α n w:ZMod m)) =
      fun w => (nilVec α n w:ZMod m):= by
  rw [orient]
  split
  next h =>
    refine (F.family i f).o_fixed _ _ _ _ ?_ m
    intro r
    change liftGQ _ (i.embedQ v (f r):ℂ) = i.embedding _ (f r)
    rw [← coe_galRes,galRes_liftGQ,coe_galOfEmbedding,i.embedding_move_apply v h]
  next => simp
variable [NumberField k]
lemma orient_high (v) (m:ℕ) [NeZero m] :
    F.orient n i f v (algebraMap qbar ℂ) m = 1:= by
  rw [orient,if_pos RootI.good_algebraMap,galOfEmbedding_algebraMap,i.move_algebraMap,
    Family.o]
  have hx:= F.x.algebraic_extend ((F.family i f).ι v)
  rw [show (F.family i f).a = F.x from rfl]
  rw [← PathBasis.galMatrix_ext _ _ _ hx hx (.one _) (.one _) (by simp),
    PathBasis.galMatrix_one,map_one]
variable [Curves.Perfect] [CurveTopo]
public def arm:Arm K (Word α n) where
  cmp:= .ofUnit (fun v => ((F.family i f).p n v F.x).val) (fun _ => Units.isUnit _)
  grade:= revLen
  tri v:= (F.family i f).p_tri n v F.x
  loop v:= Set.range (fun q:F.Loop i f v => ((F.family i f).transport n v q).val)
  loop_tri:= by
    rintro v _ ⟨q,rfl⟩
    exact (F.family i f).transport_tri q n
  loop_inv:= by
    rintro v _ ⟨q,rfl⟩
    exact ⟨q.symm,by simp⟩
  orient v σ m _:= (F.orient n i f v σ m).val
  orient_unit _ _ _ _:= Units.isUnit _
  orient_high v m _:= by rw [F.orient_high]; rfl
  units:= {nilVec α n}
  fixed ha v:= (Set.mem_singleton_iff.mp ha) ▸ (F.family i f).p_fixed n v
  orient_fixed ha v σ m _:= (Set.mem_singleton_iff.mp ha) ▸ F.orient_fixed n i f v σ m
  span v:= by
    apply top_unique
    rw [← (F.family i f).span n v (F.x.extend _) (F.x.extend _)]
    apply Submodule.span_mono
    rintro _ ⟨q,rfl⟩
    refine ⟨[((F.family i f).transport n v q).val],?_,_,rfl,?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg]
      exact ⟨q,rfl⟩
    · simp
variable (v:InfinitePlace K)
lemma arm_cmp :
    (F.arm n i f).cmp.mat v = (F.cmp n ((i.embedding v).comp f)).val:= rfl
lemma reads {τ:GQ} (h:RootI.Good (emb τ)) :
    (F.family i f).Reads v (i.move v (emb τ)) τ F.x ((F.arm n i f).endpoint i v) where
  period:= Units.ext rfl
  orient m _:= by
    apply Units.ext
    change (F.orient n i f v (emb τ) m).val = _
    have e:galOfEmbedding (emb τ) = τ:= galOfEmbedding.apply_symm_apply τ
    rw [orient,if_pos h,e]
open Cover Continuation
omit [ProGalois] [Curves.Perfect] [CurveTopo] in
private lemma fixed_image (τ:GK (Arm.embedded i v)) (x:K) :
    emb τ (i.embedQ v x) = i.embedding v x :=
  congrArg Subtype.val (τ.property ⟨_,(show (i.embedQ v x:ℂ) ∈ Arm.embedded i v from ⟨x,rfl⟩)⟩)
public def route (γ:∀ w,F.Loop i f w) :
    (F.family i f).Route
      ((F.arm n i f).transition i v ((F.family i f).transport n v (γ v))) where
  x:= F.x
  y:= F.x
  γ:= γ
  r:= i.embedQ v
  mem x:= ⟨x,rfl⟩
  delta:= (sub_self _).symm
  grade:= rfl
  low τ:= i.move v (emb τ)
  commute h x:= (i.embedding_move_apply v h x).symm
  high:= v
  valid τ:= by
    change emb τ RootI.QI = _
    have ht:= fixed_image i v (show GK (Arm.embedded i v) from τ) i.val
    exact (congrArg (emb τ) (i.embedQ_val v).symm).trans (ht.trans (i.embedding_val v))
  low_gk τ:= by rw [RootI.move,
    show (emb τ).comp (i.embedQ v) = i.embedding v from RingHom.ext (fixed_image i v τ),
    i.mk_embedding v]
  src h:= F.reads n i f v h
  dst h:= F.reads n i f v h
  target:= rfl
  moves _ q:= ⟨q,rfl⟩
theorem primitive [FrameSheets] [WindowKit]
    (hT:HasTransferQual) (hc:ContinuationClaim) :
    ArcPrimitives.mem i (F.arm n i f):= by
  classical
  rintro v g ⟨q,hq⟩
  let γ:∀ w,F.Loop i f w:= Function.update (fun _ => .refl _) v q
  have hv:γ v = q:= Function.update_self ..
  have hg:g = (F.family i f).transport n v (γ v):= by rw [hv]; exact Units.ext hq.symm
  rw [hg]
  exact (F.route n i f v γ).available hT hc
end LoopFrames
end
open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo] [FrameSheets] [WindowKit]
variable {k:IntermediateField ℚ ℂ} [NumberField k] {L:Line k} {A:Cover L}
    [Finite α] [DecidableEq α]
lemma LoopFrames.generates (hT:HasTransferQual) (hc:ContinuationClaim)
    (F:LoopFrames A α) (n:ℕ) (a b) :
    Generates ArcPrimitives ((F.cmp n (algebraMap k ℂ)).val a b):= by
  refine ⟨k,inferInstance,fun K _ _ i v f hf =>
    ⟨_,_,_,F.arm n i f,F.primitive n i f hT hc,?_⟩⟩
  have hf':(i.embedding v).comp f = algebraMap k ℂ:= RingHom.ext hf
  rw [← hf',← F.arm_cmp]
  exact Comparison.entry_mem _ i v a b
theorem ArcPrimitivesGenerate.assemblyStep [CurveConn] [FreeCurve] [LoopCapture]
    (hT:HasTransferQual) (hc:ContinuationClaim) :
    ArcPrimitivesGenerate:= by
  classical
  apply LoopCapture.lower ⊥
  intro k _ _ _ L _ A ha α _ _ F he n _
  have:= ha.connected
  let b:= Function.update (fun ι => (F.basis.pathBasis ι).some) (algebraMap k ℂ) F.b
  let G:LoopFrames A α:= ⟨F.x,b,F.ω,F.basis⟩
  have hb:G.b (algebraMap k ℂ) = F.b:= by simp [G,b]
  have hp:(F.vertex n).P = G.cmp n (algebraMap k ℂ):= by
    rw [PathFrame.vertex_P,PathFrame.yc,← he,LoopFrames.cmp,hb]
  rw [hp,Groups.matrixField_le_iff]
  exact fun i j => IntermediateField.subset_adjoin _ _ (G.generates hT hc n i j)
end CurvePeriods
end OAT
end
end
end

theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro g p t d w c f l tr k
  exact @OAT.CurvePeriods.ArcPrimitivesGenerate.assemblyStep g p t
    (@OAT.Curves.Cover.FrameSheets.assemblyStep d g) w c f l tr k
