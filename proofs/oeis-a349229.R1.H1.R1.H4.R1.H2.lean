import OMAReductions.R_oeis_a349229_R1_H1_R1_H4_R1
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
def AtOne : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  ∃ C:ℝ,1< C ∧ ∀ d:ℝ,0< d→‖-D (1+d)-1/(d:ℂ)‖≤ C
end
namespace OAI
namespace TPC
open Finset
open scoped BigOperators
lemma QcK {R : ℝ} (hR : 0 < R) (N : ℕ) :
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable def Qae {ι : Type*} (S : Finset ι)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset
open scoped BigOperators Classical
lemma QbE {ι : Type*} (S : Finset ι)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
lemma Qcp {ι E : Type*} [NormedAddCommGroup E]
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
      simpa only [mul_one] using QbE S
        (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ => 1) (fun i => ‖a i‖) B
        (fun _ _ => by norm_num) (fun _ _ _ _ => norm_nonneg _)
        (fun i _ j _ => norm_inner_symm _ _) (by simpa only [one_mul] using hrow)
theorem Qco {ι E : Type*} [NormedAddCommGroup E]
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
  have hz2 : ‖z‖^2 ≤ B*A := Qcp S v b hrow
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
theorem Qcn {ι κ : Type*} (S : Finset ι) (K : Finset κ)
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
  simpa only [heval, hnorm] using Qco S v u hB hr
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
lemma Qce (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
end TPC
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
lemma QbK {D : Set ℂ} (hD : IsCompact D) {Z : Set ℂ} (hZ_inf : Z.Infinite) (hZ_sub_D : Z ⊆ D) :
    ∃ ρ₀ ∈ D, AccPt ρ₀ (Filter.principal Z) :=
  Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf hD hZ_sub_D
lemma QbQ (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f)) := by
  apply QbK
  ·                                                
    rw [← lem_ballDR R hR]
    exact lem_DRcompact R hR
  · exact h_Kf_inf
  · exact lemKinDR R hR f
open Filter Metric Set Bornology Function
lemma QbM (f : ℂ → ℂ)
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
lemma QbO (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_DR : ρ₀ ∈ Metric.closedBall (0 : ℂ) R)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1 := DRinD1 R hR hR' hρ₀_in_DR
  exact QbM f hf ρ₀ hρ₀_in_D1 h_acc
lemma QbN (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_rho0 : ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨ρ₀, hρ₀_in_R, h_acc⟩ := h_exists_rho0
  apply QbO R hR hR' f hf ρ₀ hρ₀_in_R
  exact AccPt.mono h_acc (principal_mono.2 (lemKRinK1 R hR hR' f))
lemma QbL (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_exists_rho0 := QbQ R hR f h_Kf_inf
  exact QbN R hR hR' f hf h_exists_rho0
lemma QbI (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_nonzero : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    Set.Finite (zerosetKfR R hR f) := by
  by_contra h_not_finite
  have h_Kf_inf : Set.Infinite (zerosetKfR R hR f) := h_not_finite
  have h_eq_zero := QbL R hR hR' f hf h_Kf_inf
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
lemma QaG (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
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
lemma Qbv (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hz : f z = 0) (hfinite : analyticOrderAt f z ≠ ⊤) : analyticOrderAt f z ≥ 1 := by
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
  have h_order_finite : analyticOrderAt f ρ ≠ ⊤ := QaG R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 ρ h_rho_in_KfR1
  have h_f_analytic_at_rho : AnalyticAt ℂ f ρ := by
    apply h_f_analytic
    have h_R1_lt_1 : R1 < 1 := by linarith
    have h_rho_in_R1 : ρ ∈ Metric.closedBall 0 R1 := h_rho_in_KfR1.1
    exact Metric.closedBall_subset_closedBall (le_of_lt h_R1_lt_1) h_rho_in_R1
  exact Qbv f ρ h_f_analytic_at_rho h_f_rho_zero h_order_finite
lemma QbJ (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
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
    QaG R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 σ hσ
  rcases (hfσ.analyticOrderAt_ne_top).mp h_order_finite with ⟨g, hgσ, hgσ_ne, h_eq⟩
  have h_eq' : ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * g z := by
    refine h_eq.mono ?_
    intro z hz
    simpa [smul_eq_mul, analyticOrderNatAt] using hz
  exact ⟨g, hgσ, hgσ_ne, h_eq'⟩
lemma QbP [Fact DiskBounds] (B R R1 : ℝ) (hB : 1 < B)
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
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def Qad : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qax : 0 < Qad := by
  have hl : 0 < Real.log ((15/16:ℝ)/(7/8)) := Real.log_pos (by norm_num)
  unfold Qad
  positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
noncomputable def mrtDiskZeros (f : ℂ → ℂ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) f
lemma Qam (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) : (mrtDiskZeros f).Finite := by
  apply Erdos970.QbI (7 / 8) (by norm_num) (by norm_num) f hf
  exact ⟨0, by simp, by rw [h0]; exact one_ne_zero⟩
private lemma Qa2 (f : ℂ → ℂ)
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
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.QbJ
        (15 / 16) (7 / 8) (by norm_num) (by norm_num) (by norm_num) f hf
        (by rw [h0]; exact one_ne_zero) ρ hρ
      exact ⟨g, hg, hgne, fun _ => heq⟩
    · exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, fun h => (hρ h).elim⟩
  exact ⟨fun ρ => Classical.choose (hfactor ρ), fun ρ hρ =>
    ⟨(Classical.choose_spec (hfactor ρ)).1,
      (Classical.choose_spec (hfactor ρ)).2.1,
      (Classical.choose_spec (hfactor ρ)).2.2 hρ⟩⟩
theorem QaI [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0) :
    ‖deriv f z / f z -
      ∑ ρ ∈ (Qam f hf h0).toFinset,
        (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      Qad * B := by
  obtain ⟨g, hg⟩ := Qa2 f hf h0
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f :=
    ⟨by simpa using hz, fun h => hn h.2⟩
  have h := Erdos970.final_ineq1 (Real.exp B) (Real.one_lt_exp_iff.mpr hB)
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf h0 (Qam f hf h0) hg hbound z hz'
  simpa only [mrtDiskZeros, Real.log_exp, Qad] using h
theorem Qcl [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B) :
    (∑ ρ ∈ (Qam f hf h0).toFinset,
      ((analyticOrderAt f ρ).toNat : ℝ)) ≤
      (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B := by
  obtain ⟨g, hg⟩ := Qa2 f hf h0
  have h := Erdos970.QbP (Real.exp B) (15 / 16) (7 / 8)
    (Real.one_lt_exp_iff.mpr hB) (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [h0]; exact one_ne_zero) h0 (Qam f hf h0) g (fun z hz => hbound z (by simpa using hz)) hg
  simpa only [mrtDiskZeros, Real.log_exp] using h
theorem Qck [Fact DiskBounds] (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16), ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) (hn : f z ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros f, η ≤ ‖z - ρ‖) :
    ‖deriv f z / f z‖ ≤
      (Qad +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B := by
  let S := (Qam f hf h0).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt f ρ).toNat
  have hs : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((Qam f hf h0).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hc := div_le_div_of_nonneg_right (Qcl f hf h0 hB hbound) hη.le
  have he := QaI f hf h0 hB hbound hz hn
  have ht := norm_add_le
    (deriv f z / f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at ht
  calc
    _ ≤ Qad * B +
        ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) * B) / η :=
      ht.trans (add_le_add he (hs.trans hc))
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
variable {q : ℕ} [NeZero q]
noncomputable def mrtMovingPoint (r t : ℝ) (z : ℂ) : ℂ :=
  ((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ) + ((3 * r : ℝ) : ℂ) * z
noncomputable def Qab (χ : DirichletCharacter ℂ q) (r t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ (mrtMovingPoint r t z) /
    DirichletCharacter.LFunction χ (mrtMovingPoint r t 0)
lemma QaK {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : mrtMovingPoint r t z ≠ 1 := by
  intro he
  have him := congrArg Complex.im he
  have him' : t + 3 * r * z.im = 0 := by
    simpa [mrtMovingPoint, Complex.mul_im] using him
  have hzi := (Complex.abs_im_le_norm z).trans hz
  have heq : t = -(3 * r * z.im) := by linarith
  rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 3 * r)] at ht
  nlinarith
lemma Qaw (χ : DirichletCharacter ℂ q)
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
lemma QaA (χ : DirichletCharacter ℂ q)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : Qab χ r t 0 = 1 :=
  div_self (Qaw χ hr t)
lemma Qaz (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ (Qab χ r t) z := by
  intro z hz
  have hn := QaK hr ht (by simpa using hz)
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro w hw
    exact (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  have ha := hd.analyticAt (isOpen_compl_singleton.mem_nhds hn)
  have hp : AnalyticAt ℂ (mrtMovingPoint r t) z := by
    apply Differentiable.analyticAt
    unfold mrtMovingPoint
    fun_prop
  exact (ha.comp hp).div_const
lemma Qa4 (χ : DirichletCharacter ℂ q)
    {r t A V B : ℝ}
    (hA : 0 ≤ A)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤ A)
    (hi : ‖(DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))⁻¹‖ ≤ V)
    (hB : A * V ≤ Real.exp B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qab χ r t z‖ ≤ Real.exp B := by
  intro z hz
  unfold Qab
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hg z hz) hi (norm_nonneg _) hA).trans hB
lemma Qcu (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (Qab χ r t) z =
      (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) *
        ((3 * r : ℝ) : ℂ)) /
        DirichletCharacter.LFunction χ (mrtMovingPoint r t 0) := by
  have hp : HasDerivAt (mrtMovingPoint r t) ((3 * r : ℝ) : ℂ) z := by
    exact (hasDerivAt_const_mul ((3 * r : ℝ) : ℂ)).const_add
      (((1 + 2 * r : ℝ) : ℂ) + Complex.I * (t : ℂ))
  have hn := QaK hr ht hz
  exact (((χ.differentiableAt_LFunction _ (Or.inl hn)).hasDerivAt.comp z hp).div_const
    (DirichletCharacter.LFunction χ (mrtMovingPoint r t 0))).deriv
lemma QaJ (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0) :
    deriv (Qab χ r t) z / Qab χ r t z =
      ((3 * r : ℝ) : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
          DirichletCharacter.LFunction χ (mrtMovingPoint r t z)) := by
  rw [Qcu χ hr ht hz]
  unfold Qab
  field_simp [hn, Qaw χ hr t]
theorem Qa5 [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B η : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qab χ r t z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t z) ≠ 0)
    (hη : 0 < η)
    (hd : ∀ ρ ∈ mrtDiskZeros (Qab χ r t), η ≤ ‖z - ρ‖) :
    ‖deriv (DirichletCharacter.LFunction χ) (mrtMovingPoint r t z) /
      DirichletCharacter.LFunction χ (mrtMovingPoint r t z)‖ ≤
      ((Qad +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) * B) / (3 * r) := by
  have hf := Qaz χ hr ht
  have h0 := QaA χ hr t
  have hfn : Qab χ r t z ≠ 0 :=
    div_ne_zero hn (Qaw χ hr t)
  have hh := Qck _ hf h0 hB hg hz hfn hη hd
  rw [QaJ χ hr ht (hz.trans (by norm_num)) hn, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * r)] at hh
  exact (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr (by nlinarith only [hh])
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction Filter
open scoped BigOperators Classical Topology ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]
lemma Qch (χ : DirichletCharacter ℂ q)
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
      · exact div_le_div_of_nonneg_right (Qce χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
theorem Qcv : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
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
  have hb := Qch χ hs
  have hre : (mrtMovingPoint r t 0).re = 1 + 2 * r := by simp [mrtMovingPoint]
  rw [hre] at hb
  apply hb.trans
  apply (le_div_iff₀ hr).mpr
  change (1 + 2 * r - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 at ht
  have ht' : 2 * r * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 2 * r)) < 2 := by
    simpa only [show 1 + 2 * r - 1 = 2 * r by ring] using ht
  nlinarith only [ht']
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset HurwitzZeta
open scoped Classical
noncomputable def mrtVKLog (t : ℝ) : ℝ := Real.log (|t| + 3)
noncomputable def mrtVKRadius (t : ℝ) : ℝ := (mrtVKLog t) ^ (-(2 / 3 : ℝ))
noncomputable def Qau (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then 0 else (a : ℂ) ^ (-s)
def Qag : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ t : ℝ, T ≤ |t| →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ,
      1 - mrtVKRadius t ≤ s.re → s.re ≤ 1 + 5 * mrtVKRadius t →
      |s.im - t| ≤ 3 * mrtVKRadius t →
        ‖hurwitzZeta (a : UnitAddCircle) s - Qau a s‖ ≤ (mrtVKLog t) ^ C
lemma Qcq {q : ℕ} [NeZero q] (j : ZMod q)
    {s : ℂ} (hs : s.re ≤ 2) :
    ‖Qau ((j.val : ℝ) / q) s‖ ≤ (q : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha : (j.val : ℝ) / q ≤ 1 := by
    exact (div_le_one hq).mpr (by exact_mod_cast (ZMod.val_lt j).le)
  by_cases hj : j.val = 0
  · simp [Qau, hj]
  have hjp : (0 : ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj
  have ha0 : 0 < (j.val : ℝ) / q := div_pos hjp hq
  have hlo : 1 / (q : ℝ) ≤ (j.val : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) hq.le
  rw [Qau, if_neg ha0.ne', Complex.norm_cpow_eq_rpow_re_of_pos ha0,
    Complex.neg_re]
  calc
    _ ≤ ((j.val : ℝ) / q) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha (by linarith)
    _ ≤ (1 / (q : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
    _ = (q : ℝ) ^ 2 := by norm_num [Real.rpow_neg (by positivity : 0 ≤ 1 / (q : ℝ)),
      Real.rpow_two, one_div]
theorem Qci {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} {A : ℝ}
    (hσ : 0 ≤ s.re) (hσ2 : s.re ≤ 2)
    (hh : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ‖hurwitzZeta (a : UnitAddCircle) s - Qau a s‖ ≤ A) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ((q : ℝ) ^ 2 + A) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hb (j : ZMod q) :
      ‖hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (q : ℝ) ^ 2 + A := by
    have ha : (j.val : ℝ) / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < q)).mpr
        (by exact_mod_cast (ZMod.val_lt j).le)⟩
    have he := norm_add_le
      (hurwitzZeta (((j.val : ℝ) / (q : ℝ)) : UnitAddCircle) s -
        Qau ((j.val : ℝ) / q) s)
      (Qau ((j.val : ℝ) / q) s)
    rw [sub_add_cancel] at he
    rw [ZMod.toAddCircle_apply]
    exact he.trans (by linarith [hh _ ha, Qcq j hσ2])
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
lemma Qa6 {r t : ℝ} (hr : 0 ≤ r)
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
end TPC
end OAI
namespace Erdos970
open Complex Set Topology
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
lemma QaQ (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma Qdi {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma QaR {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma QbU (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma QbW (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma QbT (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma QbV (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
theorem Qbk {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (Qdi ?_) rfl
  have h1 := QaR.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
end Erdos970
namespace Erdos970
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def Qah (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable abbrev Qai (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * Real.pi * I)) • Qah f z w
noncomputable def Qaj (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev Qaf (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * Real.pi * I)) • Qaj f σ
lemma Qdm (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    Qaj f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [Qaj, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem QaE [CompleteSpace E]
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
    Qah f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem Qbo (h : Set.EqOn f g (RectangleBorder z w)) :
    Qah f z w = Qah g z w := by
  unfold Qah VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩
theorem Qbn (h : Set.EqOn f g (RectangleBorder z w)) :
    Qai f z w = Qai g z w := by
  rw [Qai, Qbo h]
def Qal (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem Qal.add {f g : ℂ → E}
    (hf : Qal f z w) (hg : Qal g z w) :
    Qah (f + g) z w = Qah f z w + Qah g z w := by
  dsimp [Qah, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    Qal f z w :=
  ⟨(hf.comp (by fun_prop) (QbT z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (QbV z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (QbW z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (QbU z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    Qal f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (QaQ z w))
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    Qal f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨QaQ z w, disjoint_singleton_right.mpr pNotOnBorder⟩
theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    Qal f z w :=
  ContinuousOn.rectangleBorderNoPIntegrable hf.continuousOn
    (Qbk hp)
theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    Qal f z w := ContinuousOn.rectangleBorderIntegrable hf.continuousOn
theorem Qah.translate (f : ℂ → E) (z w p : ℂ) :
    Qah (fun s => f (s - p)) z w = Qah f (z - p) (w - p) := by
  simp_rw [Qah, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem Qah.translate' (f : ℂ → E) (z w p : ℂ) :
    Qai (fun s => f (s - p)) z w = Qai f (z - p) (w - p) := by
  simp_rw [Qai, Qah.translate]
lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]
lemma QaV (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma QbH (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using QaV hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma QbG (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
lemma QaF (hy : y ≠ 0) :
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
    exact continuous_const.mul (continuous_ofReal.comp (QaV hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    QbH hy, QbG hy]
lemma QaW (hx : x ≠ 0) :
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
  simp_rw [l1, QaF l2]
lemma Qbq {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    Qah (fun s => c / s) z w = 2 * I * π * c := by
  simp only [Qah, HIntegral, VIntegral, smul_eq_mul]
  rw [QaW h1.ne, QaW h3.ne.symm]
  rw [QaF h2.ne, QaF h4.ne.symm]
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
theorem Qbr
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    Qai (fun s => c / (s - p)) z w = c := by
  simp only [QaR, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [Qah.translate', Qai]
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [Qbq]
  all_goals simp [*]
lemma Qbs {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    Qai f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨QaQ z w,
        disjoint_singleton_right.mpr
          (Qbk pInRectInterior)⟩
  rw [Qbn this]
  have t1 : Qal g z w :=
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
  have t3 : Qal (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [Qai, Qal.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact Qbr zRe_le_wRe zIm_le_wIm pInRectInterior
lemma QaD {f : ℂ → ℂ} {p : ℂ}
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
theorem Qbl {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := QaD f_near_p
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
theorem Qbt {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    Qai f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := Qbl gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := QaE pInRectInterior gHolo this
  exact Qbs zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
theorem Qbp {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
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
    QaE hW_mem h_prod_holo h_bdd_W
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
  apply QaD
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
theorem Qdk :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert! Qbp univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem Qbx (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem Qbw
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
theorem Qbz {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp
lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem Qby (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring
theorem Qdh {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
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
theorem QbR {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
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
  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := QaE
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
    rw [Qbz, ← g_is_f_minus_pole x_in_u_not_p,
      ← Qbx _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      Qby]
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
          Qbw h U_is_open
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
      refine QbR b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma Qbm {f : ℂ → ℂ} {p : ℂ}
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
theorem QbS {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply QaD
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem Qdj :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-(deriv riemannZeta / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := Qdk
  have hU' : BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := Qdh U_in_nhds one_ne_zero hU'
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
  have := QbS hW ζ_holc W_in_nhds one_ne_zero
  have HW : BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})) := by
    obtain ⟨c, hc⟩ := bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x, x_in_W, fxy⟩
    apply hc
    exact ⟨x, ⟨interior_subset x_in_W.1.2, x_in_W.2⟩, fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a, ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW
theorem QaS :
    (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := Qdj
  convert! Qbm hU bdd using 2
  rw [neg_div]
lemma ZetaCont : ContinuousOn riemannZeta (univ \ {1}) := by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  convert! differentiableAt_riemannZeta ?_
  simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and] at hx
  exact hx
lemma Qbu (T : ℝ) :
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
namespace TPC
open Complex
open scoped Classical
noncomputable def mrtVKWeight (q : ℕ) (t : ℝ) : ℝ :=
  1 + Real.log (q : ℝ) + Real.log (mrtVKLog t)
lemma Qcw {x H C : ℝ} (hx : 1 ≤ x) (hH : 1 ≤ H) (hC : 0 < C) :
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
lemma Qay {q : ℕ} [NeZero q] {t : ℝ} (hH : 1 ≤ mrtVKLog t) :
    1 ≤ mrtVKWeight q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold mrtVKWeight
  linarith [Real.log_nonneg hq, Real.log_nonneg hH]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma mrt_VKLog_pos (t : ℝ) : 0 < mrtVKLog t :=
  Real.log_pos (by linarith [abs_nonneg t])
lemma Qa0 (t : ℝ) : mrtVKLog t ≤ mrtVKLog (2 * t) := by
  apply Real.log_le_log (by positivity : 0 < |t| + 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg t]
lemma Qa1 (t : ℝ) : mrtVKRadius (2 * t) ≤ mrtVKRadius t := by
  exact Real.rpow_le_rpow_of_nonpos (mrt_VKLog_pos t) (Qa0 t) (by norm_num)
lemma QcC {r R v t : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hshift : 3 * r + |v - t| ≤ 3 * R) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - R ≤ (mrtMovingPoint r v z).re ∧
      (mrtMovingPoint r v z).re ≤ 1 + 5 * R ∧
      |(mrtMovingPoint r v z).im - t| ≤ 3 * R := by
  have hreg := Qa6 (t := v) hr hz
  refine ⟨by linarith [hreg.1], by linarith [hreg.2.1], ?_⟩
  calc
    _ = |((mrtMovingPoint r v z).im - v) + (v - t)| := by congr 1; ring
    _ ≤ |(mrtMovingPoint r v z).im - v| + |v - t| := abs_add_le _ _
    _ ≤ 3 * r + |v - t| := add_le_add_left hreg.2.2 _
    _ ≤ _ := hshift
theorem Qag.local_disks (h : Qag) :
    ∃ D T r₀ : ℝ, 1 ≤ D ∧ 0 < T ∧ 0 < r₀ ∧ r₀ ≤ 1 / 5 ∧
      ∀ t : ℝ, T ≤ |t| → 1 ≤ mrtVKLog (2 * t) →
        mrtVKRadius (2 * t) / 16 ≤ r₀ →
        ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
        ∀ v : ℝ, |v - t| ≤ 3 * (mrtVKRadius (2 * t) / 16) →
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖Qab χ (mrtVKRadius (2 * t) / 16) v z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
            ‖Qab (χ ^ 2) (mrtVKRadius (2 * t) / 16) (2 * v) z‖ ≤
              Real.exp (D * mrtVKWeight q (2 * t))) := by
  obtain ⟨C, T, hC, hT, hg⟩ := h
  obtain ⟨r₀, hr₀, _, hi⟩ := Qcv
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
  have hrR : r ≤ mrtVKRadius t := hrR2.trans (Qa1 t)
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
    have hreg := QcC hrp.le hru hshift hzn
    have hown := Qa6 (t := w) hrp.le hzn
    apply Qci ψ (by linarith [hown.1])
      (by linarith [hown.2.1])
    intro a ha
    exact (hg u hu a ha _ hreg.1 hreg.2.1 hreg.2.2).trans
      (Real.rpow_le_rpow (mrt_VKLog_pos u).le hHu hC.le)
  have hraw1 := hraw χ v t ht hrR (by
    change |v - t| ≤ 3 * r at hv
    have hRR := Qa1 t
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith) (Qa0 t)
  have hshift2 : 3 * r + |2 * v - 2 * t| ≤ 3 * mrtVKRadius (2 * t) := by
    have he : 2 * v - 2 * t = 2 * (v - t) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |v - t| ≤ 3 * r at hv
    have heR : 16 * r = mrtVKRadius (2 * t) := by dsimp [r]; ring
    nlinarith
  have hraw2 := hraw (χ ^ 2) (2 * v) (2 * t) ht2 hrR2 hshift2 le_rfl
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hw : 1 ≤ mrtVKWeight q (2 * t) := Qay hH
  have hbudget := Qcw hq hH hC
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
  · exact Qa4 χ (by dsimp [A]; positivity) hraw1
      (hi r hrp (hr.trans (min_le_left _ _)) q χ v) hprod
  · exact Qa4 (χ ^ 2) (by dsimp [A]; positivity) hraw2
      (hi r hrp (hr.trans (min_le_left _ _)) q (χ ^ 2) (2 * v)) hprod
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators Classical
variable {q : ℕ} [NeZero q]
noncomputable def Qac (r σ : ℝ) : ℂ :=
  (((σ - 1 - 2 * r) / (3 * r) : ℝ) : ℂ)
lemma Qap {r : ℝ} (hr : 0 < r) (t σ : ℝ) :
    mrtMovingPoint r t (Qac r σ) = (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold mrtMovingPoint Qac
  push_cast
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hrC]
  ring
lemma QaB {r σ : ℝ} (hr : 0 < r)
    (hσ : 1 - r / 4 ≤ σ) (hσ2 : σ ≤ 1 + r) :
    ‖Qac r σ‖ ≤ 3 / 4 := by
  rw [Qac, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 3 * r)).mpr
    nlinarith
lemma QaL (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (Qab χ r t)) :
    DirichletCharacter.LFunction χ (mrtMovingPoint r t ρ) = 0 := by
  exact (div_eq_zero_iff.mp hρ.2).resolve_right (Qaw χ hr t)
lemma QcE (χ : DirichletCharacter ℂ q)
    {r t : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) {ρ : ℂ}
    (hρ : ρ ∈ mrtDiskZeros (Qab χ r t)) : ρ.re < -(2 / 3 : ℝ) := by
  have hρn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hn := QaK hr ht (hρn.trans (by norm_num))
  have hzero := QaL χ hr hρ
  by_contra! hh
  have hσ : 1 ≤ (mrtMovingPoint r t ρ).re := by
    simp only [mrtMovingPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    nlinarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inr hn) hσ hzero
lemma Qa8 (χ : DirichletCharacter ℂ q)
    {r t σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros (Qab χ r t)) :
    0 ≤ (((analyticOrderAt (Qab χ r t) ρ).toNat : ℂ) /
      (Qac r σ - ρ)).re := by
  have hh := QcE χ hr ht hρ
  have hd : 0 ≤ (Qac r σ - ρ).re := by
    simp only [Complex.sub_re, Qac, Complex.ofReal_re]
    have hfrac : -(2 / 3 : ℝ) ≤ (σ - 1 - 2 * r) / (3 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
      nlinarith
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem Qcy [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B σ : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qab χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        Qad * B / (3 * r) := by
  let f := Qab χ r t
  have hf := Qaz χ hr ht
  have h0 := QaA χ hr t
  have hz := QaB hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qac r σ)) ≠ 0 := by
    rw [Qap hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (Qac r σ) ≠ 0 :=
    div_ne_zero hn (Qaw χ hr t)
  have he := QaI f hf h0 hB hg hz hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs : 0 ≤ ∑ ρ ∈ (Qam f hf h0).toFinset,
      (((analyticOrderAt f ρ).toNat : ℂ) / (Qac r σ - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact Qa8 χ hr ht hσ
      ((Qam f hf h0).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [QaJ χ hr ht (hz.trans (by norm_num)) hn,
    Qap hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  apply (le_div_iff₀ (by positivity : 0 < 3 * r)).mpr
  nlinarith only [hlow, hs]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators Classical
lemma Qcm (f : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z)
    (h0 : f 0 = 1) {ρ : ℂ} (hρ : ρ ∈ mrtDiskZeros f) :
    1 ≤ (analyticOrderAt f ρ).toNat := by
  have hfinite := Erdos970.QaG (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) f hf (by rw [h0]; exact one_ne_zero)
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
variable {q : ℕ} [NeZero q]
lemma QcA (χ : DirichletCharacter ℂ q)
    {r t β : ℝ} (hr : 0 < r) (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    Qac r β ∈ mrtDiskZeros (Qab χ r t) := by
  refine ⟨?_, ?_⟩
  · have hn := QaB hr hβ (show β ≤ 1 + r by linarith)
    simpa using hn.trans (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)
  · change DirichletCharacter.LFunction χ
      (mrtMovingPoint r t (Qac r β)) / _ = 0
    rw [Qap hr, hz, zero_div]
lemma QcB (χ : DirichletCharacter ℂ q)
    {r t σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hσ : 1 < σ)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 * r) / (σ - β) ≤
      ∑ ρ ∈ (Qam (Qab χ r t)
        (Qaz χ hr ht) (QaA χ hr t)).toFinset,
        (((analyticOrderAt (Qab χ r t) ρ).toNat : ℂ) /
          (Qac r σ - ρ)).re := by
  let f := Qab χ r t
  have hf := Qaz χ hr ht
  have h0 := QaA χ hr t
  let w := Qac r β
  have hw : w ∈ mrtDiskZeros f := QcA χ hr hβ hβ1 hz
  have hm := Qcm f hf h0 hw
  have hd : 0 < σ - β := by linarith
  have h3 : 0 < 3 * r := by positivity
  have hdiff : Qac r σ - w = (((σ - β) / (3 * r) : ℝ) : ℂ) := by
    dsimp [w, Qac]
    push_cast
    ring
  have hterm : (3 * r) / (σ - β) ≤
      (((analyticOrderAt f w).toNat : ℂ) / (Qac r σ - w)).re := by
    rw [hdiff]
    change (3 * r) / (σ - β) ≤
      ((((analyticOrderAt f w).toNat : ℝ) : ℂ) / (((σ - β) / (3 * r) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((σ - β) / (3 * r)) := by field_simp [hr.ne', hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) (div_pos hd h3).le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => Qa8 χ hr ht hσ
      ((Qam f hf h0).mem_toFinset.mp hρ))
    ((Qam f hf h0).mem_toFinset.mpr hw))
theorem Qcz [Fact DiskBounds] (χ : DirichletCharacter ℂ q)
    {r t B σ β : ℝ} (hr : 0 < r) (ht : 3 * r < |t|) (hB : 0 < B)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
      ‖Qab χ r t z‖ ≤ Real.exp B)
    (hσ : 1 < σ) (hσ2 : σ ≤ 1 + r)
    (hβ : 1 - r / 4 ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        Qad * B / (3 * r) - 1 / (σ - β) := by
  let f := Qab χ r t
  have hf := Qaz χ hr ht
  have h0 := QaA χ hr t
  have hzn := QaB hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qac r σ)) ≠ 0 := by
    rw [Qap hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hfn : f (Qac r σ) ≠ 0 :=
    div_ne_zero hn (Qaw χ hr t)
  have he := QaI f hf h0 hB hg hzn hfn
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have hs := QcB χ hr ht hσ hβ hβ1 hz
  rw [Complex.sub_re, Complex.re_sum] at hlow
  rw [QaJ χ hr ht (hzn.trans (by norm_num)) hn,
    Qap hr] at hlow
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlow
  simp only [neg_div, Complex.neg_re]
  have h3 : 0 < 3 * r := by positivity
  have hdist : σ - β ≠ 0 := ne_of_gt (by linarith)
  have heq : Qad * B / (3 * r) - 1 / (σ - β) =
      (Qad * B - (3 * r) / (σ - β)) / (3 * r) := by
    field_simp [hr.ne', hdist]
  rw [heq]
  apply (le_div_iff₀ h3).mpr
  nlinarith only [hlow, hs]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset Filter
open scoped Classical Topology
noncomputable def Qak (p : ℕ) (s : ℂ) : ℂ :=
  1-(p:ℂ)^(-s)
lemma Qba {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : ‖(p:ℂ)^(-s)‖≤1/(p:ℝ) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
  calc
    _ ≤ (p:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp.one_le) (by linarith)
    _ = _ := by rw [Real.rpow_neg_one,one_div]
lemma Qbc {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : (1/2:ℝ)≤‖Qak p s‖ := by
  have hh := norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-s))
  have hb := Qba hp hs
  have hi : 1/(p:ℝ)≤1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
  simp only [norm_one] at hh
  change _≤‖1-(p:ℂ)^(-s)‖
  linarith
lemma QcH {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) : Qak p s≠0 := by
  have hh := Qbc hp hs
  intro he
  rw [he,norm_zero] at hh
  norm_num at hh
lemma Qbb {p : ℕ} (hp : p≠0) (s : ℂ) :
    HasDerivAt (Qak p) ((p:ℂ)^(-s)*Complex.log p) s := by
  have hpC : (p:ℂ)≠0 := by exact_mod_cast hp
  have hh := (hasDerivAt_id s).neg.const_cpow (c := (p:ℂ)) (Or.inl hpC)
  change HasDerivAt (fun z => 1-(p:ℂ)^(-z)) _ s
  convert! hh.const_sub (1:ℂ) using 1 <;> simp
lemma QcG {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 1≤ s.re) :
    ‖logDeriv (Qak p) s‖≤ Real.log (p:ℝ) := by
  have hl : 0≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hlog : ‖Complex.log (p:ℂ)‖=Real.log (p:ℝ) := by
    rw [← Complex.ofReal_natCast,←Complex.ofReal_log (Nat.cast_nonneg p),
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  have hd := Qbc hp hs
  have hn := Qba hp hs
  have hi : 1/(p:ℝ)≤‖Qak p s‖ :=
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)).trans hd
  rw [logDeriv_apply,(Qbb hp.ne_zero s).deriv,
    norm_div,norm_mul,hlog]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hd)).mpr
  calc
    _ ≤ (1/(p:ℝ))*Real.log (p:ℝ) := mul_le_mul_of_nonneg_right hn hl
    _ ≤ ‖Qak p s‖*Real.log (p:ℝ) :=
      mul_le_mul_of_nonneg_right hi hl
    _ = _ := by ring
lemma QcF {q : ℕ} (hq : q≠0) :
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
theorem QcI {q : ℕ} [NeZero q] {s : ℂ} (hs : 1< s.re) :
    logDeriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s =
      (∑ p∈q.primeFactors,logDeriv (Qak p) s)+
        logDeriv riemannZeta s := by
  let e : ℂ→ℂ := fun z => ∏ p∈q.primeFactors,Qak p z
  have he (p : ℕ) (hp : p∈q.primeFactors) : Qak p s≠0 :=
    QcH (Nat.prime_of_mem_primeFactors hp) hs.le
  have hd (p : ℕ) (hp : p∈q.primeFactors) :
      DifferentiableAt ℂ (Qak p) s :=
    (Qbb (Nat.prime_of_mem_primeFactors hp).ne_zero s).differentiableAt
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
  have hprod : logDeriv e s=∑ p∈q.primeFactors,logDeriv (Qak p) s :=
    logDeriv_prod he hd
  rw [hprod] at hh
  exact hh
theorem QcJ {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1< s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (1:DirichletCharacter ℂ q)) s-
      logDeriv riemannZeta s‖≤ Real.log (q:ℝ) := by
  rw [QcI hs,add_sub_cancel_right]
  calc
    _ ≤ ∑ p∈q.primeFactors,‖logDeriv (Qak p) s‖ := norm_sum_le _ _
    _ ≤ ∑ p∈q.primeFactors,Real.log (p:ℝ) :=
      sum_le_sum (fun p hp => QcG
        (Nat.prime_of_mem_primeFactors hp) hs.le)
    _ ≤ _ := QcF (NeZero.ne q)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical
variable {q : ℕ}
noncomputable def Qat (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
lemma Qcd {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith
lemma Qcb (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma Qcf (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, Qcb n hn t, mul_one]
  exact χ.norm_le_one _
lemma Qcc (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]
lemma QaY (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (Qat χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [Qat, Complex.ofReal_mul]
  ring
lemma Qb7 (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod q) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]
lemma Qca (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (Qat χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (Qat (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [Qcc σ n hn,
    QaY χ σ t n hn,
    QaY (χ ^ 2) σ (2 * t) n hn,
    Qb7]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := Qcd (Qcf χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]
theorem Qb9 (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (Qat χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (Qat (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (Qca χ σ t)
lemma QaZ [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (Qat χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
theorem Qb8 [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := Qb9 χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    QaZ χ (by simpa using hσ),
    QaZ (χ ^ 2) (by simpa using hσ)] at h
  exact h
end TPC
end OAI
namespace Erdos970
open scoped BigOperators Topology
open Real _root_.Set Filter Topology MeasureTheory
open scoped BigOperators Topology
open Metric _root_.Set Filter Asymptotics BigOperators
noncomputable def logDerivZeta (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
lemma Z0bound_aux :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -(deriv riemannZeta / riemannZeta) ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := by
  let F := fun s : ℂ => -(deriv riemannZeta / riemannZeta) s - (s - 1)⁻¹
  have h_F_bigO : F =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
    have h_fun_eq : F = (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) := by
      ext s
      simp only [F, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, neg_div]
    rw [h_fun_eq]
    exact QaS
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
lemma Qdl : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → (- (logDerivZeta ((1 : ℂ) + δ))).re ≤ 1 / δ + C0 := by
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
lemma Z0bound_const [Fact AtOne] :
  ∃ C > 1, ∀ (δ : ℝ) (_hδ : δ > 0),
    ‖ -logDerivZeta ((1 : ℂ) + δ) - (1 / (δ : ℂ))‖ ≤ C := Fact.out (p := AtOne)
lemma QaH (n : ℕ) (σ : ℝ) (_hσ : 1 < σ) : ∃ r ≥ (0:ℝ), ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r : ℂ) := by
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
lemma QbF (σ : ℝ) (hσ : 1 < σ) :
  ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ =
    (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
  classical
  let s : ℂ := (σ : ℂ)
  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  let u : ℕ → ℂ := fun n => LSeries.term f s n
  have hs_re : 1 < s.re := by simpa using! hσ
  have hsum_term : Summable (fun n : ℕ => LSeries.term f s n) := by
    simpa [f] using! (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs_re)
  have hsum_u : Summable u := hsum_term
  have hL_eq : (∑' n : ℕ, LSeries.term f s n) = - deriv riemannZeta s / riemannZeta s :=
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs_re)
  have hsum_eq : (∑' n, u n) = - deriv riemannZeta s / riemannZeta s := by
    simpa [u] using hL_eq
  have hterm_as_div : ∀ n,
      u n = ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) := by
    intro n; by_cases h0 : n = 0
    ·         
      subst h0; simp [u, LSeries.term, f, s]
    ·         
      simp [u, LSeries.term, f, s, h0]
  let r : ℕ → ℝ := fun n => Classical.choose (QaH n σ hσ)
  have hr_nonneg : ∀ n, 0 ≤ r n := by
    intro n; exact (Classical.choose_spec (QaH n σ hσ)).1
  have hr_cast : ∀ n,
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r n : ℂ) := by
    intro n; exact (Classical.choose_spec (QaH n σ hσ)).2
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
  have h_left : ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖
      = ‖∑' n, u n‖ := by
    have : - deriv riemannZeta s / riemannZeta s = ∑' n, u n := by simpa [hsum_u_as_real] using hsum_eq.symm
    simp [s, this]
  have h_mid : ‖∑' n, u n‖ = S := by
    have : ‖((S : ℝ) : ℂ)‖ = S := by simp [Complex.norm_real, abs_of_nonneg hS_nonneg]
    simpa [S, hsum_u_as_real] using this
  have h_right : (∑' n : ℕ, ‖u n‖) = S := by simp [S, hnorm_fun]
  calc
    ‖- deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖
        = ‖∑' n, u n‖ := h_left
    _ = S := h_mid
    _ = (∑' n : ℕ, ‖u n‖) := h_right.symm
    _ = (∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))‖) := by
          simp [hpoint_norm]
open _root_.Set Function Filter _root_.Complex _root_.Real
end Erdos970
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma Qcj {D H delta eps : ℝ}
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem Qa7 [Fact DiskBounds] : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B β : ℝ), 0 < r → r ≤ r₀ → 3 * r < |t| → 1 ≤ B →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖Qab χ r t z‖ ≤ Real.exp B) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
        ‖Qab (χ ^ 2) r (2 * t) z‖ ≤ Real.exp B) →
      1 - c * r / B ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨δ₀, hδ₀, Z, hZ, hzeta⟩ := Erdos970.Qdl
  let D := 3 * Z + (5 / 3 : ℝ) * Qad + 2
  have hC := Qax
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
  have hc := Qcz χ hr ht hBp hg
    (σ := 1 + δ) (by linarith) (by linarith) hβr hβ1.le hz
  have hs := Qcy (χ ^ 2) hr ht2 hBp hg2
    (σ := 1 + δ) (by linarith) (by linarith)
  have hz0 := hzeta δ hδ hδsmall
  have hp := Qb8 χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz0
  rw [← hpoint] at hz0
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hBr : 1 ≤ B / r := (le_div_iff₀ hr).mpr (by linarith)
  have hcost : 3 * Z + 5 * (Qad * B / (3 * r)) ≤
      D * (B / r) := by
    have hZbr := mul_le_mul_of_nonneg_left hBr (show 0 ≤ 3 * Z by positivity)
    have hid : 5 * (Qad * B / (3 * r)) =
        ((5 / 3 : ℝ) * Qad) * (B / r) := by ring
    rw [hid]
    dsimp [D]
    nlinarith [div_nonneg hBp.le hr.le]
  have hpos : 0 ≤ 3 / δ + D * (B / r) - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz0 (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have he : 3 * (1 / δ + Z) +
        4 * (Qad * B / (3 * r) - 1 / (δ + ε)) +
        Qad * B / (3 * r) =
        3 / δ + (3 * Z + 5 * (Qad * B / (3 * r))) -
          4 / (δ + ε) := by ring
    rw [he] at hm
    linarith only [hp.trans hm, hcost]
  have hδeq : δ = 1 / (10 * D * (B / r)) := by dsimp [δ]; field_simp
  exact (not_lt_of_ge hpos)
    (Qcj hD (div_pos hBp hr) hδeq hε hεu)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped BigOperators Classical
theorem Qcx [Fact DiskBounds] : ∃ K r₀ : ℝ, 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖Qab χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖Qab (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 < σ → σ ≤ 1 + r →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c, r₀, hc, hr₀, hstrip⟩ := Qa7
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let K := Qad / 3 + P / c
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos Qax (by norm_num)) (div_pos hP hc)
  refine ⟨K, r₀, hK, hr₀, ?_⟩
  intro q _ χ r t B σ hr hrr ht hB hg hσ hσ2
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have ht3 : 3 * r < |t| := by linarith
  have hlocal := hg t (by simpa using (show 0 ≤ 3 * r by positivity))
  have hz := QaB hr (by linarith) hσ2
  have hn : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qac r σ)) ≠ 0 := by
    rw [Qap hr]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro he; have hre := congrArg Complex.re he; simp at hre; linarith)) (by simpa using hσ.le)
  have hsep : ∀ ρ ∈ mrtDiskZeros (Qab χ r t),
      c / (3 * B) ≤ ‖Qac r σ - ρ‖ := by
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
      exact QaL χ hr hρ
    have hgap : c * r / B ≤ σ - (mrtMovingPoint r t ρ).re := by linarith
    have hre : (Qac r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, Qac, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = (c * r / B) / (3 * r) := by field_simp
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (Qac r σ - ρ).re := hre.symm
      _ ≤ |(Qac r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := Qa5 χ hr ht3 hBp hlocal.1 hz hn
    (show 0 < c / (3 * B) by positivity) hsep
  rw [Qap hr] at hh
  apply hh.trans
  change ((Qad + P / (c / (3 * B))) * B) / (3 * r) ≤ _
  have hmul : Qad * B ≤ Qad * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) Qax.le
  have heq : P / (c / (3 * B)) = 3 * P * B / c := by field_simp
  rw [heq]
  have halg : (Qad + 3 * P * B / c) * B / (3 * r) =
      (Qad * B / 3 + (P / c) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped Classical Topology
theorem Qag.logderiv [Fact DiskBounds] (h : Qag) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 < σ → σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨K, r₂, hK, hr₂, hb⟩ := Qcx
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
  have hw : 1 ≤ mrtVKWeight q (2 * t) := Qay hH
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Metric Set Filter
open scoped Topology
noncomputable def Qan (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex HurwitzZeta
open scoped BigOperators Classical
noncomputable def Qar (χ : DirichletCharacter ℂ 5) (n : ℕ) : ℂ :=
  χ (n : ZMod 5) * (ArithmeticFunction.vonMangoldt n : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
noncomputable def Qas (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))
lemma Qb2 {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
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
lemma Qb1 (σ t : ℝ) :
    t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h1 : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have h2 : |t| ≤ ‖z + 1‖ := by simpa [z] using Complex.abs_im_le_norm (z + 1)
  have hm := mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
  simpa only [← sq, sq_abs, norm_mul] using hm
lemma Qb4 {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖Qas x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  have hd := Qb2 hσ t
  rw [Qas, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp hd).trans_eq (by
    field_simp)
lemma Qb3 {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖Qas x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ x ^ σ / t ^ 2 := by
  rw [Qas, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (sq_pos_of_ne_zero ht)
    (Qb1 σ t)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical
lemma Qb5 (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (Qar χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set Erdos970 MeasureTheory intervalIntegral
lemma Qb6 {f : ℂ → ℂ} {σ T D : ℝ}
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction Erdos970
open scoped BigOperators
lemma Qb0 (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖Qar χ n‖ ≤ ‖(vonMangoldt n : ℂ)‖ := by
  unfold Qar
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq
    (one_mul _)
lemma QbZ (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simpa [s] using hσ
  have hsum := χ.LSeriesSummable_twist_vonMangoldt hs
  have hsum0 := LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have hterm (n : ℕ) : ‖LSeries.term (Qar χ) s n‖ ≤
      ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖ := by
    have he : ‖LSeries.term (Qar χ) s n‖ =
        ‖LSeries.term (Qar χ) (σ : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, s, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    rw [he]
    exact LSeries.norm_term_le _ (Qb0 χ n)
  have heq : (∑' n, ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖) =
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
    rw [QbF σ hσ]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero hn]
  rw [← Qb5 χ hs]
  change ‖∑' n, LSeries.term (Qar χ) s n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hsum0.norm).trans_eq heq)
theorem QbY [Fact AtOne] : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (δ t : ℝ), 0 < δ →
      ‖-deriv (DirichletCharacter.LFunction χ) (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1 / δ + C := by
  obtain ⟨C, hC, hbound⟩ := Z0bound_const
  refine ⟨C, lt_trans zero_lt_one hC, ?_⟩
  intro χ δ t hδ
  have hmain := QbZ χ (by linarith : 1 < 1 + δ) t
  have hz := hbound δ hδ
  have hz' : ‖-deriv riemannZeta (((1 + δ : ℝ) : ℂ)) /
      riemannZeta (((1 + δ : ℝ) : ℂ)) - 1 / (δ : ℂ)‖ ≤ C := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one, logDerivZeta, neg_div] using hz
  have hn : ‖(1 : ℂ) / (δ : ℂ)‖ = 1 / δ := by
    simp [abs_of_pos hδ]
  have hb := norm_le_insert' (-deriv riemannZeta (((1 + δ : ℝ) : ℂ)) /
      riemannZeta (((1 + δ : ℝ) : ℂ))) (1 / (δ : ℂ))
  exact hmain.trans (hb.trans (by rw [hn]; linarith))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical ComplexConjugate
theorem Qda {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ t ∈ S, ∑ s ∈ S,
      ‖Qae K (fun n => (w n:ℂ)) freq (t-s)‖ ≤ B) :
    (∑ t ∈ S, ‖Qae K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      B * ∑ n ∈ K, w n*‖a n‖^2 := by
  let A := fun t n => (Real.sqrt (w n):ℂ)*Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I)
  let b := fun n => (Real.sqrt (w n):ℂ)*a n
  have hs (n : ι) (hn : n ∈ K) : (Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ) = w n := by
    exact_mod_cast Real.mul_self_sqrt (hw n hn)
  have hp (t s : ℝ) : (∑ n ∈ K, A t n * conj (A s n)) =
      Qae K (fun n => (w n:ℂ)) freq (t-s) := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, Qae]
    rw [map_mul, conj_ofReal]
    calc
      _ = ((Real.sqrt (w n):ℂ)*(Real.sqrt (w n):ℂ)) *
          (Complex.exp (((freq n*t:ℝ):ℂ)*Complex.I) *
            conj (Complex.exp (((freq n*s:ℝ):ℂ)*Complex.I))) := by ring
      _ = _ := by
        rw [hs n hn, mrt_phase_pair]
        rw [show freq n*t-freq n*s = freq n*(t-s) by ring]
  have he (t : ℝ) : (∑ n ∈ K, A t n*b n) =
      Qae K (fun n => (w n:ℂ)*a n) freq t := by
    apply sum_congr rfl
    intro n hn
    dsimp only [A, b, Qae]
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
  simpa only [he, hm] using Qcn S K A b hB hr
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QaX {ι : Type*} (S : Finset ι) (x : ι → ℝ)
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
lemma QbX {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (δ b : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |x i - x j|) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b + δ)).card ≤ 2 := by
  let P := S.filter (fun i => b ≤ x i ∧ x i < b + δ)
  let Q := S.filter (fun i => b ≤ -x i ∧ -x i < b + δ)
  have hP : P.card ≤ 1 := QaX S x δ b hsep
  have hQ : Q.card ≤ 1 := by
    apply QaX S (fun i => -x i) δ b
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qc1 {ι : Type*} (S : Finset ι) (x : ι → ℝ)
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
      (QbX S x 1 j hsep)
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
  have htail := QcK (by norm_num : (0:ℝ)<1) L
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
theorem Qdb {ι : Type*} (K : Finset ι)
    (w freq : ι → ℝ) (a : ι → ℂ) (hw : ∀ n ∈ K, 0 ≤ w n)
    (S : Finset ℝ) (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖Qae K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖Qae K (fun n => (w n:ℂ)*a n) freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ K, w n*‖a n‖^2 := by
  apply Qda K w freq a hw S (by positivity)
  intro t ht
  have hc : (∑ s ∈ S, 1/(1+(t-s)^2)) ≤ 8 := by
    apply Qc1 S (fun s => t-s)
    intro s hs u hu hsu
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hsep s hs u hu hsu
  calc
    _ ≤ ∑ s ∈ S, (A/(1+(t-s)^2)+D) := sum_le_sum (fun s hs => hkernel t ht s hs)
    _ = A*(∑ s ∈ S, 1/(1+(t-s)^2))+(S.card:ℝ)*D := by
      simp only [sum_add_distrib, div_eq_mul_inv, mul_sum, sum_const, nsmul_eq_mul,
        one_mul]
    _ ≤ A*8+(S.card:ℝ)*D := add_le_add (mul_le_mul_of_nonneg_left hc hA) le_rfl
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex
open scoped Classical
theorem Qbh {ι : Type*}
    (K P : Finset ι) (hPK : P ⊆ K) (w freq : ι → ℝ) (a : ι → ℂ)
    (hw : ∀ n ∈ K, 0 ≤ w n) (hwP : ∀ n ∈ P, 0 < w n)
    (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖Qae K (fun n => (w n:ℂ)) freq (t-s)‖ ≤
        A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖Qae P a freq t‖^2) ≤
      (8*A+(S.card:ℝ)*D) * ∑ n ∈ P, ‖a n‖^2/w n := by
  let b := fun n => if n ∈ P then a n/(w n:ℂ) else 0
  have hb (n : ι) (hn : n ∈ P) : (w n:ℂ)*b n = a n := by
    have hnz : (w n:ℂ) ≠ 0 := by exact_mod_cast (hwP n hn).ne'
    dsimp only [b]
    rw [if_pos hn]
    field_simp
  have he (t : ℝ) : Qae K (fun n => (w n:ℂ)*b n) freq t =
      Qae P a freq t := by
    unfold Qae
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
  have h := Qdb K w freq b hw S hsep hA hD hkernel
  simpa only [he, hmass] using h
theorem Qc7 (K P : Finset ℕ) (hPK : P ⊆ K)
    (hP : ∀ p ∈ P, p.Prime) (ψ : ℕ → ℝ)
    (hψ : ∀ n ∈ K, 0 ≤ ψ n) (hψP : ∀ p ∈ P, 1 ≤ ψ p)
    (a : ℕ → ℂ) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hkernel : ∀ t ∈ S, ∀ s ∈ S,
      ‖Qae K
        (fun n => (ψ n * ArithmeticFunction.vonMangoldt n:ℝ))
        (fun n => -Real.log (n:ℝ)) (t-s)‖ ≤ A/(1+(t-s)^2)+D) :
    (∑ t ∈ S, ‖Qae P a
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
  have hh := Qbh K P hPK w
    (fun n => -Real.log (n:ℝ)) a
    (fun n hn => mul_nonneg (hψ n hn) ArithmeticFunction.vonMangoldt_nonneg)
    hwP S hsep hA hD hkernel
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum (fun p hp =>
    div_le_div_of_nonneg_left (sq_nonneg _) (hlog p hp) (hlow p hp))
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
def QaU : Prop :=
  ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) →
    ∀ (a : ℕ → ℂ) (S : Finset ℝ),
    (∀ t ∈ S, |t| ≤ Real.exp L) →
    (∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) →
    (∑ t ∈ S, ‖Qae P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      C*(Y+(S.card:ℝ)*Y*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2)*
        ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
open scoped Classical
lemma Qcg {a : ℝ} (ha : (2 / 3 : ℝ) < a) :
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
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
open scoped Topology
lemma Qbg {L t : ℝ} (hL : Real.log 11 ≤ L) (hL0 : 0 ≤ L)
    (ht : |t| ≤ 4 * Real.exp (2 * L)) : mrtVKLog (2 * t) ≤ 3 * L := by
  have hE : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : |2 * t| + 3 ≤ 11 * Real.exp (2 * L) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have he := Real.log_le_log (by positivity : 0 < |2 * t| + 3) hh
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at he
  exact he.trans (by linarith)
lemma Qc3 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ 4 * Real.exp (2 * L) →
      L ^ (-(3 / 4 : ℝ)) ≤ c * mrtVKRadius (2 * t) / mrtVKWeight 1 (2 * t) ∧
      (mrtVKWeight 1 (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) ≤ L ^ 2 := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).bound
    (show 0 < c / 12 by positivity)
  have hd := Qcg (a := 2) (by norm_num)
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
  have hHup := Qbg hL11 hL.le ht
  have hW : mrtVKWeight 1 (2 * t) ≤ 4 * Real.log L := by
    have hh := Real.log_le_log hHp hHup
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hL.ne'] at hh
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    simp only [mrtVKWeight, Nat.cast_one, Real.log_one, add_zero]
    linarith
  have hW0 : 0 < mrtVKWeight 1 (2 * t) :=
    zero_lt_one.trans_le (Qay (q := 1) hH)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem QcD [Fact DiskBounds] : ∃ c K r₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < r₀ ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q),
    ∀ (r t B σ : ℝ), 0 < r → r ≤ r₀ → 6 * r < |t| → 1 ≤ B →
      (∀ v : ℝ, |v - t| ≤ 3 * r →
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖Qab χ r v z‖ ≤ Real.exp B) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (15 / 16),
          ‖Qab (χ ^ 2) r (2 * v) z‖ ≤ Real.exp B)) →
      1 - c * r / B ≤ σ → σ ≤ 1 + r →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K * B ^ 2 / r := by
  obtain ⟨c₀, r₀, hc₀, hr₀, hstrip⟩ := Qa7
  let d := min c₀ (1 / 2)
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  let K := Qad / 3 + 2 * P / d
  have hd : 0 < d := lt_min hc₀ (by norm_num)
  have hdc : d ≤ c₀ := min_le_left _ _
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos (div_pos Qax (by norm_num)) (by positivity)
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
  have hz := QaB hr (by linarith) hσ2
  have hn' : DirichletCharacter.LFunction χ (mrtMovingPoint r t (Qac r σ)) ≠ 0 := by
    rwa [Qap hr]
  have hsep : ∀ ρ ∈ mrtDiskZeros (Qab χ r t),
      d / (6 * B) ≤ ‖Qac r σ - ρ‖ := by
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
      exact QaL χ hr hρ
    have hgap : (d * r / B) / 2 ≤ σ - (mrtMovingPoint r t ρ).re := by
      rw [hdelt] at hσ
      linarith
    have hre : (Qac r σ - ρ).re =
        (σ - (mrtMovingPoint r t ρ).re) / (3 * r) := by
      simp only [Complex.sub_re, Qac, Complex.ofReal_re, mrtMovingPoint,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
      field_simp
      ring
    calc
      _ = ((d * r / B) / 2) / (3 * r) := by field_simp; norm_num
      _ ≤ (σ - (mrtMovingPoint r t ρ).re) / (3 * r) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      _ = (Qac r σ - ρ).re := hre.symm
      _ ≤ |(Qac r σ - ρ).re| := le_abs_self _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hh := Qa5 χ hr ht3 hBp hlocal.1 hz hn'
    (show 0 < d / (6 * B) by positivity) hsep
  rw [Qap hr] at hh
  refine ⟨hn, hh.trans ?_⟩
  change ((Qad + P / (d / (6 * B))) * B) / (3 * r) ≤ _
  have hmul : Qad * B ≤ Qad * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) Qax.le
  have heq : P / (d / (6 * B)) = 6 * P * B / d := by field_simp
  rw [heq]
  have halg : (Qad + 6 * P * B / d) * B / (3 * r) =
      (Qad * B / 3 + (2 * P / d) * B ^ 2) / r := by ring
  rw [halg]
  apply div_le_div_of_nonneg_right _ hr.le
  dsimp [K]
  nlinarith only [hmul]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped Classical Topology
theorem Qag.strip_logderiv [Fact DiskBounds] (h : Qag) :
    ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ 0 < T ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| →
      1 - c * mrtVKRadius (2 * t) / mrtVKWeight q (2 * t) ≤ σ →
      σ ≤ 1 + mrtVKRadius (2 * t) / 16 →
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * (mrtVKWeight q (2 * t)) ^ 2 * (mrtVKLog (2 * t)) ^ (2 / 3 : ℝ) := by
  obtain ⟨D, T, r₁, hD, hT, hr₁, _, hg⟩ := h.local_disks
  obtain ⟨c, K, r₂, hc, hK, hr₂, hb⟩ := QcD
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
  have hw : 1 ≤ mrtVKWeight q (2 * t) := Qay hH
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
theorem Qbj [Fact AtOne] : ∃ C : ℝ, 0 < C ∧
    ∀ δ t : ℝ, 0 < δ →
      ‖deriv riemannZeta (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / δ + C := by
  obtain ⟨C, hC, hb⟩ := QbY
  refine ⟨C + Real.log 5, by positivity, ?_⟩
  intro δ t hδ
  let s : ℂ := (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hs : 1 < s.re := by simpa [s] using hδ
  have he := QcJ (q := 5) hs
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped Topology
theorem Qag.zeta_right_growth [Fact AtOne] [Fact DiskBounds] (h : Qag) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ σ t : ℝ, T ≤ |t| → 1 < σ →
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (mrtVKLog (2 * t)) ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, hT₀, hb⟩ := h.logderiv
  obtain ⟨C₁, hC₁, hright⟩ := Qbj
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
  have hw0 : 0 ≤ mrtVKWeight 1 (2 * t) := zero_le_one.trans (Qay (q := 1) hH)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Metric Set Filter
open scoped Topology
theorem Qdd (B : ℝ) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ s : ℂ,
      1 - a ≤ s.re → ‖s‖ ≤ B → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖Qan s‖ ≤ C := by
  let U := |B| + 1
  obtain ⟨σ₀, hσ₀, hz⟩ := Erdos970.Qbu U
  let A := max σ₀ (1 / 2)
  have hA : A < 1 := max_lt hσ₀ (by norm_num)
  have hAh : 1 / 2 ≤ A := le_max_right _ _
  have hnon (s : ℂ) (hs : A ≤ s.re) (hn : ‖s‖ ≤ U) : riemannZeta s ≠ 0 := by
    have hi := (Complex.abs_im_le_norm s).trans hn
    have hh := hz s.im hi s.re ((le_max_left _ _).trans hs)
    simpa only [Complex.re_add_im] using hh
  obtain ⟨C₀, hC₀⟩ := Erdos970.QaS.bound
  have he : ∀ᶠ s : ℂ in 𝓝[({1}ᶜ)] 1, ‖Qan s‖ ≤ C₀ := by
    filter_upwards [hC₀] with s hs
    simpa only [Qan, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  let K : Set ℂ := closedBall 0 U ∩ {s : ℂ | A ≤ s.re}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) U).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hE : IsCompact (K \ ball (1 : ℂ) r) := hK.diff isOpen_ball
  have hcont : ContinuousOn Qan (K \ ball (1 : ℂ) r) := by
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped Topology
theorem Qag.zeta_sparse_rectangle [Fact AtOne] [Fact DiskBounds] (h : Qag) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L : ℝ, L₀ ≤ L → ∀ s : ℂ,
      1 - L ^ (-(3 / 4 : ℝ)) ≤ s.re → s.re ≤ 2 →
      |s.im| ≤ 4 * Real.exp (2 * L) → s ≠ 1 →
        riemannZeta s ≠ 0 ∧ ‖Qan s‖ ≤ C * L ^ 2 := by
  obtain ⟨c, C₀, T₀, hc, hC₀, hT₀, hstrip⟩ := h.strip_logderiv
  obtain ⟨C₁, T₁, hC₁, hT₁, hright⟩ := h.zeta_right_growth
  let T := max 2 (max T₀ T₁)
  obtain ⟨a, B, ha, _, hB, hcompact⟩ := Qdd (T + 2)
  have hdecay := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
    (gt_mem_nhds (lt_min ha (by norm_num : (0 : ℝ) < 1 / 2)))
  have he := (Qc3 hc).and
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
    have hH := Qbg hL11 (by linarith) ht
    have hsrep : ((s.re : ℂ) + Complex.I * (s.im : ℂ)) = s := by
      rw [mul_comm]
      exact Complex.re_add_im s
    have hg : riemannZeta s ≠ 0 ∧
        ‖deriv riemannZeta s / riemannZeta s‖ ≤ (C₀ + 9 * C₁) * L ^ 2 := by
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
    unfold Qan
    have hh := norm_sub_le (-deriv riemannZeta s / riemannZeta s) ((s - 1)⁻¹)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter Set
open scoped Topology
lemma Qbi {s : ℂ} {B D : ℝ}
    (hc : ‖Qan s‖ ≤ B) (hi : ‖(s - 1)⁻¹‖ ≤ D) :
    ‖-deriv riemannZeta s / riemannZeta s‖ ≤ B + D := by
  have hh := norm_add_le (Qan s) ((s - 1)⁻¹)
  have he : Qan s + (s - 1)⁻¹ =
      -deriv riemannZeta s / riemannZeta s := by
    unfold Qan
    ring
  rw [he] at hh
  exact hh.trans (add_le_add hc hi)
theorem Qag.riesz_boundary [Fact AtOne] [Fact DiskBounds] (h : Qag) :
    ∃ K L₀ : ℝ, 0 < K ∧ ∀ L : ℝ, L₀ ≤ L → 1 ≤ L →
      L ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 → ∀ b T u : ℝ,
      1 < b → b ≤ 2 → 2 ≤ T → T ≤ 2 * Real.exp (2 * L) → |u| ≤ T / 2 →
      (∀ s ∈ Rectangle
        (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
        s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0) ∧
      (∀ t ∈ Icc (-T) T,
        ‖-deriv riemannZeta
            (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
          riemannZeta
            (((1 - L ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤
          K * L ^ 2) ∧
      (∀ σ ∈ Icc (1 - L ^ (-(3 / 4 : ℝ))) b, ∀ t : ℝ, |t| = T →
        ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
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
    exact (Qbi hc hi).trans_eq (by ring)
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
    exact (Qbi hc hi).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory
open scoped Classical
noncomputable def mrtRieszSquare (x : ℝ) : ℂ :=
  (((max (1 - x) 0) ^ 2 : ℝ) : ℂ)
noncomputable def mrtRieszKernel (x : ℝ) (s : ℂ) : ℂ :=
  2 * (x : ℂ) ^ s / (s * (s + 1) * (s + 2))
lemma QaP {s : ℂ} (hs : 0 < s.re) :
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
lemma QcX : Continuous mrtRieszSquare := by
  unfold mrtRieszSquare
  fun_prop
lemma QaN (x : ℝ) (s : ℂ) :
    mrtRieszKernel x s = Qas x s * (2 / (s + 2)) := by
  unfold mrtRieszKernel Qas
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
lemma QaC {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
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
  rw [QaN, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans
    (Qb4 hx hσ t)
lemma QaO {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h2 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 2 ≠ 0 := by
    intro t he
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith
  have hc : Continuous (fun t : ℝ => mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp only [QaN]
    apply Continuous.mul
    · unfold Qas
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
    (Filter.Eventually.of_forall (QaC hx hσ))
lemma QcY {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin mrtRieszSquare) σ := by
  apply (QaO (by norm_num : (0 : ℝ) < 1) hσ).congr
  filter_upwards [] with t
  have hs : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa using (show 0 < σ by linarith)
  rw [(QaP hs).2]
  simp [mrtRieszKernel]
theorem QcP {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qaf (mrtRieszKernel x) σ = mrtRieszSquare (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ mrtRieszSquare (one_div_pos.mpr hx)
    (QaP (by simpa using hsp)).1
    (QcY hσ) (QcX.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin mrtRieszSquare ((σ : ℂ) + (t : ℂ) * Complex.I) =
          mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (QaP (by simpa using hsp)).2]
    unfold mrtRieszKernel
    ring
  have hconst : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [Erdos970.Qaf, Erdos970.Qaj, mellinInv,
    smul_eq_mul, ← mul_assoc, hconst]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (hpoint t).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Erdos970
open scoped BigOperators
lemma Qbe (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * mrtRieszKernel x s =
      a n * mrtRieszKernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold mrtRieszKernel
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring
lemma QcZ (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [Qbe a hn hx]
    exact (QaO (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)
lemma Qc0 (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  congr 1
  simp [LSeries.norm_term_eq]
theorem QcW (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    Qaf (fun s => LSeries a s * mrtRieszKernel x s) σ =
      ∑' n : ℕ, Qaf
        (fun s => LSeries.term a s n * mrtRieszKernel x s) σ := by
  have hi := QaO hx hσ
  have hterms := fun n => QcZ a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [Qc0, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [Qaf, Qaj, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm
lemma Qbf (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Qaf (fun s => LSeries.term a s n * mrtRieszKernel x s) σ =
      a n * mrtRieszSquare ((n : ℝ) / x) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * mrtRieszKernel x s) =
      fun s => a n * mrtRieszKernel (x / (n : ℝ)) s := by
    funext s
    exact Qbe a hn hx s
  rw [hk]
  have hconst : Qaf (fun s => a n * mrtRieszKernel (x / (n : ℝ)) s) σ =
      a n * Qaf (mrtRieszKernel (x / (n : ℝ))) σ := by
    simp only [Qaf, Qaj, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst, QcP (div_pos hx hn') hσ]
  congr 2
  field_simp
theorem QcN (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    Qaf (fun s => LSeries a s * mrtRieszKernel x s) σ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * mrtRieszSquare ((n : ℝ) / x) := by
  rw [QcW a hx hσ ha]
  have hz : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      Qaf (fun s => LSeries.term a s n * mrtRieszKernel x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [Qaf, Qaj]
    · rw [Qbf a hn0 hx hσ]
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
  exact Qbf a (by have hh := (Finset.mem_Icc.mp hn).1; omega) hx hσ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QbA {Y : ℝ} (hY : 2 ≤ Y)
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
theorem QbB {Y : ℝ} (hY : 2 ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (a : ℕ → ℂ) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
    (∑ t ∈ S, ‖Qae P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      (2*Real.log 4)*(S.card:ℝ)*Y*(∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)) := by
  let D := ∑ p ∈ P, Real.log (p:ℝ)
  have hlog (p : ℕ) (hp : p ∈ P) : 0 < Real.log (p:ℝ) :=
    Real.log_pos (by exact_mod_cast (hP p hp).1.one_lt)
  have hD : 0 ≤ D := sum_nonneg (fun p hp => (hlog p hp).le)
  have hkernel (t s : ℝ) :
      ‖Qae P (fun p => (Real.log (p:ℝ):ℂ))
        (fun p => -Real.log (p:ℝ)) (t-s)‖ ≤ D := by
    unfold Qae
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p hp
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hlog p hp),
      Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  have hh := Qbh P P (Subset.refl _) (fun p => Real.log (p:ℝ))
    (fun p => -Real.log (p:ℝ)) a (fun p hp => (hlog p hp).le) hlog S hsep
    (show (0:ℝ) ≤ 0 by rfl) hD (fun t _ s _ => by simpa using hkernel t s)
  simp only [mul_zero,zero_add] at hh
  have hm : 0 ≤ ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) :=
    sum_nonneg (fun p hp => div_nonneg (sq_nonneg _) (hlog p hp).le)
  calc
    _ ≤ ((S.card:ℝ)*D)*(∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)) := hh
    _ ≤ ((S.card:ℝ)*((2*Real.log 4)*Y))*(∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (QbA hY P hP) (Nat.cast_nonneg _)) hm
    _ = _ := by ring
lemma QbD {L Y : ℝ} (hL : 1 ≤ L)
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
theorem QbC {L Y : ℝ} (hL : 1 ≤ L) (hY : 2 ≤ Y)
    (hscale : Real.log Y ≤ 2*L^(3/4:ℝ)*Real.log L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    (a : ℕ → ℂ) (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ s ∈ S, t≠s → 1 ≤ |t-s|) :
    (∑ t ∈ S, ‖Qae P a (fun p => -Real.log (p:ℝ)) t‖^2) ≤
      (2*Real.log 4)*(Y+(S.card:ℝ)*Y*Real.exp (-Real.log Y/L^(3/4:ℝ))*L^2)*
        ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) := by
  apply (QbB hY P hP a S hsep).trans
  have hm : 0 ≤ ∑ p ∈ P, ‖a p‖^2/Real.log (p:ℝ) := sum_nonneg (fun p hp =>
    div_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_le)))
  have hfactor := mul_le_mul_of_nonneg_left (QbD hL hscale)
    (show 0 ≤ (S.card:ℝ)*Y by positivity)
  apply mul_le_mul_of_nonneg_right _ hm
  have hlog : 0 ≤ 2*Real.log 4 := by positivity
  have hy0 : 0 ≤ Y := by linarith
  nlinarith only [hfactor,hlog,hy0]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qao (Y : ℝ) (n : ℕ) : ℝ :=
  4 * (max (1 - (n : ℝ) / (4 * Y)) 0) ^ 2
noncomputable def Qav (Y : ℝ) : Finset ℕ := Icc 1 ⌊4 * Y⌋₊
lemma QcV (Y : ℝ) (n : ℕ) : 0 ≤ Qao Y n := by
  unfold Qao
  positivity
lemma QcT {Y : ℝ} (hY : 2 ≤ Y) {p : ℕ}
    (hp : p.Prime) (hpY : (p : ℝ) ≤ 2 * Y) : p ∈ Qav Y := by
  apply mem_Icc.mpr
  refine ⟨hp.one_le, (Nat.le_floor_iff (by linarith : 0 ≤ 4 * Y)).mpr ?_⟩
  linarith
lemma QcU {Y : ℝ} (hY : 2 ≤ Y) {p : ℕ}
    (hpY : (p : ℝ) ≤ 2 * Y) : 1 ≤ Qao Y p := by
  have hY0 : 0 < Y := by linarith
  have hr : (p : ℝ) / (4 * Y) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * Y)).mpr
    linarith
  have hm : 1 / 2 ≤ max (1 - (p : ℝ) / (4 * Y)) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  unfold Qao
  nlinarith [sq_nonneg (max (1 - (p : ℝ) / (4 * Y)) 0 - 1 / 2)]
theorem Qc8
    (hkernel : ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
      2 * L ^ (3 / 4 : ℝ) * Real.log L < Real.log Y →
      ∀ u : ℝ, |u| ≤ 2 * Real.exp L →
      ‖Qae (Qav Y)
        (fun n => (Qao Y n * ArithmeticFunction.vonMangoldt n : ℝ))
        (fun n => -Real.log (n : ℝ)) u‖ ≤
          C * Y / (1 + u ^ 2) + C * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2) :
    QaU := by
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
  · apply (QbC hL hY hs P hP a S hsep).trans
    apply mul_le_mul_of_nonneg_right _ hmass
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hfactor
  · have hPK : P ⊆ Qav Y := by
      intro p hp
      exact QcT hY (hP p hp).1 (hP p hp).2.2
    have hh := Qc7 (Qav Y) P hPK
      (fun p hp => (hP p hp).1) (Qao Y)
      (fun n _ => QcV Y n)
      (fun p hp => QcU hY (hP p hp).2.2)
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
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory _root_.Erdos970 Finset ArithmeticFunction
open scoped Classical
noncomputable def Qaq (u : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((u : ℂ) * Complex.I))
noncomputable def Qaa (x u : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta (s + (u : ℂ) * Complex.I) /
    riemannZeta (s + (u : ℂ) * Complex.I)) * mrtRieszKernel x s
lemma Qa3 (u : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (Qaq u) s n =
      LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ))
        (s + (u : ℂ) * Complex.I) n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Qaq, Complex.cpow_neg, Complex.cpow_add _ _ hnC]
    ring
lemma Qct (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (Qaq u) s := by
  have ht : 1 < (s + (u : ℂ) * Complex.I).re := by simpa using hs
  exact (LSeriesSummable_vonMangoldt ht).congr (fun n => (Qa3 u s n).symm)
lemma Qcr (u : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (Qaq u) s =
      -deriv riemannZeta (s + (u : ℂ) * Complex.I) /
        riemannZeta (s + (u : ℂ) * Complex.I) := by
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hs)]
  exact tsum_congr (Qa3 u s)
lemma Qcs (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Qaq u n = (ArithmeticFunction.vonMangoldt n : ℂ) *
      Complex.exp (((-Real.log (n : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold Qaq
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 2
  push_cast
  ring
theorem QcR {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) (u : ℝ) :
    Qaf (Qaa x u) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, Qaq u n * mrtRieszSquare ((n : ℝ) / x) := by
  have he := QcN (Qaq u) hx (by linarith : 1 / 2 ≤ σ)
    (Qct u (by simpa using hσ))
  unfold Qaf Qaj
  unfold Qaf Qaj at he
  rw [← he]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Qaa, Qcr u (by simpa using hσ)]
theorem QcS {Y σ : ℝ} (hY : 0 < Y) (hσ : 1 < σ) (u : ℝ) :
    Qae (Qav Y)
      (fun n => (Qao Y n * ArithmeticFunction.vonMangoldt n : ℝ))
      (fun n => -Real.log (n : ℝ)) u =
        4 * Qaf (Qaa (4 * Y) u) σ := by
  rw [QcR (by positivity) hσ]
  unfold Qae Qav
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [Qcs u (by have h := (mem_Icc.mp hn).1; omega)]
  unfold Qao mrtRieszSquare
  push_cast
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory Erdos970 intervalIntegral
lemma QaM {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    DifferentiableAt ℂ (mrtRieszKernel x) s := by
  unfold mrtRieszKernel
  apply DifferentiableAt.div
  · exact ((hasDerivAt_id s).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt.const_mul 2
  · fun_prop
  · exact mul_ne_zero (mul_ne_zero hs hs1) hs2
lemma Qbd {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖mrtRieszKernel x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * x ^ σ / |t| ^ 3 := by
  have hn : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 2‖ := by
    simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I + 2)
  have hf : ‖(2 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I + 2)‖ ≤ 2 / |t| := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr ht) hn
  rw [QaN, norm_mul]
  calc
    _ ≤ (x ^ σ / t ^ 2) * (2 / |t|) :=
      mul_le_mul (Qb3 hx σ ht) hf (norm_nonneg _) (by positivity)
    _ = _ := by rw [← sq_abs t]; ring
lemma QcQ {x : ℝ} (hx : 0 < x) (u : ℝ) :
    ‖mrtRieszKernel x (1 - (u : ℂ) * Complex.I)‖ ≤ 4 * x / (1 + u ^ 2) := by
  have he : (1 : ℂ) - (u : ℂ) * Complex.I = (1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  simpa using QaC hx (by norm_num : (1 / 2 : ℝ) ≤ 1) (-u)
lemma Qa9 {f : ℝ → ℂ} {T D a : ℝ}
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
lemma QcL {f : ℂ → ℂ} {a b T B : ℝ} {A : ℂ}
    (hab : a ≤ b)
    (hres : Qai f ((a : ℂ) - Complex.I * (T : ℂ))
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
    simp only [Qai, Qah, smul_eq_mul, Complex.sub_re,
      Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, one_mul, zero_sub, sub_zero, add_zero, zero_add]
    ring
  rw [hid, norm_mul]
  have hn : ‖1 / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
    simp [Complex.norm_real, Real.norm_eq_abs,Real.pi_pos.le]
  rw [hn]
  have hm : ‖VIntegral f a (-T) T + HIntegral f a b T - HIntegral f a b (-T)‖ ≤
      ‖VIntegral f a (-T) T‖ + 2 * B * (b - a) := by
    exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))
  calc
    _ ≤ (1 / (2 * Real.pi)) * (‖VIntegral f a (-T) T‖ + 2 * B * (b - a)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter Asymptotics
open scoped Topology
lemma QcO {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (Qaa x u - (fun s =>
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
      -deriv riemannZeta (s + (u : ℂ) * Complex.I) /
        riemannZeta (s + (u : ℂ) * Complex.I) - (s - p)⁻¹)
      =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have hh := Erdos970.QaS.comp_tendsto hadd
    convert! hh using 1
    · funext s
      simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
      congr 1
      dsimp [p]
      ring
  have hk : DifferentiableAt ℂ (mrtRieszKernel x) p := by
    apply QaM hx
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
  have hid : Qaa x u s - mrtRieszKernel x p / (s - p) =
      (-deriv riemannZeta (s + (u : ℂ) * Complex.I) /
        riemannZeta (s + (u : ℂ) * Complex.I) - (s - p)⁻¹) * mrtRieszKernel x s +
          (mrtRieszKernel x s - mrtRieszKernel x p) / (s - p) := by
    unfold Qaa
    ring
  change ‖Qaa x u s - mrtRieszKernel x p / (s - p)‖ ≤ _
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul hs₁ hs₂ (norm_nonneg _) hC₁) hq
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory _root_.Erdos970
open scoped Topology
lemma Qdg {x a b T u : ℝ} (hx : 0 < x)
    (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hu : |u| < T)
    (hzero : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0) :
    Qai (Qaa x u)
      ((a : ℂ) - Complex.I * (T : ℂ)) ((b : ℂ) + Complex.I * (T : ℂ)) =
        mrtRieszKernel x (1 - (u : ℂ) * Complex.I) := by
  have hab : a ≤ b := by linarith
  have hT : 0 < T := (abs_nonneg u).trans_lt hu
  apply Qbt (p := 1 - (u : ℂ) * Complex.I)
  · simpa using hab
  · simp
    linarith
  · rw [QaR]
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
    have hk := QaM hx (s := s)
      (by intro he; have hh := congrArg Complex.re he; simp at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; simp at hh; linarith)
      (by intro he; have hh := congrArg Complex.re he; norm_num at hh; linarith)
    exact ((hd.div hz hn).mul hk).differentiableWithinAt
  · exact QcO hx u
theorem Qde {x a b T u B : ℝ}
    (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b)
    (hu : |u| < T) (hB : 0 ≤ B)
    (hzero : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0)
    (hleft : ∀ t ∈ Icc (-T) T,
      ‖-deriv riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B)
    (hside : ∀ σ ∈ Icc a b, ∀ t : ℝ, |t| = T →
      ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (Qaa x u) b (-T) T‖ ≤
        4 * x / (1 + u ^ 2) +
          (4 * B * x ^ a * Real.pi + 4 * B * x ^ b / T ^ 3 * (b - a)) / (2 * Real.pi) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hT : 0 < T := (abs_nonneg u).trans_lt hu
  have hab : a ≤ b := by linarith
  have hres := Qdg hx0 ha ha1 hb hu hzero
  have hsides (t : ℝ) (ht : |t| = T) : ∀ σ ∈ Icc a b,
      ‖Qaa x u ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * B * x ^ b / T ^ 3 := by
    intro σ hσ
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
    rw [Qaa, norm_mul]
    have hh := mul_le_mul (hside σ hσ t ht) (Qbd hx0 σ ht0)
      (norm_nonneg _) hB
    rw [ht] at hh
    apply hh.trans
    have hp := Real.rpow_le_rpow_of_exponent_le hx hσ.2
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * B by positivity)
    calc
      B * (2 * x ^ σ / T ^ 3) = (2 * B * x ^ σ) / T ^ 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)
  have hv : ‖VIntegral (Qaa x u) a (-T) T‖ ≤
      4 * B * x ^ a * Real.pi := by
    apply Qb6 hT.le (by positivity)
    intro t ht
    rw [Qaa, norm_mul]
    exact (mul_le_mul (hleft t ht) (QaC hx0 ha t)
      (norm_nonneg _) hB).trans_eq (by ring)
  have hh := QcL hab hres
    (hsides T (abs_of_pos hT)) (hsides (-T) (by simp [abs_of_pos hT]))
  have hadd := norm_add_le
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (Qaa x u) b (-T) T - mrtRieszKernel x (1 - (u : ℂ) * Complex.I))
    (mrtRieszKernel x (1 - (u : ℂ) * Complex.I))
  rw [sub_add_cancel] at hadd
  apply hadd.trans
  have hp := QcQ hx0 u
  have hsum : ‖VIntegral (Qaa x u) a (-T) T‖ +
      2 * (2 * B * x ^ b / T ^ 3) * (b - a) ≤
      4 * B * x ^ a * Real.pi + 2 * (2 * B * x ^ b / T ^ 3) * (b - a) := by
    linarith only [hv]
  have hv' := div_le_div_of_nonneg_right hsum (show 0 ≤ 2 * Real.pi by positivity)
  exact (add_le_add (hh.trans hv') hp).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory _root_.Erdos970
lemma Qdf [Fact AtOne] {x b : ℝ} (hx : 0 < x) (hb : 1 < b) (u : ℝ) :
    Integrable (fun t : ℝ => Qaa x u ((b : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hr⟩ := Qbj
  have hB : 0 ≤ 1 / (b - 1) + C := by positivity
  have hc : Continuous (fun t : ℝ => Qaa x u ((b : ℂ) + (t : ℂ) * Complex.I)) := by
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
    have hk := (QaM hx (s := s)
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
  rw [Qaa, norm_mul, neg_div, norm_neg]
  exact (mul_le_mul hh (QaC hx (by linarith) t)
    (norm_nonneg _) hB).trans_eq (by ring)
lemma Qdc {f : ℂ → ℂ} {b T D a : ℝ}
    (hT : 0 < T) (ha : 1 < a)
    (hf : Integrable (fun t : ℝ => f ((b : ℂ) + (t : ℂ) * Complex.I)))
    (hbound : ∀ t : ℝ, T ≤ |t| →
      ‖f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D * |t| ^ (-a)) :
    ‖Qaj f b - VIntegral f b (-T) T‖ ≤
      2 * D * T ^ (1 - a) / (a - 1) := by
  have hu : ‖∫ t in Ioi T, f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * T ^ (1 - a) / (a - 1) := by
    apply Qa9 hT ha
    intro t ht
    simpa only [abs_of_pos (hT.trans ht)] using hbound t
      (by rw [abs_of_pos (hT.trans ht)]; exact ht.le)
  have hd : ‖∫ t in Iic (-T), f ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      D * T ^ (1 - a) / (a - 1) := by
    rw [← integral_comp_neg_Ioi T]
    apply Qa9 hT ha
    intro t ht
    simpa only [abs_neg, abs_of_pos (hT.trans ht)] using hbound (-t)
      (by rw [abs_neg, abs_of_pos (hT.trans ht)]; exact ht.le)
  rw [Qdm (-T) T hf]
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
lemma Qc2 {t u : ℝ} (ht : Real.exp 1 ≤ |t|) (hu : |u| ≤ |t| / 2) :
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
theorem Qag.riesz_far_tail [Fact AtOne] [Fact DiskBounds] (h : Qag) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ x b T u : ℝ,
      0 < x → 1 < b → T₀ ≤ T → |u| ≤ T / 2 →
        ‖Qaj (Qaa x u) b -
          VIntegral (Qaa x u) b (-T) T‖ ≤
            C * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, T₁, hC, hT₁, hg⟩ := h.zeta_right_growth
  refine ⟨1536 * C, max (2 * T₁) (Real.exp 1), by positivity,
    lt_of_lt_of_le (by positivity : 0 < 2 * T₁) (le_max_left _ _), ?_⟩
  intro x b T u hx hb hT hu
  have hT1 : 2 * T₁ ≤ T := (le_max_left _ _).trans hT
  have hTe : Real.exp 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hTe
  have htbound : ∀ t : ℝ, T ≤ |t| →
      ‖Qaa x u ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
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
    have hlog := Qc2 (hTe.trans ht) (hu.trans (by linarith))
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
    rw [Qaa, norm_mul, neg_div, norm_neg]
    apply (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left hp hC.le))
      (Qbd hx b ht0) (norm_nonneg _) (by positivity)).trans_eq
    have htpos := abs_pos.mpr ht0
    have hid : |t| ^ (1 / 2 : ℝ) / |t| ^ (3 : ℕ) = |t| ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub htpos]
      congr 1
      norm_num
    calc
      _ = (1152 * C * x ^ b) * (|t| ^ (1 / 2 : ℝ) / |t| ^ (3 : ℕ)) := by ring
      _ = _ := by rw [hid]
  have hh := Qdc hT0 (by norm_num : (1 : ℝ) < 5 / 2)
    (Qdf hx hb u) htbound
  convert! hh using 1
  norm_num
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
open scoped Topology
lemma Qc9 {x : ℝ} (hx : 8 ≤ x) :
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
lemma Qc6 {L Y : ℝ} (hL : 0 < L) (hY : 2 ≤ Y) :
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
lemma Qc5 (T₀ : ℝ) :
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
lemma Qc4 {L u : ℝ} (hL : 0 ≤ L)
    (hu : |u| ≤ 2 * Real.exp L) : 1 + u ^ 2 ≤ 5 * Real.exp (2 * L) := by
  have hE : 1 ≤ Real.exp (2 * L) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : u ^ 2 ≤ 4 * Real.exp (2 * L) := by
    have hs := sq_le_sq₀ (abs_nonneg u) (by positivity : 0 ≤ 2 * Real.exp L)
    have hp := hs.mpr hu
    rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.exp_nat_mul] at hp
    simpa only [Nat.cast_ofNat] using hp
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter Set _root_.Erdos970
open scoped Topology
lemma QcM {x a b T u B : ℝ}
    (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hb2 : b ≤ 2)
    (hu : |u| < T) (hB : 0 ≤ B)
    (hz : ∀ s ∈ Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
        ((b : ℂ) + Complex.I * (T : ℂ)),
      s + (u : ℂ) * Complex.I ≠ 1 → riemannZeta (s + (u : ℂ) * Complex.I) ≠ 0)
    (hl : ∀ t ∈ Icc (-T) T,
      ‖-deriv riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B)
    (hs : ∀ σ ∈ Icc a b, ∀ t : ℝ, |t| = T →
      ‖-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + (u : ℂ) * Complex.I)‖ ≤ B) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      VIntegral (Qaa x u) b (-T) T‖ ≤
        4 * x / (1 + u ^ 2) + 2 * B * x ^ a + 4 * B * x ^ b / T ^ 3 := by
  have hh := Qde hx ha ha1 hb hu hB hz hl hs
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
theorem Qag.riesz_sparse_kernel [Fact AtOne] [Fact DiskBounds] (h : Qag) :
    ∃ C L₀ : ℝ, 0 < C ∧ ∀ L Y : ℝ, L₀ ≤ L → 1 ≤ L → 2 ≤ Y →
      ∀ u : ℝ, |u| ≤ 2 * Real.exp L →
      ‖Qae (Qav Y)
        (fun n => (Qao Y n * ArithmeticFunction.vonMangoldt n : ℝ))
        (fun n => -Real.log (n : ℝ)) u‖ ≤
          C * Y / (1 + u ^ 2) + C * Y * Real.exp (-Real.log Y / L ^ (3 / 4 : ℝ)) * L ^ 2 := by
  obtain ⟨K, Lr, hK, hb⟩ := h.riesz_boundary
  obtain ⟨D, Tr, hD, hTr, ht⟩ := h.riesz_far_tail
  have he := (Qc5 (max 2 Tr)).and (eventually_ge_atTop Lr)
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
  obtain ⟨hb1, hb2, hxb⟩ := Qc9 hx
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith [Real.rpow_pos_of_pos hL0 (-(3 / 4 : ℝ))]
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by positivity
  have huT : |u| ≤ T / 2 := hu.trans hU
  have huT' : |u| < T := by linarith
  obtain ⟨hz, hl, hs⟩ := hb L hLr hL hδ b T u hb1 hb2 hT2
    (by dsimp [T]; linarith [Real.exp_pos (2 * L)]) huT
  have hf := QcM (by linarith : 1 ≤ x) ha ha1 hb1 hb2 huT'
    (by positivity : 0 ≤ K * L ^ 2) hz hl hs
  have hfar := ht x b T u hx0 hb1 ((le_max_right _ _).trans hT) huT
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I) : ℂ)‖ ≤ 1 := by
    simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    apply (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Real.pi_gt_three]
  have hv : ‖Qaf (Qaa x u) b‖ ≤
      4 * x / (1 + u ^ 2) + 2 * (K * L ^ 2) * x ^ a +
        4 * (K * L ^ 2) * x ^ b / T ^ 3 + D * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
    have hi := norm_add_le
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (Qaa x u) b (-T) T)
      ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Qaj (Qaa x u) b - VIntegral (Qaa x u) b (-T) T))
    have hid : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * VIntegral (Qaa x u) b (-T) T +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (Qaj (Qaa x u) b - VIntegral (Qaa x u) b (-T) T) =
        Qaf (Qaa x u) b := by
      simp only [Qaf, smul_eq_mul]
      ring
    rw [hid] at hi
    have hn := mul_le_mul hnorm hfar (norm_nonneg _) (by positivity)
    have hn' : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Qaj (Qaa x u) b -
          VIntegral (Qaa x u) b (-T) T)‖ ≤
        D * x ^ b * T ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul]
      simpa only [one_mul] using hn
    exact hi.trans (add_le_add hf hn')
  have hfreq := Qc4 hL0.le hu
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hleft : 2 * (K * L ^ 2) * x ^ a ≤ 8 * K * E := by
    have hh := mul_le_mul_of_nonneg_left (Qc6 hL0 hY)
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
  rw [QcS (by linarith : 0 < Y) hb1 u, norm_mul]
  norm_num only [Complex.norm_ofNat]
  have hp : 4 * x / (1 + u ^ 2) = 16 * Z := by dsimp [x, Z]; ring
  have hv' : ‖Qaf (Qaa x u) b‖ ≤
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
  change 4 * ‖Qaf (Qaa x u) b‖ ≤ _
  calc
    _ ≤ 4 * (16 * Z + 8 * K * E + 16 * K * Real.exp 1 * Z +
        4 * D * Real.exp 1 * Z) :=
      mul_le_mul_of_nonneg_left hv' (by norm_num : (0 : ℝ) ≤ 4)
    _ = (64 + 64 * K * Real.exp 1 + 16 * D * Real.exp 1) * Z + 32 * K * E := by ring
    _ ≤ C * Z + C * E := hh
    _ = _ := by dsimp [Z, E]; ring
theorem Qag.prime_sparse [Fact AtOne] [Fact DiskBounds] (h : Qag) :
    QaU := by
  obtain ⟨C, L₀, hC, hb⟩ := h.riesz_sparse_kernel
  exact Qc8 ⟨C, L₀, hC, fun L Y hL₀ hL hY _ u hu =>
    hb L Y hL₀ hL hY u hu⟩
end TPC
end OAI
open Erdos970
theorem OMA.solution : OMA.R_oeis_a349229_R1_H1_R1_H4_R1.H2 := by
  intro hd hz hw
  letI : Fact DiskBounds := ⟨hd⟩
  letI : Fact AtOne := ⟨hz⟩
  exact OAI.TPC.Qag.prime_sparse hw
