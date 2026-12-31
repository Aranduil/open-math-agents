import OMAReductions.R_oeis_a349229_R1_H1_R1_H3_R1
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
def AtTwo : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let D (s:ℂ):=deriv riemannZeta s/riemannZeta s
  ∃ C:ℝ,1< C ∧ ∀ t:ℝ,2< |t|→∀ d:ℝ,0< d ∧ d<1→(-D (1+d+(2*(t:ℝ))*Complex.I)).re≤ C*L (|t|+2)
def PsiBound : Prop :=
  let L:=Real.log
  let E:=Real.exp
  ∃ c:ℝ,0< c ∧ ((fun x:ℝ=>(range ⌊x+1⌋₊).sum ArithmeticFunction.vonMangoldt)-id) =O[atTop] (fun x:ℝ=> x*E (-c*(L x)^(1/2:ℝ)))
end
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
lemma Qbr {D : Set ℂ} (hD : IsCompact D) {Z : Set ℂ} (hZ_inf : Z.Infinite) (hZ_sub_D : Z ⊆ D) :
    ∃ ρ₀ ∈ D, AccPt ρ₀ (Filter.principal Z) :=
  Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf hD hZ_sub_D
lemma Qbx (R : ℝ) (hR : 0 < R) (f : ℂ → ℂ) (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f)) := by
  apply Qbr
  ·                                                
    rw [← lem_ballDR R hR]
    exact lem_DRcompact R hR
  · exact h_Kf_inf
  · exact lemKinDR R hR f
open Filter Metric Set Bornology Function
lemma Qbt (f : ℂ → ℂ)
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
lemma Qbv (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (ρ₀ : ℂ) (hρ₀_in_DR : ρ₀ ∈ Metric.closedBall (0 : ℂ) R)
    (h_acc : AccPt ρ₀ (Filter.principal ({ρ : ℂ | ρ ∈ Metric.ball (0 : ℂ) 1 ∧ f ρ = 0}))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have hρ₀_in_D1 : ρ₀ ∈ Metric.ball (0 : ℂ) 1 := DRinD1 R hR hR' hρ₀_in_DR
  exact Qbt f hf ρ₀ hρ₀_in_D1 h_acc
lemma Qbu (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_rho0 : ∃ ρ₀ ∈ Metric.closedBall (0 : ℂ) R, AccPt ρ₀ (Filter.principal (zerosetKfR R hR f))) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨ρ₀, hρ₀_in_R, h_acc⟩ := h_exists_rho0
  apply Qbv R hR hR' f hf ρ₀ hρ₀_in_R
  exact AccPt.mono h_acc (principal_mono.2 (lemKRinK1 R hR hR' f))
lemma Qbs (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_Kf_inf : Set.Infinite (zerosetKfR R hR f)) :
    EqOn f 0 (Metric.ball (0 : ℂ) 1) := by
  have h_exists_rho0 := Qbx R hR f h_Kf_inf
  exact Qbu R hR hR' f hf h_exists_rho0
lemma Qbq (R : ℝ) (hR : 0 < R) (hR' : R < 1)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h_exists_nonzero : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    Set.Finite (zerosetKfR R hR f) := by
  by_contra h_not_finite
  have h_Kf_inf : Set.Infinite (zerosetKfR R hR f) := h_not_finite
  have h_eq_zero := Qbs R hR hR' f hf h_Kf_inf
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
lemma QaD (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R) (f : ℂ → ℂ)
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
lemma Qbk (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hz : f z = 0) (hfinite : analyticOrderAt f z ≠ ⊤) : analyticOrderAt f z ≥ 1 := by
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
  have h_order_finite : analyticOrderAt f ρ ≠ ⊤ := QaD R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 ρ h_rho_in_KfR1
  have h_f_analytic_at_rho : AnalyticAt ℂ f ρ := by
    apply h_f_analytic
    have h_R1_lt_1 : R1 < 1 := by linarith
    have h_rho_in_R1 : ρ ∈ Metric.closedBall 0 R1 := h_rho_in_KfR1.1
    exact Metric.closedBall_subset_closedBall (le_of_lt h_R1_lt_1) h_rho_in_R1
  exact Qbk f ρ h_f_analytic_at_rho h_f_rho_zero h_order_finite
lemma QaP (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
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
    QaD R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 σ hσ
  rcases (hfσ.analyticOrderAt_ne_top).mp h_order_finite with ⟨g, hgσ, hgσ_ne, h_eq⟩
  have h_eq' : ∀ᶠ z in nhds σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * g z := by
    refine h_eq.mono ?_
    intro z hz
    simpa [smul_eq_mul, analyticOrderNatAt] using hz
  exact ⟨g, hgσ, hgσ_ne, h_eq'⟩
lemma Qbw [Fact DiskBounds] (B R R1 : ℝ) (hB : 1 < B)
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
noncomputable def QaN (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable def Qam (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev Qai (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * Real.pi * I)) • Qam f σ
lemma QdG (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    Qam f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [Qam, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem QaO [CompleteSpace E]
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
    QaN f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
lemma QaM {f : ℂ → ℂ} {p : ℂ}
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
end Erdos970
namespace Erdos970
open _root_.Complex Topology Filter Interval _root_.Set Asymptotics
theorem Qbj {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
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
    QaO hW_mem h_prod_holo h_bdd_W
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
  apply QaM
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
theorem QdE :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert! Qbj univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem Qbm (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem Qbl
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
theorem Qbo {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp
lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem Qbn (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring
theorem QdB {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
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
theorem Qby {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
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
  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := QaO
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
    rw [Qbo, ← g_is_f_minus_pole x_in_u_not_p,
      ← Qbm _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      Qbn]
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
          Qbl h U_is_open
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
      refine Qby b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma Qbi {f : ℂ → ℂ} {p : ℂ}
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
theorem Qbz {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply QaM
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem QdC :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-(deriv riemannZeta / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := QdE
  have hU' : BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := QdB U_in_nhds one_ne_zero hU'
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
  have := Qbz hW ζ_holc W_in_nhds one_ne_zero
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
theorem QdD :
    (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := QdC
  convert! Qbi hU bdd using 2
  rw [neg_div]
open ArithmeticFunction (vonMangoldt)
end Erdos970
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
    exact QdD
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
lemma lem_Z2bound [Fact AtTwo] :
  ∃ C > 1,
     ∀ t : ℝ, 2 < |t| →
      ∀ δ, 0 < δ ∧ δ < 1 →
        (-(logDerivZeta ((1 : ℂ) + (δ : ℝ) + (2 * (t : ℝ)) * Complex.I))).re
          ≤ C * Real.log (abs t + 2) := Fact.out (p := AtTwo)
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
lemma QdF : ∃ δ0 > 0, ∃ C0 ≥ 0, ∀ δ : ℝ, 0 < δ → δ < δ0 → (- (logDerivZeta ((1 : ℂ) + δ))).re ≤ 1 / δ + C0 := by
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
lemma QaE (n : ℕ) (σ : ℝ) (_hσ : 1 < σ) : ∃ r ≥ (0:ℝ), ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r : ℂ) := by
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
lemma Qbp (σ : ℝ) (hσ : 1 < σ) :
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
  let r : ℕ → ℝ := fun n => Classical.choose (QaE n σ hσ)
  have hr_nonneg : ∀ n, 0 ≤ r n := by
    intro n; exact (Classical.choose_spec (QaE n σ hσ)).1
  have hr_cast : ∀ n,
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (σ : ℂ))) = (r n : ℂ) := by
    intro n; exact (Classical.choose_spec (QaE n σ hσ)).2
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
namespace Erdos970
open _root_.Set _root_.Function _root_.Filter _root_.Complex _root_.Real
open _root_.ArithmeticFunction (vonMangoldt)
noncomputable def ChebyshevPsi (x : ℝ) : ℝ :=
  (Finset.range ⌊x + 1⌋₊).sum ArithmeticFunction.vonMangoldt
open ComplexConjugate
open _root_.MeasureTheory
open _root_.Filter Topology
theorem Strong_PNT [Fact PsiBound] : ∃ c > 0,
    (ChebyshevPsi - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)) := Fact.out (p := PsiBound)
end Erdos970
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def Qas (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, Qas one p
def QaC : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped BigOperators Classical
def modFiveResidue (one : Bool) (n : ℕ) : Prop :=
  if one then n % 5 = 1 else n % 5 ≠ 1
noncomputable def Qao (one : Bool) (n : ℕ) : ℝ :=
  if modFiveResidue one n then ArithmeticFunction.vonMangoldt n else 0
noncomputable def modFivePsi (one : Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, Qao one n
noncomputable def Qag (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 5)
lemma QbX (one : Bool) (n : ℕ) :
    ModFivePrime one n ↔ n.Prime ∧ modFiveResidue one n := by
  rfl
lemma Qcz (one : Bool) (n : ℕ) :
    Qas one n =
      if modFiveResidue one n then (if n.Prime then Real.log n else 0) else 0 := by
  by_cases hp : n.Prime <;> by_cases hr : modFiveResidue one n <;>
    simp [Qas, QbX, hp, hr]
lemma Qbe (one : Bool) (n : ℕ) :
    Qao one n - Qas one n =
      if modFiveResidue one n ∧ ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [Qcz]
  by_cases hp : n.Prime
  · simp [Qao, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hr : modFiveResidue one n <;> simp [Qao, hp, hr]
lemma Qdw (one : Bool) (n : ℕ) :
    0 ≤ Qao one n - Qas one n := by
  rw [Qbe]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rfl
lemma Qdv (one : Bool) (n : ℕ) :
    Qao one n - Qas one n ≤
      ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log n else 0) := by
  rw [Qbe]
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, ↓reduceIte, sub_zero]
    split_ifs
    · rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
theorem QaZ (one : Bool) (x : ℝ) :
    0 ≤ modFivePsi one x - modFiveTheta one x ∧
      modFivePsi one x - modFiveTheta one x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hsum : modFivePsi one x - modFiveTheta one x =
      ∑ n ∈ Icc 0 ⌊x⌋₊,
        (Qao one n - Qas one n) := by
    simp only [modFivePsi, modFiveTheta, sum_sub_distrib]
  rw [hsum]
  constructor
  · exact sum_nonneg fun n _ => Qdw one n
  · rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, sum_filter,
      ← sum_sub_distrib]
    exact sum_le_sum fun n _ => Qdv one n
theorem Qb2 (one : Bool) {x : ℝ} (hx : 1 ≤ x) :
    |modFivePsi one x - modFiveTheta one x| ≤ 2 * Real.sqrt x * Real.log x := by
  rw [abs_of_nonneg (QaZ one x).1]
  exact (QaZ one x).2.trans (Chebyshev.psi_sub_theta_le hx)
lemma QbO (n : ℕ) :
    Qao false n + Qao true n =
      ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n % 5 = 1 <;> simp [Qao, modFiveResidue, hn]
lemma QbZ (x : ℝ) :
    modFivePsi false x + modFivePsi true x = Chebyshev.psi x := by
  rw [modFivePsi, modFivePsi, ← sum_add_distrib, Chebyshev.psi_eq_sum_Icc]
  exact sum_congr rfl fun n _ => QbO n
lemma Qa4 (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ 5, χ (n : ZMod 5)) =
      if n % 5 = 1 then (4 : ℂ) else 0 := by
  have heq : (n : ZMod 5) = 1 ↔ n % 5 = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt (by decide : 1 < 5)] using
      (ZMod.natCast_eq_natCast_iff' n 1 5)
  simp only [DirichletCharacter.sum_characters_eq, heq]
  norm_num [Nat.totient_prime (by decide : Nat.Prime 5)]
theorem Qb3 (x : ℝ) :
    (4 : ℂ) * (modFivePsi true x : ℂ) =
      ∑ χ : DirichletCharacter ℂ 5, Qag χ x := by
  simp only [modFivePsi, Qag, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum, Qa4]
  by_cases h : n % 5 = 1 <;>
    simp [Qao, modFiveResidue, h, mul_comm]
lemma Qbh (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ≤
      4 * Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsquare := sq_nonneg (Real.sqrt (Real.log x) / 2 - c)
  have hsqrt := Real.sq_sqrt hy
  have hcs : c * Real.sqrt (Real.log x) ≤ Real.log x / 4 + c ^ 2 := by
    nlinarith
  have hlog : Real.log x ≤ 4 * Real.exp (Real.log x / 4) := by
    have he := Real.add_one_le_exp (Real.log x / 4)
    linarith
  have hexp : Real.exp (-Real.log x / 4) ≤
      Real.exp (c ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hid : Real.sqrt x * Real.exp (Real.log x / 4) =
      x * Real.exp (-Real.log x / 4) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxp]
    conv_rhs => lhs; rw [← Real.exp_log hxp]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt x * Real.log x ≤ Real.sqrt x * (4 * Real.exp (Real.log x / 4)) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    _ = 4 * (x * Real.exp (-Real.log x / 4)) := by rw [← hid]; ring
    _ ≤ 4 * (x * (Real.exp (c ^ 2) *
        Real.exp (-c * Real.sqrt (Real.log x)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp hxp.le) (by norm_num)
    _ = _ := by ring
theorem Qb8 (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hpsi : ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    QaC := by
  refine ⟨c, C + 8 * Real.exp (c ^ 2), hc, by positivity, ?_⟩
  intro one x hx
  have herr := Qb2 one (show 1 ≤ x by linarith)
  have habsorb := Qbh c (show 1 ≤ x by linarith)
  calc
    |modFiveTheta one x - modFiveDensity one * x| =
        |(modFivePsi one x - modFiveDensity one * x) -
          (modFivePsi one x - modFiveTheta one x)| := by congr 1; ring
    _ ≤ |modFivePsi one x - modFiveDensity one * x| +
        |modFivePsi one x - modFiveTheta one x| := abs_sub _ _
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) +
        2 * (Real.sqrt x * Real.log x) := by
      exact add_le_add (hpsi one x hx) (by simpa [mul_assoc] using herr)
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) +
        2 * (4 * Real.exp (c ^ 2) * x *
          Real.exp (-c * Real.sqrt (Real.log x))) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left habsorb (show (0 : ℝ) ≤ 2 by norm_num))
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Complex HurwitzZeta
open scoped BigOperators Classical
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
lemma sum_zmod_five (f : ZMod 5 → ℂ) :
    (∑ a : ZMod 5, f a) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu, sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))), sum_singleton]
  ring_nf
noncomputable def Qaa (χ : DirichletCharacter ℂ 5) (n : ℕ) : ℂ :=
  χ (n : ZMod 5) * (ArithmeticFunction.vonMangoldt n : ℂ)
lemma Qcb (χ : DirichletCharacter ℂ 5) (x : ℝ) :
    Qag χ x = ∑ n ∈ Icc 0 ⌊x⌋₊, Qaa χ n := by
  unfold Qag Qaa
  exact sum_congr rfl fun n _ => mul_comm _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
noncomputable def Qad (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))
lemma QcU {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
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
lemma QcT (σ t : ℝ) :
    t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h1 : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have h2 : |t| ≤ ‖z + 1‖ := by simpa [z] using Complex.abs_im_le_norm (z + 1)
  have hm := mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg z)
  simpa only [← sq, sq_abs, norm_mul] using hm
lemma QaL {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  have hd := QcU hσ t
  rw [Qad, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp hd).trans_eq (by
    field_simp)
lemma Qba {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ‖Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ x ^ σ / t ^ 2 := by
  rw [Qad, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (sq_pos_of_ne_zero ht)
    (QcT σ t)
lemma QaI {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    MeasureTheory.Integrable (fun t : ℝ =>
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have h0 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t ht
    have he := congrArg Complex.re ht
    norm_num at he
    linarith
  have h1 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := by
    intro t ht
    have he := congrArg Complex.re ht
    norm_num at he
    linarith
  have hcont : Continuous (fun t : ℝ =>
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold Qad
    apply Continuous.div
    · exact (show Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) by
        fun_prop).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    · fun_prop
    · intro t
      exact mul_ne_zero (h0 t) (h1 t)
  have hmaj : MeasureTheory.Integrable (fun t : ℝ => 4 * x ^ σ / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (integrable_inv_one_add_sq.const_mul (4 * x ^ σ))
  apply hmaj.mono' hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (QaL hx hσ)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set MeasureTheory
open scoped Classical
noncomputable def modFiveTriangle (x : ℝ) : ℂ :=
  ((max (1 - x) 0 : ℝ) : ℂ)
lemma QaJ {s : ℂ} (hs : 0 < s.re) :
    HasMellin modFiveTriangle s (1 / (s * (s + 1))) := by
  have h0 := hasMellin_one_Ioc hs
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simpa using (show 0 < s.re + 1 by linarith))
  have hd := hasMellin_sub h0.1 h1.1
  rw [h0.2, h1.2] at hd
  have he : ∀ t ∈ Ioi (0 : ℝ), modFiveTriangle t =
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
        (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp [modFiveTriangle, indicator_of_mem hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [modFiveTriangle, indicator_of_notMem hm, max_eq_right (by linarith : 1 - t ≤ 0)]
  have hc : MellinConvergent modFiveTriangle s := by
    exact hd.1.congr_fun (fun t ht => by rw [he t ht]) measurableSet_Ioi
  refine ⟨hc, ?_⟩
  calc
    mellin modFiveTriangle s = mellin
        (fun t => (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
          (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ)) t) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [he t ht]
    _ = 1 / s - 1 / (s + 1) := hd.2
    _ = _ := by
      have hs0 : s ≠ 0 := by intro h; simp [h] at hs
      have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      field_simp
      ring
lemma Qb9 : Continuous modFiveTriangle := by
  unfold modFiveTriangle
  fun_prop
lemma Qca {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin modFiveTriangle) σ := by
  have hi := QaI (by norm_num : (0 : ℝ) < 1) hσ
  apply hi.congr
  filter_upwards [] with t
  have hs : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simpa using (show 0 < σ by linarith)
  rw [(QaJ hs).2]
  simp [Qad]
theorem QaW {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qai (Qad x) σ = modFiveTriangle (1 / x) := by
  have hsp : 0 < σ := by linarith
  have hi := mellinInv_mellin_eq σ modFiveTriangle (one_div_pos.mpr hx)
    (QaJ (by simpa using hsp)).1
    (Qca hσ) (Qb9.continuousAt)
  have hpoint : ∀ t : ℝ,
      ((1 / x : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin modFiveTriangle ((σ : ℂ) + (t : ℂ) * Complex.I) =
          Qad x ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [show (1 / x : ℝ) = x⁻¹ by ring, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx.le, Complex.cpow_neg, inv_inv,
      (QaJ (by simpa using hsp)).2]
    unfold Qad
    ring
  have hconst : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [← hi]
  simp only [Erdos970.Qai, Erdos970.Qam, mellinInv,
    smul_eq_mul, ← mul_assoc, hconst]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => (hpoint t).symm
lemma QbS {x σ : ℝ} (hx : 1 < x) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qai (Qad x) σ = 1 - 1 / (x : ℂ) := by
  rw [QaW (zero_lt_one.trans hx) hσ]
  have hi : (1 : ℝ) / x ≤ 1 := (div_le_one (zero_lt_one.trans hx)).mpr hx.le
  rw [modFiveTriangle, max_eq_left (sub_nonneg.mpr hi)]
  push_cast
  rfl
lemma QbT {x σ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hσ : 1 / 2 ≤ σ) :
    Erdos970.Qai (Qad x) σ = 0 := by
  rw [QaW hx hσ]
  have hi : (1 : ℝ) ≤ 1 / x := (le_div_iff₀ hx).mpr (by simpa using hx1.le)
  rw [modFiveTriangle, max_eq_right (sub_nonpos.mpr hi)]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Erdos970
open scoped BigOperators
lemma QaX (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * Qad x s =
      a n * Qad (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  unfold Qad
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
  push_cast
  ring
lemma QbV (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [QaX a hn hx]
    exact (QaI (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
      hσ).const_mul (a n)
lemma QbW (a : ℕ → ℂ) (n : ℕ) (x σ t : ℝ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
      Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ *
        ‖Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_mul]
  congr 1
  simp [LSeries.norm_term_eq]
theorem QbU (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ)) :
    Qai (fun s => LSeries a s * Qad x s) σ =
      ∑' n : ℕ, Qai
        (fun s => LSeries.term a s n * Qad x s) σ := by
  have hi := QaI hx hσ
  have hterms := fun n => QbV a n hx hσ
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n *
        Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    simp_rw [QbW, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm hterms hnorm
  simp only [Qai, Qam, smul_eq_mul]
  rw [tsum_mul_left, tsum_mul_left, he]
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => tsum_mul_right.symm
lemma QaY (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (hxn : x ≠ (n : ℝ)) :
    Qai (fun s => LSeries.term a s n * Qad x s) σ =
      if (n : ℝ) < x then a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) else 0 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk : (fun s => LSeries.term a s n * Qad x s) =
      fun s => a n * Qad (x / (n : ℝ)) s := by
    funext s
    exact QaX a hn hx s
  rw [hk]
  have hconst : Qai (fun s => a n * Qad (x / (n : ℝ)) s) σ =
      a n * Qai (Qad (x / (n : ℝ))) σ := by
    simp only [Qai, Qam, smul_eq_mul, integral_const_mul]
    ring
  rw [hconst]
  by_cases hnlt : (n : ℝ) < x
  · rw [if_pos hnlt]
    have hp := QbS ((one_lt_div hn').mpr hnlt) hσ
    change Qai (Qad (x / (n : ℝ))) σ = _ at hp
    rw [hp]
    congr 1
    push_cast
    field_simp
  · rw [if_neg hnlt]
    have hlt : x < (n : ℝ) := lt_of_le_of_ne (le_of_not_gt hnlt) hxn
    have hp := QbT (div_pos hx hn') ((div_lt_one hn').mpr hlt) hσ
    change Qai (Qad (x / (n : ℝ))) σ = 0 at hp
    rw [hp, mul_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Classical Topology
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
lemma Qa3 (χ : DirichletCharacter ℂ 5) (k n : ℕ) :
    χ ((5 * k + n : ℕ) : ZMod 5) = χ (n : ZMod 5) := by
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
lemma Qck (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (∑ n ∈ range 5, χ (n : ZMod 5)) = 0 := by
  have hs := χ.sum_eq_zero_of_ne_one hχ
  rw [sum_zmod_five] at hs
  simpa only [sum_range_succ, sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hs
lemma Qcj (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (k : ℕ) : (∑ n ∈ range (5 * k), χ (n : ZMod 5)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simp_rw [Qa3]
      exact Qck χ hχ
lemma Qcm (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ range N, χ (n : ZMod 5)) =
      ∑ n ∈ range (N % 5), χ (n : ZMod 5) := by
  have hN : N = 5 * (N / 5) + N % 5 := by omega
  conv_lhs => rw [hN, sum_range_add, Qcj χ hχ, zero_add]
  exact sum_congr rfl fun n _ => Qa3 χ (N / 5) n
theorem Qcl (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod 5)‖ ≤ 4 := by
  rw [Qcm χ hχ]
  calc
    _ ≤ ∑ n ∈ range (N % 5), ‖χ (n : ZMod 5)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (N % 5), (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one _
    _ = (N % 5 : ℕ) := by simp
    _ ≤ 4 := by exact_mod_cast (show N % 5 ≤ 4 by omega)
lemma Qch (χ : DirichletCharacter ℂ 5) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ (n : ZMod 5)) = ∑ n ∈ range (N + 1), χ (n : ZMod 5) := by
  rw [Nat.range_succ_eq_Icc_zero]
  have hset : Icc 1 N = Ioc 0 N := by ext n; simp; omega
  rw [hset, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), Nat.cast_zero,
    MulChar.map_zero χ, zero_add]
theorem Qa2 (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : ZMod 5)‖ ≤ 4 := by
  rw [Qch]
  exact Qcl χ hχ (N + 1)
lemma Qcn (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, χ (n : ZMod 5)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0 : ℝ)) := by
  refine isBigO_iff.mpr ⟨4, Eventually.of_forall fun N => ?_⟩
  simpa only [Real.rpow_zero, norm_one, mul_one] using Qa2 χ hχ N
theorem Qcc (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod 5)) * (t : ℂ) ^ (-(s + 1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_eq_mul_integral (fun n => χ (n : ZMod 5)) (by norm_num : (0 : ℝ) ≤ 0)
    (by linarith : (0 : ℝ) < s.re) (χ.LSeriesSummable_of_one_lt_re hs)
    (Qcn χ hχ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
noncomputable def Qaz (χ : DirichletCharacter ℂ 5) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊t⌋₊, χ (n : ZMod 5)
noncomputable def Qav (χ : DirichletCharacter ℂ 5) (s : ℂ) (t : ℝ) : ℂ :=
  Qaz χ t * (t : ℂ) ^ (-(s + 1))
noncomputable def Qar (χ : DirichletCharacter ℂ 5) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), Qav χ s t
lemma Qb5 (χ : DirichletCharacter ℂ 5) :
    Measurable (Qaz χ) := by
  exact (measurable_from_nat (f := fun N => ∑ n ∈ Icc 1 N, χ (n : ZMod 5))).comp
    Nat.measurable_floor
lemma Qa1 (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t : ℝ) :
    ‖Qaz χ t‖ ≤ 4 :=
  Qa2 χ hχ ⌊t⌋₊
lemma QbK (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖Qav χ s t‖ ≤ 4 * t ^ (-(s.re + 1)) := by
  rw [Qav, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
    Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (Qa1 χ hχ t)
    (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
lemma QbJ (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 : ℝ), Qav χ s t‖ ≤ 4 / s.re := by
  have hexp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), 4 * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul 4)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact QbK χ hχ s ht
    _ = 4 / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
      field_simp [ne_of_gt hs]
      ring
theorem QbI (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖Qar χ s‖ ≤ 4 * ‖s‖ / s.re := by
  rw [Qar, norm_mul]
  calc
    _ ≤ ‖s‖ * (4 / s.re) :=
      mul_le_mul_of_nonneg_left (QbJ χ hχ hs) (norm_nonneg s)
    _ = _ := by ring
theorem QbF (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Qar χ s = DirichletCharacter.LFunction χ s :=
  (Qcc χ hχ hs).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology
noncomputable def Qal (χ : DirichletCharacter ℂ 5) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (Qaz χ)
lemma QbD (χ : DirichletCharacter ℂ 5) :
    Measurable (Qal χ) :=
  (Qb5 χ).indicator measurableSet_Ioi
lemma QaQ (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t : ℝ) :
    ‖Qal χ t‖ ≤ 4 := by
  by_cases ht : 1 < t
  · simpa only [Qal, Set.mem_Ioi, Set.indicator_apply, if_pos ht] using
      Qa1 χ hχ t
  · simp only [Qal, Set.mem_Ioi, Set.indicator_apply, if_neg ht, norm_zero]
    norm_num
lemma QbC (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    LocallyIntegrableOn (Qal χ) (Set.Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Set.Ioi (0 : ℝ)) (4 : ℝ)).mono
    (QbD χ).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using QaQ χ hχ t
lemma QbA (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    Qal χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun t => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using QaQ χ hχ t
lemma QbB (χ : DirichletCharacter ℂ 5) (b : ℝ) :
    Qal χ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by change ¬1 < t; linarith
  simp only [Qal, Set.indicator_of_notMem hnot, norm_zero, zero_mul, le_refl]
lemma QbH (χ : DirichletCharacter ℂ 5) (s : ℂ) :
    Qar χ s = s * mellin (Qal χ) (-s) := by
  unfold Qar mellin
  congr 1
  have heq : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • Qal χ t) =
      (Set.Ioi (1 : ℝ)).indicator (Qav χ s) := by
    funext t
    by_cases ht : 1 < t
    · simp only [Qal, Set.indicator_apply, Set.mem_Ioi, if_pos ht,
        smul_eq_mul, Qav]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · have hn : t ∉ Set.Ioi (1 : ℝ) := ht
      simp only [Qal, Set.indicator_of_notMem hn, smul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioi]
  rw [Set.inter_eq_right.mpr (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) from
    fun t ht => lt_trans (show (0 : ℝ) < 1 from zero_lt_one) ht)]
theorem QbE (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (Qar χ) s := by
  have hm : DifferentiableAt ℂ (mellin (Qal χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (QbC χ hχ) (QbA χ hχ)
      (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact QbB χ _
    · simp only [Complex.neg_re]
      linarith
  have heq : Qar χ = fun z => z * mellin (Qal χ) (-z) :=
    funext (QbH χ)
  rw [heq]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)
theorem QbG (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Qar χ s = DirichletCharacter.LFunction χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
  have hG : AnalyticOnNhd ℂ (Qar χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (QbE χ hχ hz).differentiableWithinAt
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] Qar χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact (QbF χ hχ hz).symm
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs).symm
theorem Qcf (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 4 * ‖s‖ / s.re := by
  rw [← QbG χ hχ hs]
  exact QbI χ hχ hs
theorem Qce (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 8 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  apply (Qcf χ hχ hs0).trans
  apply (div_le_iff₀ hs0).mpr
  nlinarith [norm_nonneg s]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical
lemma Qdl {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr hz
    simpa only [Complex.sq_norm, Complex.normSq_apply, ← sq, one_pow] using this
  have hs := sq_nonneg (z.re + 1)
  simp only [pow_two, Complex.mul_re]
  nlinarith
lemma Qc0 (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma Qdo (χ : DirichletCharacter ℂ 5)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
  rw [norm_mul, Qc0 n hn t, mul_one]
  exact χ.norm_le_one _
lemma Qda (σ : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_mul]
lemma Qbd (χ : DirichletCharacter ℂ 5)
    (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    LSeries.term (Qaa χ) ((σ : ℂ) + Complex.I * (t : ℂ)) n =
      ((vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow n.cast_nonneg]
  simp only [Qaa, Complex.ofReal_mul]
  ring
lemma Qcs (χ : DirichletCharacter ℂ 5) (n : ℕ) (t : ℝ) :
    (χ ^ 2) (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) =
      (χ (n : ZMod 5) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ 2 := by
  rw [χ.pow_apply' (by decide : 2 ≠ 0)]
  rw [show -(Complex.I * ((2 * t : ℝ) : ℂ)) =
      (2 : ℕ) * (-(Complex.I * (t : ℂ))) by push_cast; ring,
    Complex.cpow_nat_mul, mul_pow]
lemma QcK (χ : DirichletCharacter ℂ 5)
    (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (Qaa χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) n).re +
      (LSeries.term (Qaa (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, Complex.zero_re, mul_zero, add_zero, le_refl]
  rw [Qda σ n hn,
    Qbd χ σ t n hn,
    Qbd (χ ^ 2) σ (2 * t) n hn,
    Qcs]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly := Qdl (Qdo χ n hn t)
  simp only [Complex.mul_re] at hpoly
  have ha : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)
  nlinarith [mul_nonneg ha hpoly]
theorem QcJ (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (fun m => (vonMangoldt m : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (Qaa χ) ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (LSeries (Qaa (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := hσ
  have hs1 : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
  have h0 := Complex.hasSum_re (LSeriesSummable_vonMangoldt hs0).LSeriesHasSum
  have h1 := Complex.hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs1).LSeriesHasSum
  have h2 := Complex.hasSum_re ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).LSeriesHasSum
  exact (((h0.mul_left 3).add (h1.mul_left 4)).add h2).nonneg
    (QcK χ σ t)
lemma QaB (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (Qaa χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs
theorem QcC (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ)
        ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
        ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ))).re := by
  have h := QcJ χ hσ t
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ,
    QaB χ (by simpa using hσ),
    QaB (χ ^ 2) (by simpa using hσ)] at h
  exact h
end TPC
end OAI
namespace OAI
namespace TPC
open Complex MeasureTheory Finset Erdos970
open scoped BigOperators Classical
noncomputable def Qaf (χ : DirichletCharacter ℂ 5) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,
    Qaa χ n * ((1 - (n : ℝ) / x : ℝ) : ℂ)
theorem QbR (a : ℕ → ℂ) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a (σ : ℂ))
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    Qai (fun s => LSeries a s * Qad x s) σ =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  rw [QbU a hx hσ ha]
  have hz : ∀ n ∉ Icc 1 ⌊x⌋₊,
      Qai (fun s => LSeries.term a s n * Qad x s) σ = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [Qai, Qam]
    · rw [QaY a hn0 hx hσ (hxnat n)]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnlarge : ⌊x⌋₊ < n := by
        by_contra! h
        exact hn (mem_Icc.mpr ⟨hn1, h⟩)
      have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hnlarge
      exact if_neg (not_lt.mpr hxn.le)
  rw [tsum_eq_sum hz]
  apply sum_congr rfl
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  rw [QaY a hn0 hx hσ (hxnat n)]
  have hnle : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx.le)
  have hnlt : (n : ℝ) < x := lt_of_le_of_ne hnle (hxnat n).symm
  rw [if_pos hnlt]
theorem Qb4 (χ : DirichletCharacter ℂ 5) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    Qaf χ x =
      Qai (fun s =>
        (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
          Qad x s) σ := by
  have ha : LSeriesSummable (Qaa χ) (σ : ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by simpa using hσ)
  rw [Qaf, ← QbR (Qaa χ) hx
    (by linarith) ha hxnat]
  simp only [Qai, Qam]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with t
  rw [QaB χ (by simpa using hσ)]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset ArithmeticFunction
open scoped BigOperators
lemma Qbc (χ : DirichletCharacter ℂ 5) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * Qaf χ x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [Qaf, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp
lemma Qdi (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * Qaf χ (x + m) -
      (x : ℂ) * Qaf χ x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
          Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [Qbc χ (by positivity), Qbc χ hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + (∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n) := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have hmain :
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        Qaa χ n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  linear_combination hmain
lemma QcI (χ : DirichletCharacter ℂ 5) (n : ℕ) : ‖Qaa χ n‖ ≤ Real.log (n : ℝ) := by
  unfold Qaa
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) vonMangoldt_nonneg).trans
    (by simpa using (vonMangoldt_le_log (n := n)))
lemma Qdj (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
      Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        (m : ℝ) ^ 2 * Real.log (x + m) := by
  have hy : 0 < x + (m : ℝ) := by positivity
  have hpoint (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        Real.log (x + m) * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hb := Nat.floor_le hx.le
      have hc : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hwt : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwtm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hlog : ‖Qaa χ n‖ ≤ Real.log (x + m) :=
      (QcI χ n).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hny)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt]
    exact mul_le_mul hlog hwtm hwt (le_trans (norm_nonneg _) hlog)
  have hc : #(Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) = m := by
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), Real.log (x + m) * m :=
      sum_le_sum hpoint
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring
lemma Qdm (χ : DirichletCharacter ℂ 5) (x : ℝ) :
    Qag χ x = ∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n := by
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n) =
      ∑ n ∈ Icc 0 ⌊x⌋₊, Qaa χ n := by
    apply sum_subset
    · intro n hn
      obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨by omega, hnN⟩
    · intro n hn hnot
      have hn0 : n = 0 := by
        have := mem_Icc.mp hn
        have hn1 : ¬1 ≤ n := by
          intro hn1
          exact hnot (mem_Icc.mpr ⟨hn1, this.2⟩)
        omega
      subst n
      simp [Qaa]
  rw [he, Qag]
  apply sum_congr rfl
  intro n hn
  simp only [Qaa, mul_comm]
theorem Qdq (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ‖Qag χ x‖ ≤
      ((x + m) * ‖Qaf χ (x + m)‖ +
        x * ‖Qaf χ x‖ + (m : ℝ) ^ 2 * Real.log (x + m)) / m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have he := Qdi χ hx m
  have halg : (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n) =
      (((x + m : ℝ) : ℂ) * Qaf χ (x + m) -
        (x : ℂ) * Qaf χ x) -
      ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
    linear_combination -he
  rw [Qdm]
  apply (le_div_iff₀ hmp).mpr
  calc
    _ = ‖(m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, Qaa χ n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    _ ≤ ‖((x + m : ℝ) : ℂ) * Qaf χ (x + m) -
        (x : ℂ) * Qaf χ x‖ +
      ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        Qaa χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := by
      rw [halg]
      exact norm_sub_le _ _
    _ ≤ (‖((x + m : ℝ) : ℂ) * Qaf χ (x + m)‖ +
        ‖(x : ℂ) * Qaf χ x‖) + (m : ℝ) ^ 2 * Real.log (x + m) :=
      add_le_add (norm_sub_le _ _) (Qdj χ hx m)
    _ = _ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx,
        abs_of_pos (by positivity : 0 < x + (m : ℝ))]
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius
noncomputable def Qab : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖
lemma QaF : 0 < Qab := by
  unfold Qab
  have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith
lemma Qdn (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hμ : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
  exact (mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
lemma Qcy (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s‖ ≤
      Qab := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hm := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ)
  have hbase : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hm.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply Summable.tsum_le_tsum (fun n => ?_) hm.norm hbase
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs with hn
      · rfl
      · exact div_le_div_of_nonneg_right (Qdn χ n)
          (Real.rpow_nonneg n.cast_nonneg _)
    _ ≤ Qab := by unfold Qab; linarith
theorem Qcd (χ : DirichletCharacter ℂ 5)
    {s : ℂ} (hs : s.re = 2) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ Qab := by
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have heq := DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hn := χ.LSeries_ne_zero_of_one_lt_re hσ
  have hi : (LSeries (fun n => χ (n : ZMod 5)) s)⁻¹ =
      LSeries (fun n => χ (n : ZMod 5) * ((μ n : ℤ) : ℂ)) s := by
    apply (mul_left_cancel₀ hn)
    simpa only [mul_inv_cancel₀ hn, Pi.mul_def] using heq.symm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hσ, hi]
  exact Qcy χ hs
noncomputable def Qac (χ : DirichletCharacter ℂ 5) (t : ℝ)
    (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) /
    DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ))
lemma Qay (χ : DirichletCharacter ℂ 5) (t : ℝ) :
    Qac χ t 0 = 1 := by
  simp only [Qac, mul_zero, add_zero]
  exact div_self (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num))
lemma Qax (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (Qac χ t) := by
  unfold Qac
  have ha : Differentiable ℂ (fun z : ℂ => (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z) := by
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).comp ha).div_const _
lemma QaU (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Qac χ t z‖ ≤
      8 * Qab * (|t| + 4) := by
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
  have hn := Qce χ hχ hs
  have hi := Qcd χ (s := (2 : ℂ) + Complex.I * (t : ℂ))
    (by simp)
  unfold Qac
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul hn hi (norm_nonneg _) (by positivity)).trans (by
    nlinarith [QaF])
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
noncomputable def Qap (χ : DirichletCharacter ℂ 5) (t : ℝ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) (Qac χ t)
lemma Qaq (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) : (Qap χ t).Finite := by
  apply Erdos970.Qbq (7 / 8) (by norm_num) (by norm_num)
    (Qac χ t)
  · intro z _
    exact (Qax χ hχ t).analyticAt z
  · refine ⟨0, by simp, ?_⟩
    rw [Qay]
    exact one_ne_zero
noncomputable def Qan : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))
theorem QaG [Fact DiskBounds] (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : Qac χ t z ≠ 0) :
    ‖deriv (Qac χ t) z / Qac χ t z -
      ∑ ρ ∈ (Qaq χ hχ t).toFinset,
        (analyticOrderAt (Qac χ t) ρ).toNat / (z - ρ)‖ ≤
      Qan *
        Real.log (8 * Qab * (|t| + 4)) := by
  let f := Qac χ t
  have hf : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f w := by
    intro w _
    exact (Qax χ hχ t).analyticAt w
  have hf0 : f 0 = 1 := Qay χ t
  have hfin : (Erdos970.zerosetKfR (7 / 8) (by norm_num) f).Finite :=
    Qaq χ hχ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.QaP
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
  have hK : 1 ≤ Qab := by
    unfold Qab
    have hsum : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    linarith
  have hB : 1 < 8 * Qab * (|t| + 4) := by
    nlinarith [abs_nonneg t]
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) (15 / 16 : ℝ),
      ‖f w‖ ≤ 8 * Qab * (|t| + 4) := by
    intro w hw
    apply QaU χ hχ t
    have hw' : ‖w‖ ≤ 15 / 16 := by simpa using hw
    linarith
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (3 / 4 : ℝ) \
      Erdos970.zerosetKfR (7 / 8) (by norm_num) f := by
    refine ⟨by simpa using hz, ?_⟩
    intro h
    exact hn h.2
  exact Erdos970.final_ineq1 (8 * Qab * (|t| + 4)) hB
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    f hf hf0 hfin hg hbound z hz'
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Finset
open scoped BigOperators Classical
noncomputable def Qah (t : ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ) + Complex.I * (t : ℂ) + (3 / 2 : ℂ) * z
noncomputable def Qae (σ : ℝ) : ℂ :=
  (((2 / 3 : ℝ) * (σ - 2) : ℝ) : ℂ)
lemma Qat (σ t : ℝ) :
    Qah t (Qae σ) =
      (σ : ℂ) + Complex.I * (t : ℂ) := by
  unfold Qah Qae
  push_cast
  ring
lemma QbP (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    deriv (Qac χ t) z =
      (deriv (DirichletCharacter.LFunction χ) (Qah t z) * (3 / 2 : ℂ)) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) := by
  have ha : HasDerivAt (Qah t) (3 / 2 : ℂ) z := by
    exact (hasDerivAt_const_mul (3 / 2 : ℂ)).const_add
      ((2 : ℂ) + Complex.I * (t : ℂ))
  exact (((DirichletCharacter.differentiable_LFunction hχ _).hasDerivAt.comp z ha).div_const
    (DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)))).deriv
lemma QaH (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) (z : ℂ)
    (hn : DirichletCharacter.LFunction χ (Qah t z) ≠ 0) :
    deriv (Qac χ t) z / Qac χ t z =
      (3 / 2 : ℂ) *
        (deriv (DirichletCharacter.LFunction χ) (Qah t z) /
          DirichletCharacter.LFunction χ (Qah t z)) := by
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  rw [QbP χ hχ]
  change (_ / _) / (DirichletCharacter.LFunction χ (Qah t z) / _) = _
  field_simp [hn, hc]
lemma QaV (χ : DirichletCharacter ℂ 5)
    (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    DirichletCharacter.LFunction χ (Qah t ρ) = 0 := by
  have hzero : Qac χ t ρ = 0 := hρ.2
  have hc : DirichletCharacter.LFunction χ ((2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inr (by
      intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num)
  exact (div_eq_zero_iff.mp hzero).resolve_right hc
lemma QbQ (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    ρ.re < -(2 / 3 : ℝ) := by
  by_contra! h
  have hs : 1 ≤ (Qah t ρ).re := by
    norm_num [Qah, Complex.mul_re]
    linarith
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs
    (QaV χ t hρ)
lemma Qa0 {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖Qae σ‖ ≤ 3 / 4 := by
  rw [Qae, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith
lemma Qbf (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ)
    {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    0 ≤ (((analyticOrderAt (Qac χ t) ρ).toNat : ℂ) /
      (Qae σ - ρ)).re := by
  have hr := QbQ χ hχ t hρ
  have hd : 0 ≤ (Qae σ - ρ).re := by
    simp only [Complex.sub_re, Qae, Complex.ofReal_re]
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)
theorem QcL [Fact DiskBounds] (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * Qan *
          Real.log (8 * Qab * (|t| + 4)) := by
  let z := Qae σ
  have hp : DirichletCharacter.LFunction χ (Qah t z) ≠ 0 := by
    rw [Qat]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : Qac χ t z ≠ 0 := by
    exact div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := QaG χ hχ t (Qa0 hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs : 0 ≤ ∑ ρ ∈ (Qaq χ hχ t).toFinset,
      (((analyticOrderAt (Qac χ t) ρ).toNat : ℂ) / (z - ρ)).re := by
    apply sum_nonneg
    intro ρ hρ
    exact Qbf χ hχ t hσ
      ((Qaq χ hχ t).mem_toFinset.mp hρ)
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [QaH χ hχ t z hp, Qat] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith
lemma Qdz (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    1 ≤ (analyticOrderAt (Qac χ t) ρ).toNat := by
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (Qac χ t) z := by
    intro z _
    exact (Qax χ hχ t).analyticAt z
  have hf0 : Qac χ t 0 ≠ 0 := by
    rw [Qay]
    exact one_ne_zero
  have hfinite := Erdos970.QaD (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (Qac χ t) hf hf0
    (by norm_num) ρ hρ
  have hpos := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (Qac χ t) hf hf0
    (by norm_num) ρ hρ
  simpa using ENat.toNat_le_toNat hpos hfinite
lemma Qdb (χ : DirichletCharacter ℂ 5)
    (t : ℝ) {β : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    Qae β ∈ Qap χ t := by
  have hn : ‖Qae β‖ ≤ 7 / 8 := by
    rw [Qae, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨by simpa using hn, ?_⟩
  change DirichletCharacter.LFunction χ
    (Qah t (Qae β)) / _ = 0
  rw [Qat, hzero, zero_div]
lemma QdA (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (3 / 2 : ℝ) / (σ - β) ≤
      ∑ ρ ∈ (Qaq χ hχ t).toFinset,
        (((analyticOrderAt (Qac χ t) ρ).toNat : ℂ) /
          (Qae σ - ρ)).re := by
  let w := Qae β
  have hw := Qdb χ t hβ hβ1 hzero
  have hm := Qdz χ hχ t hw
  have hd0 : 0 < σ - β := by linarith
  have hd : 0 < (2 / 3 : ℝ) * (σ - β) := mul_pos (by norm_num) hd0
  have hdiff : Qae σ - w =
      (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ) := by
    dsimp [w, Qae]
    push_cast
    ring
  have hterm : (3 / 2 : ℝ) / (σ - β) ≤
      (((analyticOrderAt (Qac χ t) w).toNat : ℂ) /
        (Qae σ - w)).re := by
    rw [hdiff]
    change (3 / 2 : ℝ) / (σ - β) ≤
      ((((analyticOrderAt (Qac χ t) w).toNat : ℝ) : ℂ) /
        (((2 / 3 : ℝ) * (σ - β) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_div, Complex.ofReal_re]
    calc
      _ = 1 / ((2 / 3 : ℝ) * (σ - β)) := by field_simp [ne_of_gt hd0]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hm) hd.le
  exact hterm.trans (single_le_sum
    (fun ρ hρ => Qbf χ hχ t hσ
      ((Qaq χ hχ t).mem_toFinset.mp hρ))
    ((Qaq χ hχ t).mem_toFinset.mpr hw))
theorem QcM [Fact DiskBounds] (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {σ β : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hβ : 3 / 4 ≤ β) (hβ1 : β ≤ 1)
    (hzero : DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
        (2 / 3 : ℝ) * Qan *
          Real.log (8 * Qab * (|t| + 4)) - 1 / (σ - β) := by
  let z := Qae σ
  have hp : DirichletCharacter.LFunction χ (Qah t z) ≠ 0 := by
    rw [Qat]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hσ.le)
  have hn : Qac χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have he := QaG χ hχ t (Qa0 hσ hσ2) hn
  have hre := (Complex.abs_re_le_norm _).trans he
  have hs := QdA χ hχ t hσ hβ hβ1 hzero
  have hfrac : (3 / 2 : ℝ) / (σ - β) = (3 / 2 : ℝ) * (1 / (σ - β)) := by ring
  rw [hfrac] at hs
  rw [Complex.sub_re, Complex.re_sum] at hre
  have hlow := (abs_le.mp hre).1
  rw [QaH χ hχ t z hp, Qat] at hlow
  norm_num [Complex.mul_re] at hlow
  simp only [neg_div, Complex.neg_re]
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qaw : 0 < Qan := by
  have hl : 0 < Real.log ((15 / 16 : ℝ) / (7 / 8)) := Real.log_pos (by norm_num)
  unfold Qan
  positivity
lemma Qau (t : ℝ) : 0 < Real.log (|t| + 2) :=
  Real.log_pos (by linarith [abs_nonneg t])
lemma QcA (t : ℝ) :
    Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ Real.log ((|t| + 2) ^ 2) := by
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg t, sq_nonneg (|t|)]
    _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num
lemma Qa6 (t : ℝ) :
    Real.log (8 * Qab * (|t| + 4)) ≤
      (Real.log (16 * Qab) / Real.log 2 + 1) *
        Real.log (|t| + 2) := by
  have hK : 1 ≤ Qab := by
    unfold Qab
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hA : 0 < 16 * Qab := by positivity
  have hlogA : 0 ≤ Real.log (16 * Qab) :=
    Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hratio : Real.log (16 * Qab) ≤
      (Real.log (16 * Qab) / Real.log 2) * Real.log (|t| + 2) := by
    calc
      _ = (Real.log (16 * Qab) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hlogA hlog2.le)
  calc
    _ ≤ Real.log ((16 * Qab) * (|t| + 2)) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_nonneg QaF.le (abs_nonneg t)]
    _ = Real.log (16 * Qab) + Real.log (|t| + 2) :=
      Real.log_mul hA.ne' (by positivity)
    _ ≤ _ := by nlinarith
theorem Qa7 [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t : ℝ) (σ : ℝ),
      1 < σ → σ ≤ 2 →
      (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
          C * Real.log (|t| + 2) ∧
      ∀ β : ℝ, 3 / 4 ≤ β → β ≤ 1 →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) = 0 →
        (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))).re ≤
            C * Real.log (|t| + 2) - 1 / (σ - β) := by
  let C := (2 / 3 : ℝ) * Qan *
    (Real.log (16 * Qab) / Real.log 2 + 1)
  have hC : 0 < C := by
    have hD := Qaw
    have hK := QaF
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK1 : 1 ≤ Qab := by
      unfold Qab
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlogK : 0 ≤ Real.log (16 * Qab) :=
      Real.log_nonneg (by linarith)
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro χ hχ t σ hσ hσ2
  have hE : (2 / 3 : ℝ) * Qan *
      Real.log (8 * Qab * (|t| + 4)) ≤ C * Real.log (|t| + 2) := by
    dsimp [C]
    calc
      _ ≤ ((2 / 3 : ℝ) * Qan) *
          ((Real.log (16 * Qab) / Real.log 2 + 1) *
            Real.log (|t| + 2)) :=
        mul_le_mul_of_nonneg_left (Qa6 t)
          (mul_nonneg (by norm_num) Qaw.le)
      _ = _ := by ring
  refine ⟨(QcL χ hχ t hσ hσ2).trans hE, ?_⟩
  intro β hβ hβ1 hzero
  exact (QcM χ hχ t hσ hσ2 hβ hβ1 hzero).trans
    (sub_le_sub_right hE _)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped Classical Topology
noncomputable def Qaj (s : ℂ) : ℂ := 1 - (5 : ℂ) ^ (-s)
lemma Qc3 {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s =
      Qaj s * riemannZeta s := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 5) hs
  have hp : (5 : ℕ).primeFactors = {5} := (show Nat.Prime 5 by decide).primeFactors
  simpa only [DirichletCharacter.LFunctionTrivChar, hp, Finset.prod_singleton,
    Nat.cast_ofNat, Qaj] using h
lemma QaR {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(5 : ℂ) ^ (-s)‖ ≤ 1 / 5 := by
  change ‖((5 : ℝ) : ℂ) ^ (-s)‖ ≤ 1 / 5
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 5)]
  have he : -s.re ≤ -(1 : ℝ) := by linarith
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) he
  norm_num at hb ⊢
  exact hb
lemma QaT {s : ℂ} (hs : 1 ≤ s.re) :
    4 / 5 ≤ ‖Qaj s‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((5 : ℂ) ^ (-s))
  have hp := QaR hs
  simp only [norm_one] at h
  unfold Qaj
  linarith
lemma QbN {s : ℂ} (hs : 1 ≤ s.re) :
    Qaj s ≠ 0 := by
  have h := QaT hs
  intro heq
  rw [heq, norm_zero] at h
  norm_num at h
lemma QaS (s : ℂ) :
    HasDerivAt Qaj ((5 : ℂ) ^ (-s) * Complex.log 5) s := by
  have hp := (hasDerivAt_id s).neg.const_cpow (c := (5 : ℂ)) (Or.inl (by norm_num))
  change HasDerivAt (fun z => 1 - (5 : ℂ) ^ (-z)) _ s
  convert! hp.const_sub (1 : ℂ) using 1 <;> simp
lemma QbM {s : ℂ} (hs : 1 ≤ s.re) :
    ‖deriv Qaj s / Qaj s‖ ≤ Real.log 5 / 4 := by
  rw [(QaS s).deriv, norm_div, norm_mul]
  have hl : ‖Complex.log (5 : ℂ)‖ = Real.log 5 := by
    change ‖Complex.log ((5 : ℝ) : ℂ)‖ = Real.log 5
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
  rw [hl]
  have hd := QaT hs
  have hp := QaR hs
  have hlog : 0 ≤ Real.log 5 := (Real.log_pos (by norm_num)).le
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) hd)).mpr
  nlinarith
theorem Qc4 {s : ℂ} (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s =
      deriv Qaj s / Qaj s +
        deriv riemannZeta s / riemannZeta s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have heq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) =ᶠ[𝓝 s]
      fun z => Qaj z * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact Qc3 hz
  have h := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [logDeriv_mul s (QbN hs.le)
    (riemannZeta_ne_zero_of_one_le_re hs.le)
    (QaS s).differentiableAt
    (differentiableAt_riemannZeta hs1)] at h
  exact h
theorem Qc5 {s : ℂ} (hs : 1 < s.re) :
    ‖(-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s) -
      (-deriv riemannZeta s / riemannZeta s)‖ ≤ Real.log 5 / 4 := by
  simp only [neg_div]
  rw [Qc4 hs]
  have he : -(deriv Qaj s / Qaj s +
        deriv riemannZeta s / riemannZeta s) - -(deriv riemannZeta s / riemannZeta s) =
      -(deriv Qaj s / Qaj s) := by ring
  rw [he, norm_neg]
  exact QbM hs.le
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma Qc6 {s : ℂ} (hs : 1 < s.re) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) s).re ≤
        (-deriv riemannZeta s / riemannZeta s).re + Real.log 5 / 4 := by
  have h := (Complex.abs_re_le_norm _).trans (Qc5 hs)
  rw [Complex.sub_re] at h
  have := (abs_le.mp h).2
  linarith
lemma Qdk [Fact AtTwo] [Fact DiskBounds] : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (t δ : ℝ), 2 < |t| → 0 < δ → δ < 1 →
      (-deriv (DirichletCharacter.LFunction (χ ^ 2))
          ((1 + δ : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2)
          ((1 + δ : ℝ) + Complex.I * ((2 * t : ℝ) : ℂ))).re ≤
            C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hchar⟩ := Qa7
  obtain ⟨Z, hZ, hzeta⟩ := Erdos970.lem_Z2bound
  let A := Real.log 5 / (4 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨2 * C + Z + A + 1, by linarith, ?_⟩
  intro χ t δ ht hδ hδ1
  have hH : 0 < Real.log (|t| + 2) := Qau t
  by_cases hχ : χ ^ 2 = 1
  · rw [hχ]
    let s : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have hp := Qc6 hs
    have hz := hzeta t ht δ ⟨hδ, hδ1⟩
    have hpoint : s = (1 : ℂ) + (δ : ℂ) + 2 * (t : ℂ) * Complex.I := by
      dsimp [s]
      push_cast
      ring
    simp only [Erdos970.logDerivZeta, ← neg_div] at hz
    rw [← hpoint] at hz
    have ha : Real.log 5 / 4 ≤ A * Real.log (|t| + 2) := by
      have hl : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hm := mul_le_mul_of_nonneg_left hl hA
      have he : A * Real.log 2 = Real.log 5 / 4 := by dsimp [A]; field_simp
      rw [he] at hm
      exact hm
    change _ ≤ (2 * C + Z + A + 1) * Real.log (|t| + 2)
    linarith [mul_pos hC hH]
  · have hc := (hchar (χ ^ 2) hχ (2 * t) (1 + δ) (by linarith) (by linarith)).1
    have hd := QcA t
    have hm := mul_le_mul_of_nonneg_left hd hC.le
    linarith [mul_pos (show 0 < Z by linarith) hH, mul_nonneg hA hH.le]
lemma Qdy {D H δ ε : ℝ} (hD : 0 < D) (hH : 0 < H)
    (hδ : δ = 1 / (10 * D * H)) (hε : 0 ≤ ε) (hεu : ε ≤ δ / 4) :
    3 / δ + D * H - 4 / (δ + ε) < 0 := by
  have hd : 0 < δ := by rw [hδ]; positivity
  have hde : 0 < δ + ε := by linarith
  have hinv : 16 / (5 * δ) ≤ 4 / (δ + ε) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * δ) hde).mpr
    nlinarith
  have heq : 3 / δ + D * H - 16 / (5 * δ) = -(D * H) := by
    rw [hδ]
    field_simp [hD.ne', hH.ne']
    ring
  have hle : 3 / δ + D * H - 4 / (δ + ε) ≤ 3 / δ + D * H - 16 / (5 * δ) := by
    linarith
  rw [heq] at hle
  exact hle.trans_lt (neg_neg_of_pos (mul_pos hD hH))
theorem QcO [Fact AtTwo] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 2 < T ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ), T ≤ |t| →
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨C, hC, hchar⟩ := Qa7
  obtain ⟨S, hS, hsquare⟩ := Qdk
  obtain ⟨δ0, hδ0, Z, hZ, hzeta⟩ := Erdos970.QdF
  let D := 3 * Z + 4 * C + S + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  let b := 1 / (10 * D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbsmall : b ≤ 1 / 10 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity : 0 < 10 * D)).mpr
    linarith
  let T := Real.exp (1 + b / δ0) + 3
  have hT : 2 < T := by dsimp [T]; linarith [Real.exp_pos (1 + b / δ0)]
  refine ⟨b / 4, by positivity, T, hT, ?_⟩
  intro χ hχ t β ht hβ hzero
  have ht2 : 2 < |t| := hT.trans_le ht
  let H := Real.log (|t| + 2)
  have hHlarge : 1 + b / δ0 < H := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < |t| + 2)).mpr
    dsimp [T] at ht
    linarith
  have hH1 : 1 < H := by have := div_pos hb hδ0; linarith
  have hH : 0 < H := zero_lt_one.trans hH1
  let δ := b / H
  have hd : 0 < δ := div_pos hb hH
  have hdsmall : δ ≤ b := by
    apply (div_le_iff₀ hH).mpr
    nlinarith
  have hd1 : δ < 1 := by linarith
  have hd0 : δ < δ0 := by
    apply (div_lt_iff₀ hH).mpr
    have hm := (div_lt_iff₀ hδ0).mp (show b / δ0 < H by linarith)
    simpa only [mul_comm] using hm
  have hβ1 : β < 1 := by
    by_contra! h
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using h) hzero
  let ε := 1 - β
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hεu : ε ≤ δ / 4 := by
    dsimp [ε, δ, H] at *
    have he : (b / 4) / Real.log (|t| + 2) = (b / Real.log (|t| + 2)) / 4 := by ring
    rw [he] at hβ
    linarith
  have hβlow : 3 / 4 ≤ β := by dsimp [ε] at hεu; linarith
  have hc := (hchar χ hχ t (1 + δ) (by linarith) (by linarith)).2 β hβlow hβ1.le hzero
  have hs := hsquare χ t δ ht2 hd hd1
  have hz := hzeta δ hd hd0
  have hp := QcC χ (σ := 1 + δ) (by linarith) t
  have hpoint : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  simp only [Erdos970.logDerivZeta, ← neg_div] at hz
  rw [← hpoint] at hz
  have hdist : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  rw [hdist] at hc
  have hcost : 3 * Z + (4 * C + S) * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpos : 0 ≤ 3 / δ + D * H - 4 / (δ + ε) := by
    have hm := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4))) hs
    have hexp : 3 * (1 / δ + Z) +
        4 * (C * Real.log (|t| + 2) - 1 / (δ + ε)) + S * Real.log (|t| + 2) =
        3 / δ + (3 * Z + (4 * C + S) * H) - 4 / (δ + ε) := by
      dsimp [H]
      ring
    rw [hexp] at hm
    have hh := hp.trans hm
    linarith only [hh, hcost]
  have hδeq : δ = 1 / (10 * D * H) := by
    change (1 / (10 * D)) / H = 1 / (10 * D * H)
    field_simp
  exact (not_lt_of_ge hpos) (Qdy hD hH hδeq hε hεu)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set Metric
open scoped Classical
lemma Qcp (T : ℝ) : ∃ r : ℝ, 0 < r ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ s : ℂ,
      1 - r ≤ s.re → |s.im| ≤ T → DirichletCharacter.LFunction χ s ≠ 0 := by
  let K : Set ℂ := (fun t : ℝ => (1 : ℂ) + Complex.I * (t : ℂ)) '' Icc (-T) T
  let U : Set ℂ := ⋂ χ : DirichletCharacter ℂ 5,
    if χ = 1 then univ else {s | DirichletCharacter.LFunction χ s ≠ 0}
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro χ
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, isOpen_univ]
    · simp only [hχ, ite_false]
      exact isOpen_ne_fun (DirichletCharacter.differentiable_LFunction hχ).continuous
        continuous_const
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    apply mem_iInter.mpr
    intro χ
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, mem_univ]
    · simp only [hχ, ite_false, mem_ofPred_eq]
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp)
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro χ hχ s hs ht
  by_cases hs1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs1
  · have hs1' : s.re < 1 := lt_of_not_ge hs1
    have hp : (1 : ℂ) + Complex.I * (s.im : ℂ) ∈ K :=
      ⟨s.im, abs_le.mp ht, rfl⟩
    have hdist : dist s ((1 : ℂ) + Complex.I * (s.im : ℂ)) < r := by
      have heq : s - ((1 : ℂ) + Complex.I * (s.im : ℂ)) = ((s.re - 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, heq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hs1')]
      linarith
    have hmem : s ∈ U := hrU (mem_thickening_iff.mpr ⟨_, hp, hdist⟩)
    have h := mem_iInter.mp hmem χ
    simpa only [hχ, ite_false, mem_ofPred_eq] using h
theorem QcQ [Fact AtTwo] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
  obtain ⟨c, hc, T, hT, hhigh⟩ := QcO
  obtain ⟨r, hr, hlow⟩ := Qcp T
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min c (r * Real.log 2), lt_min hc (mul_pos hr hlog2), ?_⟩
  intro χ hχ t β hβ
  have hH : 0 < Real.log (|t| + 2) := Qau t
  by_cases ht : T ≤ |t|
  · apply hhigh χ hχ t β ht
    have hdiv := div_le_div_of_nonneg_right (min_le_left c (r * Real.log 2)) hH.le
    linarith
  · apply hlow χ hχ ((β : ℂ) + Complex.I * (t : ℂ))
    · have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
      have hdiv : min c (r * Real.log 2) / Real.log (|t| + 2) ≤ r := by
        apply (div_le_iff₀ hH).mpr
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlog hr.le)
      simpa using (show 1 - r ≤ β by linarith)
    · simpa using (le_of_lt (lt_of_not_ge ht))
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Filter
open scoped BigOperators Classical Topology
theorem QcS [Fact DiskBounds] (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ (Qaq χ hχ t).toFinset,
      ((analyticOrderAt (Qac χ t) ρ).toNat : ℝ)) ≤
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
          Real.log (8 * Qab * (|t| + 4)) := by
  let f := Qac χ t
  have hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ f z := by
    intro z _
    exact (Qax χ hχ t).analyticAt z
  have hf0 : f 0 = 1 := Qay χ t
  have hfactor : ∀ ρ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f →
        ∀ᶠ w in 𝓝 ρ, f w = (w - ρ) ^ (analyticOrderAt f ρ).toNat * g w) := by
    intro ρ
    by_cases hρ : ρ ∈ Erdos970.zerosetKfR (7 / 8) (by norm_num) f
    · obtain ⟨g, hg, hgne, heq⟩ := Erdos970.QaP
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
  have hK : 1 ≤ Qab := by
    unfold Qab
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
  have hB : 1 < 8 * Qab * (|t| + 4) := by
    nlinarith [abs_nonneg t]
  exact Erdos970.Qbw
    (8 * Qab * (|t| + 4)) (15 / 16) (7 / 8) hB
    (by norm_num) (by norm_num) (by norm_num) f hf
    (by rw [hf0]; exact one_ne_zero) hf0 (Qaq χ hχ t) g
    (fun z hz => QaU χ hχ t (hz.trans (by norm_num))) hg
theorem QcR [Fact DiskBounds] (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4)
    (hn : Qac χ t z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ Qap χ t, η ≤ ‖z - ρ‖) :
    ‖deriv (Qac χ t) z / Qac χ t z‖ ≤
      (Qan +
        (1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) / η) *
          Real.log (8 * Qab * (|t| + 4)) := by
  let S := (Qaq χ hχ t).toFinset
  let m : ℂ → ℕ := fun ρ => (analyticOrderAt (Qac χ t) ρ).toNat
  have hsum : ‖∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) / η := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖(m ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) / η := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη
          (hd ρ ((Qaq χ hχ t).mem_toFinset.mp hρ))
      _ = _ := by rw [Finset.sum_div]
  have hcount := div_le_div_of_nonneg_right (QcS χ hχ t) hη.le
  have herr := QaG χ hχ t hz hn
  have htri := norm_add_le
    (deriv (Qac χ t) z / Qac χ t z -
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
    (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))
  rw [sub_add_cancel] at htri
  calc
    _ ≤ Qan *
        Real.log (8 * Qab * (|t| + 4)) +
          ((1 / Real.log ((15 / 16 : ℝ) / (7 / 8))) *
            Real.log (8 * Qab * (|t| + 4))) / η := by
      exact htri.trans (add_le_add herr (hsum.trans hcount))
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
lemma QaK (t : ℝ) : 1 / 2 ≤ Real.log (|t| + 2) := by
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  exact hlog.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
lemma Qc1 (χ : DirichletCharacter ℂ 5) (t : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    |(Qah t ρ).im| ≤ |t| + 2 := by
  have hn : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  have hi := (Complex.abs_im_le_norm ρ).trans hn
  have he : (Qah t ρ).im = t + (3 / 2 : ℝ) * ρ.im := by
    simp [Qah, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |t| + |(3 / 2 : ℝ) * ρ.im| := abs_add_le _ _
    _ = |t| + (3 / 2 : ℝ) * |ρ.im| := by rw [abs_mul]; norm_num
    _ ≤ _ := by linarith
lemma Qc2 (χ : DirichletCharacter ℂ 5) (t : ℝ)
    {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    Real.log (|(Qah t ρ).im| + 2) ≤ 2 * Real.log (|t| + 2) := by
  calc
    _ ≤ Real.log ((|t| + 2) ^ 2) := by
      apply Real.log_le_log (by positivity)
      have h := Qc1 χ t hρ
      nlinarith [abs_nonneg t, sq_nonneg (|t|)]
    _ = _ := by rw [Real.log_pow]; norm_num
lemma Qdx {c : ℝ} (hc : 0 < c)
    (hfree : ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
        DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0)
    (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (t σ : ℝ)
    (hσ : 1 - c / (4 * Real.log (|t| + 2)) ≤ σ)
    {ρ : ℂ} (hρ : ρ ∈ Qap χ t) :
    c / (6 * Real.log (|t| + 2)) ≤ ‖Qae σ - ρ‖ := by
  let v := Qah t ρ
  have hzero : DirichletCharacter.LFunction χ ((v.re : ℂ) + Complex.I * (v.im : ℂ)) = 0 := by
    have he : (v.re : ℂ) + Complex.I * (v.im : ℂ) = v := by
      apply Complex.ext <;> simp
    rw [he]
    exact QaV χ t hρ
  have hv : v.re < 1 - c / Real.log (|v.im| + 2) := by
    by_contra! h
    exact hfree χ hχ v.im v.re h hzero
  have hH := Qau t
  have hvH := Qau v.im
  have hlog := Qc2 χ t hρ
  have hinv : c / (2 * Real.log (|t| + 2)) ≤ c / Real.log (|v.im| + 2) :=
    div_le_div_of_nonneg_left hc.le hvH hlog
  have hgap : c / (4 * Real.log (|t| + 2)) ≤ σ - v.re := by
    have he : c / (2 * Real.log (|t| + 2)) = 2 * (c / (4 * Real.log (|t| + 2))) := by ring
    rw [he] at hinv
    linarith
  have hre : (Qae σ - ρ).re = (2 / 3 : ℝ) * (σ - v.re) := by
    dsimp [Qae, v, Qah]
    simp only [Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    norm_num
    ring
  calc
    _ = (2 / 3 : ℝ) * (c / (4 * Real.log (|t| + 2))) := by ring
    _ ≤ (2 / 3 : ℝ) * (σ - v.re) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = (Qae σ - ρ).re := hre.symm
    _ ≤ |(Qae σ - ρ).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _
end TPC
end OAI
namespace OAI
namespace TPC
open Complex
open scoped Classical
theorem QcG [Fact AtTwo] [Fact DiskBounds] : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t σ : ℝ),
      1 - c / Real.log (|t| + 2) ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C * Real.log (|t| + 2) ^ 2 := by
  obtain ⟨c0, hc0, hfree0⟩ := QcQ
  let c := min c0 (1 / 4)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have hcsmall : c ≤ 1 / 4 := min_le_right _ _
  have hfree : ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ (t β : ℝ),
      1 - c / Real.log (|t| + 2) ≤ β →
      DirichletCharacter.LFunction χ ((β : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    intro χ hχ t β hβ
    apply hfree0 χ hχ t β
    have hd := div_le_div_of_nonneg_right (min_le_left c0 (1 / 4))
      (Qau t).le
    linarith
  let P := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hP : 0 < P := by dsimp [P]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  let A := Real.log (16 * Qab) / Real.log 2 + 1
  have hA : 0 < A := by
    have hK : 1 ≤ Qab := by
      unfold Qab
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)
    have hlog : 0 ≤ Real.log (16 * Qab) := Real.log_nonneg (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A]
    positivity
  let C := A * (2 * Qan + 6 * P / c)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hA (add_pos (mul_pos (by norm_num) Qaw)
      (div_pos (mul_pos (by norm_num) hP) hc))
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro χ hχ t σ hσ hσ2
  let H := Real.log (|t| + 2)
  have hH : 0 < H := Qau t
  have hHhalf : 1 / 2 ≤ H := QaK t
  have hσ' : 1 - c / (4 * H) ≤ σ := by
    have he : (c / 4) / H = c / (4 * H) := by ring
    change 1 - (c / 4) / H ≤ σ at hσ
    rwa [he] at hσ
  have hsmall : c / (4 * H) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
    nlinarith
  have hσlow : 7 / 8 ≤ σ := by linarith
  have hne : DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
    apply hfree χ hχ t σ
    have hi : c / (4 * H) ≤ c / H :=
      div_le_div_of_nonneg_left hc.le hH (by linarith)
    linarith
  refine ⟨hne, ?_⟩
  let z := Qae σ
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [show z = Qae σ from rfl, Qae,
      Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hp : DirichletCharacter.LFunction χ (Qah t z) ≠ 0 := by
    rwa [Qat]
  have hn : Qac χ t z ≠ 0 :=
    div_ne_zero hp (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num))
  have hd : ∀ ρ ∈ Qap χ t, c / (6 * H) ≤ ‖z - ρ‖ := by
    intro ρ hρ
    exact Qdx hc hfree χ hχ t σ hσ' hρ
  have he := QcR χ hχ t hz hn
    (show 0 < c / (6 * H) by positivity) hd
  have hcoef : 0 ≤ Qan + P / (c / (6 * H)) := by
    exact add_nonneg Qaw.le (div_nonneg hP.le (by positivity))
  have hlog := mul_le_mul_of_nonneg_left (Qa6 t) hcoef
  have htotal := he.trans hlog
  have hrecip : P / (c / (6 * H)) = (6 * P / c) * H := by
    field_simp
  change _ ≤ (Qan + P / (c / (6 * H))) * (A * H) at htotal
  rw [hrecip] at htotal
  have hlinear : H ≤ 2 * H ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlinear
    (mul_nonneg hA.le Qaw.le)
  have htotal' : ‖deriv (Qac χ t) z /
      Qac χ t z‖ ≤ C * H ^ 2 := by
    dsimp [C]
    nlinarith only [htotal, hmul]
  rw [QaH χ hχ t z hp, norm_mul, Qat] at htotal'
  norm_num at htotal'
  apply (le_mul_of_one_le_left (norm_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans
  simpa only [norm_div] using htotal'
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set
theorem QcD [Fact AtTwo] [Fact DiskBounds] : ∃ a C : ℝ,
    0 < a ∧ a ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ T : ℝ, 2 ≤ T →
      ∀ s : ℂ, 1 - a / Real.log (T + 2) ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          C * Real.log (T + 2) ^ 2 := by
  obtain ⟨c, C, hc, hC, hbound⟩ := QcG
  let a := min c (1 / 4)
  have ha : 0 < a := lt_min hc (by norm_num)
  have hac : a ≤ c := min_le_left _ _
  refine ⟨a, C, ha, min_le_right _ _, hC, ?_⟩
  intro χ hχ T hT s hs hs2 ht
  have hH : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hh := Qau s.im
  have hlog : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hdiv : a / Real.log (T + 2) ≤ c / Real.log (|s.im| + 2) :=
    (div_le_div_of_nonneg_left ha.le hh hlog).trans
      (div_le_div_of_nonneg_right hac hh.le)
  have hs' : 1 - c / Real.log (|s.im| + 2) ≤ s.re := by linarith
  have he : (s.re : ℂ) + Complex.I * (s.im : ℂ) = s := by
    apply Complex.ext <;> simp
  have hb := hbound χ hχ s.im s.re hs' hs2
  rw [he] at hb
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hlog 2) hC.le
lemma QcB (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {s : ℂ} (hs : DirichletCharacter.LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (fun z =>
      -deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z) s := by
  have hf := DirichletCharacter.differentiable_LFunction hχ
  exact ((hf.analyticAt s).deriv.differentiableAt.neg).div (hf s) hs
lemma Qa9 (χ : DirichletCharacter ℂ 5)
    (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : DirichletCharacter.LFunction χ s ≠ 0) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt ℂ (fun z =>
      (-deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z) *
        Qad x z) s := by
  apply (QcB χ hχ hs).mul
  unfold Qad
  apply DifferentiableAt.div
  · exact differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  · fun_prop
  · exact mul_ne_zero hs0 hs1
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Set Erdos970 MeasureTheory intervalIntegral
lemma Qdc {f : ℂ → ℂ} {a b T : ℝ}
    (hf : DifferentiableOn ℂ f (Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
      ((b : ℂ) + Complex.I * (T : ℂ)))) :
    VIntegral f b (-T) T =
      VIntegral f a (-T) T + HIntegral f a b T - HIntegral f a b (-T) := by
  have hz := Erdos970.HolomorphicOn.vanishesOnRectangle hf (subset_refl _)
  simp only [QaN, Complex.sub_re, Complex.add_re, Complex.sub_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    zero_sub, sub_zero, add_zero, zero_add] at hz
  linear_combination hz
lemma Qdd {f : ℂ → ℂ} {a b T B : ℝ}
    (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f (Rectangle ((a : ℂ) - Complex.I * (T : ℂ))
      ((b : ℂ) + Complex.I * (T : ℂ))))
    (hup : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B)
    (hdown : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖VIntegral f b (-T) T‖ ≤ ‖VIntegral f a (-T) T‖ + 2 * B * (b - a) := by
  have htop : ‖HIntegral f a b T‖ ≤ B * (b - a) := by
    have hpoint : ∀ σ ∈ uIoc a b, ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B := by
      intro σ hσ
      exact hup σ (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hσ))
    simpa only [HIntegral, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have hbot : ‖HIntegral f a b (-T)‖ ≤ B * (b - a) := by
    have hpoint : ∀ σ ∈ uIoc a b, ‖f ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ ≤ B := by
      intro σ hσ
      exact hdown σ (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hσ))
    simpa only [HIntegral, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [Qdc hf]
  calc
    _ ≤ ‖VIntegral f a (-T) T + HIntegral f a b T‖ + ‖HIntegral f a b (-T)‖ := norm_sub_le _ _
    _ ≤ (‖VIntegral f a (-T) T‖ + ‖HIntegral f a b T‖) + ‖HIntegral f a b (-T)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith
lemma Qdt {f : ℂ → ℂ} {σ T D : ℝ}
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
open Complex Set Erdos970
noncomputable def Qak (χ : DirichletCharacter ℂ 5)
    (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
    Qad x s
theorem Qcu [Fact AtTwo] [Fact DiskBounds] : ∃ a C : ℝ,
    0 < a ∧ a ≤ 1 / 4 ∧ 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ T x b : ℝ,
      2 ≤ T → 1 ≤ x → 1 - a / Real.log (T + 2) ≤ b → b ≤ 2 →
      ‖VIntegral (Qak χ x) b (-T) T‖ ≤
        4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
          2 * (b - (1 - a / Real.log (T + 2))) *
            (C * Real.log (T + 2) ^ 2 * x ^ b / T ^ 2) := by
  obtain ⟨a, C, ha, ha4, hC, hreg⟩ := QcD
  refine ⟨a, C, ha, ha4, hC, ?_⟩
  intro χ hχ T x b hT hx hab hb2
  let A := 1 - a / Real.log (T + 2)
  let H := Real.log (T + 2)
  have hTp : 0 < T := by linarith
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hH : 0 < H := Real.log_pos (by linarith)
  have hHhalf : 1 / 2 ≤ H := by
    simpa only [abs_of_nonneg hTp.le] using QaK T
  have hAhalf : 1 / 2 ≤ A := by
    have hadiv : a / H ≤ 1 / 2 := by
      apply (div_le_iff₀ hH).mpr
      linarith
    dsimp [A, H] at *
    linarith
  have heval (σ t : ℝ) (hσ : A ≤ σ) (hσ2 : σ ≤ 2) (ht : |t| ≤ T) :
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * H ^ 2 := by
    have he := hreg χ hχ T hT ((σ : ℂ) + (t : ℂ) * Complex.I)
      (by
        have hr : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
        rw [hr]
        exact hσ) (by simpa using hσ2) (by simpa using ht)
    exact ⟨he.1, by simpa only [neg_div, norm_neg] using he.2⟩
  have hf : DifferentiableOn ℂ (Qak χ x)
      (Rectangle ((A : ℂ) - Complex.I * (T : ℂ)) ((b : ℂ) + Complex.I * (T : ℂ))) := by
    intro s hs
    have hab' : A ≤ b := hab
    have hs' : s.re ∈ Icc A b ∧ s.im ∈ Icc (-T) T := by
      simpa [Rectangle, Complex.mem_reProdIm, uIcc_of_le hab', uIcc_of_le (show -T ≤ T by linarith)] using hs
    have hn := (hreg χ hχ T hT s hs'.1.1 (hs'.1.2.trans hb2) (abs_le.mpr hs'.2)).1
    have hs0 : s ≠ 0 := by
      intro he
      have hre := hs'.1.1
      rw [he] at hre
      simp only [Complex.zero_re] at hre
      linarith
    have hs1 : s + 1 ≠ 0 := by
      intro he
      have hre := congrArg Complex.re he
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [hs'.1.1]
    exact (Qa9 χ hχ hxp hn hs0 hs1).differentiableWithinAt
  have hside (t : ℝ) (ht : |t| = T) :
      ∀ σ ∈ Icc A b, ‖Qak χ x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * H ^ 2 * x ^ b / T ^ 2 := by
    intro σ hσ
    have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
    have ht2 : t ^ 2 = T ^ 2 := by rw [← sq_abs, ht]
    have hlog := (heval σ t hσ.1 (hσ.2.trans hb2) ht.le).2
    have hk := Qba hxp σ ht0
    have hpow : x ^ σ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx hσ.2
    calc
      _ = ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖Qad x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
      _ ≤ (C * H ^ 2) * (x ^ σ / t ^ 2) :=
        mul_le_mul hlog hk (norm_nonneg _) (mul_nonneg hC.le (sq_nonneg H))
      _ ≤ _ := by
        rw [ht2, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
          (mul_nonneg hC.le (sq_nonneg H))) (sq_nonneg T)
  have hv : ‖VIntegral (Qak χ x) A (-T) T‖ ≤
      (4 * C * H ^ 2 * x ^ A) * Real.pi := by
    apply Qdt hTp.le (by positivity)
    intro t ht
    have hlog := (heval A t le_rfl (hab.trans hb2) (abs_le.mpr ht)).2
    have hk := QaL hxp hAhalf t
    calc
      _ = ‖-deriv (DirichletCharacter.LFunction χ) ((A : ℂ) + (t : ℂ) * Complex.I) /
          DirichletCharacter.LFunction χ ((A : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖Qad x ((A : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
      _ ≤ (C * H ^ 2) * (4 * x ^ A / (1 + t ^ 2)) :=
        mul_le_mul hlog hk (norm_nonneg _) (mul_nonneg hC.le (sq_nonneg H))
      _ = _ := by ring
  have hs := Qdd hab hf
    (hside T (abs_of_nonneg hTp.le)) (hside (-T) (by simp [abs_of_nonneg hTp.le]))
  calc
    _ ≤ (4 * C * H ^ 2 * x ^ A) * Real.pi +
        2 * (C * H ^ 2 * x ^ b / T ^ 2) * (b - A) :=
      hs.trans (add_le_add hv le_rfl)
    _ = _ := by dsimp [A, H]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction Erdos970
open scoped BigOperators
lemma QcH (χ : DirichletCharacter ℂ 5) (n : ℕ) :
    ‖Qaa χ n‖ ≤ ‖(vonMangoldt n : ℂ)‖ := by
  unfold Qaa
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq
    (one_mul _)
lemma QcF (χ : DirichletCharacter ℂ 5)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simpa [s] using hσ
  have hsum := χ.LSeriesSummable_twist_vonMangoldt hs
  have hsum0 := LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have hterm (n : ℕ) : ‖LSeries.term (Qaa χ) s n‖ ≤
      ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖ := by
    have he : ‖LSeries.term (Qaa χ) s n‖ =
        ‖LSeries.term (Qaa χ) (σ : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, s, add_re, ofReal_re, mul_I_re, ofReal_im,
        neg_zero, add_zero]
    rw [he]
    exact LSeries.norm_term_le _ (QcH χ n)
  have heq : (∑' n, ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖) =
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
    rw [Qbp σ hσ]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero hn]
  rw [← QaB χ hs]
  change ‖∑' n, LSeries.term (Qaa χ) s n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hsum0.norm).trans_eq heq)
theorem QcE [Fact AtOne] : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5) (δ t : ℝ), 0 < δ →
      ‖-deriv (DirichletCharacter.LFunction χ) (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1 / δ + C := by
  obtain ⟨C, hC, hbound⟩ := Z0bound_const
  refine ⟨C, lt_trans zero_lt_one hC, ?_⟩
  intro χ δ t hδ
  have hmain := QcF χ (by linarith : 1 < 1 + δ) t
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
open Complex MeasureTheory Set Erdos970
lemma Qa5 {f : ℝ → ℂ} {T D : ℝ}
    (hT : 0 < T) (hbound : ∀ t ∈ Ioi T, ‖f t‖ ≤ D / t ^ 2) :
    ‖∫ t in Ioi T, f t‖ ≤ D / T := by
  have hi : IntegrableOn (fun t : ℝ => D * t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul D
  have he : (∫ t in Ioi T, D * t ^ (-2 : ℝ)) = D / T := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  apply (norm_integral_le_of_norm_le hi ?_).trans_eq he
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  convert! hbound t ht using 1
  rw [Real.rpow_neg (le_of_lt (hT.trans ht)), Real.rpow_two, div_eq_mul_inv]
lemma Qdu {f : ℂ → ℂ} {σ T D : ℝ}
    (hT : 0 < T)
    (hf : Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)))
    (hbound : ∀ t : ℝ, T ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / t ^ 2) :
    ‖Qam f σ - VIntegral f σ (-T) T‖ ≤ 2 * D / T := by
  have hup : ‖∫ t in Ioi T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / T := by
    apply Qa5 hT
    intro t ht
    exact hbound t (by rw [abs_of_pos (hT.trans ht)]; exact ht.le)
  have hdown : ‖∫ t in Iic (-T), f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ D / T := by
    rw [← integral_comp_neg_Ioi T]
    apply Qa5 hT
    intro t ht
    have hb := hbound (-t) (by rw [abs_neg, abs_of_pos (hT.trans ht)]; exact ht.le)
    simpa only [neg_sq] using hb
  have he := QdG (f := f) (σ := σ) (-T) T hf
  rw [he]
  have halg (a b c : ℂ) : a + b + c - b = a + c := by ring
  rw [halg]
  calc
    _ ≤ ‖Complex.I • (∫ t in Iic (-T), f ((σ : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖Complex.I • (∫ t in Ici T, f ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = ‖∫ t in Iic (-T), f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ t in Ioi T, f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_smul, norm_smul, norm_I, one_mul, one_mul, integral_Ici_eq_integral_Ioi]
    _ ≤ D / T + D / T := add_le_add hdown hup
    _ = _ := by ring
lemma QcV (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1)
    {x σ B : ℝ} (hx : 0 < x) (hσ : 1 < σ) (hB : 0 ≤ B)
    (hbound : ∀ t : ℝ,
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B) :
    Integrable (fun t : ℝ => Qak χ x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : Continuous (fun t : ℝ =>
      Qak χ x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hsr : 1 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ.le
    have hn := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hsr
    have h0 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, zero_re] at hr
      linarith
    have h1 : (σ : ℂ) + (t : ℂ) * Complex.I + 1 ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
        one_re, zero_re] at hr
      linarith
    have hline : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) t := by
      fun_prop
    exact (Qa9 χ hχ hx hn h0 h1).continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) hline
  have hi : Integrable (fun t : ℝ => B * (4 * x ^ σ / (1 + t ^ 2))) := by
    simpa only [div_eq_mul_inv, mul_assoc] using
      (integrable_inv_one_add_sq.const_mul (B * (4 * x ^ σ)))
  apply hi.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Qak, norm_mul]
    exact mul_le_mul (hbound t) (QaL hx (by linarith) t)
      (norm_nonneg _) hB
theorem QcZ [Fact AtOne] : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ δ x T : ℝ,
      0 < δ → 0 < x → 0 < T →
      ‖Qam (Qak χ x) (1 + δ) -
        VIntegral (Qak χ x) (1 + δ) (-T) T‖ ≤
          2 * (1 / δ + C) * x ^ (1 + δ) / T := by
  obtain ⟨C, hC, hb⟩ := QcE
  refine ⟨C, hC, ?_⟩
  intro χ hχ δ x T hδ hx hT
  have hB : 0 ≤ 1 / δ + C := by positivity
  have hi := QcV χ hχ hx (by linarith : 1 < 1 + δ) hB
    (hb χ δ · hδ)
  have ht := Qdu hT hi (D := (1 / δ + C) * x ^ (1 + δ)) ?_
  · simpa only [mul_assoc] using ht
  intro t ht
  have ht0 : t ≠ 0 := by intro he; simp [he] at ht; linarith
  rw [Qak, norm_mul]
  exact (mul_le_mul (hb χ δ t hδ) (Qba hx (1 + δ) ht0)
    (norm_nonneg _) hB).trans_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Complex Erdos970
lemma QcX : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ ≤ 1 := by
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
  exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp
theorem Qdf [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ a C D : ℝ,
    0 < a ∧ a ≤ 1 / 4 ∧ 0 < C ∧ 0 < D ∧
    ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 → ∀ T x δ : ℝ,
      2 ≤ T → 1 ≤ x → 0 < δ → δ ≤ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖Qaf χ x‖ ≤
        4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
          4 * C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2 +
          2 * (1 / δ + D) * x ^ (1 + δ) / T := by
  obtain ⟨a, C, ha, ha4, hC, hfinite⟩ := Qcu
  obtain ⟨D, hD, htail⟩ := QcZ
  refine ⟨a, C, D, ha, ha4, hC, hD, ?_⟩
  intro χ hχ T x δ hT hx hδ hδ1 hxnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hH : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hleft : 1 - a / Real.log (T + 2) ≤ 1 + δ := by
    have hd := div_nonneg ha.le hH.le
    linarith
  have hfin := hfinite χ hχ T x (1 + δ) hT hx hleft (by linarith)
  have hta := htail χ hχ δ x T hδ hxpos (by linarith)
  have hlength : 1 + δ - (1 - a / Real.log (T + 2)) ≤ 2 := by
    have hlog : 1 / 2 ≤ Real.log (T + 2) := by
      simpa only [abs_of_nonneg (by linarith : 0 ≤ T)] using QaK T
    have hdiv : a / Real.log (T + 2) ≤ 1 := (div_le_one hH).mpr (by linarith)
    linarith
  have hfin' : ‖VIntegral (Qak χ x) (1 + δ) (-T) T‖ ≤
      4 * Real.pi * C * Real.log (T + 2) ^ 2 * x ^ (1 - a / Real.log (T + 2)) +
        4 * C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2 := by
    apply hfin.trans
    apply add_le_add le_rfl
    calc
      _ ≤ 2 * 2 * (C * Real.log (T + 2) ^ 2 * x ^ (1 + δ) / T ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlength (by norm_num))
          (by positivity)
      _ = _ := by ring
  have hvert : ‖Qam (Qak χ x) (1 + δ)‖ ≤
      ‖VIntegral (Qak χ x) (1 + δ) (-T) T‖ +
        2 * (1 / δ + D) * x ^ (1 + δ) / T := by
    exact (norm_le_insert' _ _).trans (add_le_add le_rfl hta)
  rw [Qb4 χ hxpos (by linarith : 1 < 1 + δ) hxnat]
  change ‖(1 / (2 * Real.pi * Complex.I)) •
    Qam (Qak χ x) (1 + δ)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖Qam (Qak χ x) (1 + δ)‖ :=
      (mul_le_mul_of_nonneg_right QcX (norm_nonneg _)).trans_eq
        (one_mul _)
    _ ≤ _ := hvert.trans (add_le_add hfin' le_rfl)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qa8 {y : ℝ} (hy : 2 ≤ y) :
    2 ≤ Real.exp y ∧ y ≤ Real.log (Real.exp y + 2) ∧
      Real.log (Real.exp y + 2) ≤ 2 * y := by
  have he : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  refine ⟨he, ?_, ?_⟩
  · simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos y) (by linarith : Real.exp y ≤ Real.exp y + 2)
  · have hh : Real.exp y + 2 ≤ Real.exp (2 * y) := by
      rw [show 2 * y = y + y by ring, Real.exp_add]
      nlinarith
    simpa only [Real.log_exp] using Real.log_le_log (by positivity) hh
lemma QcY {y : ℝ} (hy : 0 < y) :
    (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) = Real.exp (y ^ 2 + 1) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp
lemma QcW {a y H : ℝ} (ha : 0 ≤ a) (hy : 0 < y)
    (hH : 0 < H) (hHle : H ≤ 2 * y) :
    (Real.exp (y ^ 2)) ^ (1 - a / H) ≤ Real.exp (y ^ 2 - a * y / 2) := by
  have hq : y / 2 ≤ y ^ 2 / H := (le_div_iff₀ hH).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left hq ha
  have he : a * (y ^ 2 / H) = y ^ 2 * (a / H) := by ring
  rw [he] at hm
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply Real.exp_le_exp.mpr
  nlinarith
lemma Qbb (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, K * y ^ 2 * Real.exp (1 - c * y) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).const_mul
    (K * Real.exp 1)
  simp only [mul_zero] at ht
  have he : (fun y : ℝ => K * y ^ 2 * Real.exp (1 - c * y)) =
      (fun y : ℝ => (K * Real.exp 1) * (y ^ (2 : ℝ) * Real.exp (-c * y))) := by
    funext y
    rw [Real.rpow_two, show 1 - c * y = 1 + (-c * y) by ring, Real.exp_add]
    ring
  rw [← he] at ht
  exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => h.le
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qcr {a C D y : ℝ}
    (ha : 0 < a) (ha4 : a ≤ 1 / 4) (hC : 0 < C) (hD : 0 < D) (hy : 2 ≤ y) :
    4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 *
        (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) +
      4 * C * Real.log (Real.exp y + 2) ^ 2 *
        (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 +
      2 * (1 / (1 / y ^ 2) + D) *
        (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
      (16 * Real.pi * C + 16 * C + 2 * (1 + D)) * y ^ 2 *
        Real.exp (y ^ 2 + 1 - a * y / 2) := by
  have hyp : 0 < y := by linarith
  obtain ⟨_, hHlo, hHhi⟩ := Qa8 hy
  have hHpos : 0 < Real.log (Real.exp y + 2) := hyp.trans_le hHlo
  have hHsq : Real.log (Real.exp y + 2) ^ 2 ≤ 4 * y ^ 2 := by
    convert! pow_le_pow_left₀ hHpos.le hHhi 2 using 1; ring
  have hleft := QcW ha.le hyp hHpos hHhi
  have hright := QcY hyp
  have hheight : (Real.exp y) ^ 2 = Real.exp (2 * y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  let F := Real.exp (y ^ 2 + 1 - a * y / 2)
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have h1 : 4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 *
      (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) ≤
        (16 * Real.pi * C * y ^ 2) * F := by
    have hp : (Real.exp (y ^ 2)) ^ (1 - a / Real.log (Real.exp y + 2)) ≤ F :=
      hleft.trans (Real.exp_le_exp.mpr (by linarith))
    have hc : 4 * Real.pi * C * Real.log (Real.exp y + 2) ^ 2 ≤
        16 * Real.pi * C * y ^ 2 := by
      convert! mul_le_mul_of_nonneg_left hHsq
        (by positivity : 0 ≤ 4 * Real.pi * C) using 1; ring
    exact mul_le_mul hc hp (Real.rpow_nonneg (Real.exp_pos _).le _)
      (by positivity)
  have h2 : 4 * C * Real.log (Real.exp y + 2) ^ 2 *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / (Real.exp y) ^ 2 ≤
        (16 * C * y ^ 2) * F := by
    have he : Real.exp (y ^ 2 + 1 - 2 * y) ≤ F := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hright, hheight, mul_div_assoc, ← Real.exp_sub]
    have hc : 4 * C * Real.log (Real.exp y + 2) ^ 2 ≤ 16 * C * y ^ 2 := by
      convert! mul_le_mul_of_nonneg_left hHsq (by positivity : 0 ≤ 4 * C)
        using 1; ring
    exact mul_le_mul hc
      he (Real.exp_pos _).le (by positivity)
  have h3 : 2 * (1 / (1 / y ^ 2) + D) *
      (Real.exp (y ^ 2)) ^ (1 + 1 / y ^ 2) / Real.exp y ≤
        (2 * (1 + D) * y ^ 2) * F := by
    have he : Real.exp (y ^ 2 + 1 - y) ≤ F := by
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [one_div_one_div, hright, mul_div_assoc, ← Real.exp_sub]
    have hysq : 1 ≤ y ^ 2 := by nlinarith
    have hc : 2 * (y ^ 2 + D) ≤ 2 * (1 + D) * y ^ 2 := by
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hysq)]
    exact mul_le_mul hc
      he (Real.exp_pos _).le (by positivity)
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [F]; ring)
theorem Qdh [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ y : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, Real.exp (y ^ 2) ≠ (n : ℝ)) →
      ‖Qaf χ (Real.exp (y ^ 2))‖ ≤ Real.exp (y ^ 2 - c * y) := by
  obtain ⟨a, C, D, ha, ha4, hC, hD, hbound⟩ := Qdf
  let c := a / 4
  let K := 16 * Real.pi * C + 16 * C + 2 * (1 + D)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), Qbb K c hc]
    with y hy hpoly χ hχ hxnat
  have hyp : 0 < y := by linarith
  have hδ : 0 < 1 / y ^ 2 := by positivity
  have hδ1 : 1 / y ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hx1 : 1 ≤ Real.exp (y ^ 2) := Real.one_le_exp (sq_nonneg y)
  have hmain := hbound χ hχ (Real.exp y) (Real.exp (y ^ 2)) (1 / y ^ 2)
    (Qa8 hy).1 hx1 hδ hδ1 hxnat
  have hnum := Qcr ha ha4 hC hD hy
  apply (hmain.trans hnum).trans
  have he : K * y ^ 2 * Real.exp (y ^ 2 + 1 - a * y / 2) =
      (K * y ^ 2 * Real.exp (1 - c * y)) * Real.exp (y ^ 2 - c * y) := by
    have hexp : y ^ 2 + 1 - a * y / 2 = (1 - c * y) + (y ^ 2 - c * y) := by
      dsimp [c]
      ring
    rw [hexp, Real.exp_add]
    ring
  change K * y ^ 2 * Real.exp (y ^ 2 + 1 - a * y / 2) ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq (one_mul _)
theorem Qdg [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖Qaf χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hbound⟩ := Qdh
  refine ⟨c, hc, ?_⟩
  have hcomp := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually hbound
  filter_upwards [hcomp, eventually_ge_atTop (1 : ℝ)] with x hmain hx χ hχ hxnat
  dsimp only [Function.comp_def] at hmain
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hs : Real.sqrt (Real.log x) ^ 2 = Real.log x :=
    Real.sq_sqrt (Real.log_nonneg hx)
  have hb := hmain χ hχ (by simpa only [hs, Real.exp_log hxpos] using hxnat)
  simpa only [hs, Real.exp_log hxpos, sub_eq_add_neg, Real.exp_add,
    neg_mul] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QcN {x : ℝ} (hx : 0 ≤ x)
    (hxn : ∀ n : ℕ, x ≠ (n : ℝ)) (m : ℕ) :
    ∀ n : ℕ, x + m ≠ (n : ℝ) := by
  intro n he
  have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by linarith)
  apply hxn (n - m)
  rw [Nat.cast_sub hmn]
  linarith
lemma Qdr (χ : DirichletCharacter ℂ 5)
    {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) {m : ℕ} (hm : 0 < m)
    (hmlow : x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤ m)
    (hmhigh : (m : ℝ) ≤ 2 * (x * Real.exp (-(c / 2) * Real.sqrt (Real.log x))))
    (hsx : ‖Qaf χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)))
    (hsy : ‖Qaf χ (x + m)‖ ≤
      (x + m) * Real.exp (-c * Real.sqrt (Real.log (x + m)))) :
    ‖Qag χ x‖ ≤
      x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
  let S := Real.sqrt (Real.log x)
  let E := Real.exp (-c * S)
  let e := Real.exp (-(c / 2) * S)
  let v := x * e
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hep : 0 < e := Real.exp_pos _
  have hvp : 0 < v := mul_pos hxp hep
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith : -(c / 2) ≤ 0) hS)
  have hm2 : (m : ℝ) ≤ 2 * x := hmhigh.trans (by
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hxp.le he1) (by norm_num))
  have hy3 : x + (m : ℝ) ≤ 3 * x := by linarith
  have hyp : 0 < x + (m : ℝ) := by positivity
  have hlog : Real.log (x + m) ≤ Real.log (3 * x) :=
    Real.log_le_log hyp hy3
  have hlognonneg : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hSmono : S ≤ Real.sqrt (Real.log (x + m)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hxp (le_add_of_nonneg_right (Nat.cast_nonneg m)))
  have hEmono : Real.exp (-c * Real.sqrt (Real.log (x + m))) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hSmono (neg_nonpos.mpr hc.le)
  have hybound : ‖Qaf χ (x + m)‖ ≤ (x + m) * E :=
    hsy.trans (mul_le_mul_of_nonneg_left hEmono hyp.le)
  have hquad : (x + (m : ℝ)) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
  have hnum : (x + m) * ‖Qaf χ (x + m)‖ +
      x * ‖Qaf χ x‖ ≤ 10 * x ^ 2 * E := by
    have hyb := mul_le_mul_of_nonneg_left hybound hyp.le
    have hxb := mul_le_mul_of_nonneg_left hsx hxp.le
    have hqb := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-c * S)).le
    change x * ‖Qaf χ x‖ ≤ x * (x * E) at hxb
    nlinarith
  have hupper := Qdq χ hxp hm
  have hquot : 10 * x ^ 2 * E / (m : ℝ) ≤ 10 * x ^ 2 * E / v :=
    div_le_div_of_nonneg_left (by dsimp [E]; positivity) hvp hmlow
  have htail : (m : ℝ) * Real.log (x + m) ≤ 2 * v * Real.log (3 * x) := by
    calc
      _ ≤ (m : ℝ) * Real.log (3 * x) := mul_le_mul_of_nonneg_left hlog hmp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hmhigh hlognonneg
  have hEe : E = e ^ 2 := by
    dsimp [E, e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (10 * x ^ 2 * E + (m : ℝ) ^ 2 * Real.log (x + m)) / m :=
      hupper.trans (div_le_div_of_nonneg_right (add_le_add hnum le_rfl) hmp.le)
    _ = 10 * x ^ 2 * E / m + (m : ℝ) * Real.log (x + m) := by
      field_simp
    _ ≤ 10 * x ^ 2 * E / v + 2 * v * Real.log (3 * x) := add_le_add hquot htail
    _ = _ := by
      change 10 * x ^ 2 * E / v + 2 * v * Real.log (3 * x) =
        x * (10 + 2 * Real.log (3 * x)) * e
      rw [hEe]
      dsimp [v]
      field_simp
lemma Qds (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ∧
      (10 + 2 * Real.log (3 * x)) *
        Real.exp (-(c / 4) * Real.sqrt (Real.log x)) ≤ 1 := by
  have hp := Qbb 16 (c / 4) (by positivity)
  have hs := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
    ((eventually_ge_atTop (max 1 (c / 2))).and hp)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with x h hx
  let S := Real.sqrt (Real.log x)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hS1 : 1 ≤ S := (le_max_left _ _).trans h.1
  have hSc : c / 2 ≤ S := (le_max_right _ _).trans h.1
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx)
  constructor
  · have he : x * Real.exp (-(c / 2) * S) = Real.exp (S ^ 2 - (c / 2) * S) := by
      rw [hSsq, sub_eq_add_neg, Real.exp_add, Real.exp_log hxp]
      congr 1
      ring_nf
    change 1 ≤ x * Real.exp (-(c / 2) * S)
    rw [he]
    apply Real.one_le_exp
    nlinarith [mul_nonneg hS0 (sub_nonneg.mpr hSc)]
  · have hlog3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hcoef : 10 + 2 * Real.log (3 * x) ≤ 16 * S ^ 2 := by
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hxp.ne']
      nlinarith [sq_nonneg (S - 1)]
    have he : Real.exp (-(c / 4) * S) ≤ Real.exp (1 - (c / 4) * S) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul hcoef he (Real.exp_pos _).le (by positivity)).trans h.2
theorem Qdp [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖Qag χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hs⟩ := Qdg
  obtain ⟨X, hX⟩ := eventually_atTop.mp hs
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ),
    Qds c hc] with x hxX hx hscale χ hχ hxnat
  let S := Real.sqrt (Real.log x)
  let v := x * Real.exp (-(c / 2) * S)
  let m := ⌈v⌉₊
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hv1 : 1 ≤ v := hscale.1
  have hvp : 0 < v := zero_lt_one.trans_le hv1
  have hmlo : v ≤ (m : ℝ) := Nat.le_ceil v
  have hm : 0 < m := by
    have hmp : 0 < (m : ℝ) := hvp.trans_le hmlo
    exact_mod_cast hmp
  have hmhi : (m : ℝ) ≤ 2 * v := by
    have hh : (m : ℝ) < v + 1 := Nat.ceil_lt_add_one hvp.le
    linarith
  have hys : X ≤ x + (m : ℝ) :=
    hxX.trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hnum := Qdr χ hx hc hm hmlo hmhi
    (hX x hxX χ hχ hxnat)
    (hX (x + m) hys χ hχ (QcN (by linarith) hxnat m))
  have he : x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * S) =
      (x * Real.exp (-(c / 4) * S)) *
        ((10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 4) * S)) := by
    have harg : -(c / 2) * S = -(c / 4) * S + -(c / 4) * S := by ring
    rw [harg, Real.exp_add]
    ring
  apply hnum.trans
  change x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * S) ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_left hscale.2 (by positivity)).trans_eq (mul_one _)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qcx (N : ℕ) :
    ∀ n : ℕ, (N : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro n he
  have hh : (2 : ℝ) * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
  have hn : 2 * N + 1 = 2 * n := by exact_mod_cast hh
  omega
lemma Qcv (N : ℕ) :
    ⌊(N : ℝ) + 1 / 2⌋₊ = N := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith
lemma Qcw {x : ℝ} (hx : 4 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 ∧
    (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x ∧
    Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) := by
  have hxp : 0 < x := by linarith
  have hfloor := Nat.floor_le hxp.le
  have hfloorlt := Nat.lt_floor_add_one x
  have htlow : x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 := by linarith
  have hthi : (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x := by linarith
  refine ⟨htlow, hthi, ?_⟩
  have htp : 0 < (⌊x⌋₊ : ℝ) + 1 / 2 := by positivity
  have hlogx : 2 * Real.log 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have hlogt : Real.log x - Real.log 2 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < x / 2) htlow
    rwa [Real.log_div hxp.ne' (by norm_num)] at hh
  have hlogtnonneg : 0 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) :=
    Real.log_nonneg (by linarith)
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hlogtnonneg, div_pow, Real.sq_sqrt (Real.log_nonneg (by linarith))]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  norm_num
  linarith
theorem QcP [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      ‖Qag χ x‖ ≤ 2 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hbound⟩ := Qdp
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (2 * X))] with x hx χ hχ
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨htlow, hthi, hroot⟩ := Qcw hx4
  let t := (⌊x⌋₊ : ℝ) + 1 / 2
  have htX : X ≤ t := by
    have hlarge : 2 * X ≤ x := (le_max_right _ _).trans hx
    dsimp [t]
    linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : Qag χ t = Qag χ x := by
    simp only [Qag, t, Qcv]
  have hm := hX t htX χ hχ (Qcx ⌊x⌋₊)
  rw [hsum] at hm
  have he : Real.exp (-c * Real.sqrt (Real.log t)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hc.le)
    dsimp [t] at *
    nlinarith
  exact hm.trans (mul_le_mul hthi he (Real.exp_pos _).le (by linarith))
end TPC
end OAI
namespace OAI
namespace TPC
open Complex ArithmeticFunction Finset
open scoped BigOperators Classical
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
lemma Qc9 (n : ℕ) :
    ‖Qaa 1 n - (vonMangoldt n : ℂ)‖ ≤
      (if n = 5 then Real.log 5 else 0) +
        (vonMangoldt n - if n.Prime then Real.log n else 0) := by
  by_cases hp : n.Prime
  · by_cases hn : n = 5
    · subst n
      have hz : (1 : DirichletCharacter ℂ 5) (5 : ZMod 5) = 0 := by
        rw [show (5 : ZMod 5) = 0 by decide, MulChar.map_zero]
      rw [Qaa]
      simp only [Nat.cast_ofNat]
      rw [hz, zero_mul, zero_sub, norm_neg, vonMangoldt_apply_prime hp]
      simp only [hp, ↓reduceIte, Nat.cast_ofNat, sub_self, add_zero]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))]
    · have hcop : n.Coprime 5 := hp.coprime_iff_not_dvd.mpr (by
        intro hd
        exact hn ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd))
      have hu : IsUnit (n : ZMod 5) := (ZMod.isUnit_iff_coprime n 5).mpr hcop
      have hone : (1 : DirichletCharacter ℂ 5) (n : ZMod 5) = 1 := MulChar.one_apply hu
      simp [Qaa, hone, hp, hn, vonMangoldt_apply_prime hp]
  · have hn : n ≠ 5 := by intro he; subst n; exact hp (by decide)
    by_cases hu : IsUnit (n : ZMod 5)
    · have hone : (1 : DirichletCharacter ℂ 5) (n : ZMod 5) = 1 := MulChar.one_apply hu
      simp [Qaa, hone, hp, hn, vonMangoldt_nonneg]
    · have hzero : (1 : DirichletCharacter ℂ 5) (n : ZMod 5) = 0 := MulChar.map_nonunit _ hu
      simp [Qaa, hzero, hp, hn, abs_of_nonneg vonMangoldt_nonneg]
lemma Qc8 {x : ℝ} (hx : 1 ≤ x) :
    ‖Qag 1 x - (Chebyshev.psi x : ℂ)‖ ≤
      Real.log 5 + 2 * Real.sqrt x * Real.log x := by
  have hid : Qag 1 x - (Chebyshev.psi x : ℂ) =
      ∑ n ∈ Icc 0 ⌊x⌋₊, (Qaa 1 n - (vonMangoldt n : ℂ)) := by
    rw [Qcb, Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum,
      sum_sub_distrib]
  have hfive : (∑ n ∈ Icc 0 ⌊x⌋₊, if n = 5 then Real.log 5 else 0) ≤ Real.log 5 := by
    by_cases h5 : 5 ∈ Icc 0 ⌊x⌋₊
    · simp [h5]
    · simp [h5, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
  have hrem : (∑ n ∈ Icc 0 ⌊x⌋₊,
      (vonMangoldt n - if n.Prime then Real.log n else 0)) =
      Chebyshev.psi x - Chebyshev.theta x := by
    rw [sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, sum_filter]
  rw [hid]
  calc
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊, ‖Qaa 1 n - (vonMangoldt n : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊,
        ((if n = 5 then Real.log 5 else 0) +
          (vonMangoldt n - if n.Prime then Real.log n else 0)) :=
      sum_le_sum fun n _ => Qc9 n
    _ = (∑ n ∈ Icc 0 ⌊x⌋₊, if n = 5 then Real.log 5 else 0) +
        (Chebyshev.psi x - Chebyshev.theta x) := by rw [sum_add_distrib, hrem]
    _ ≤ _ := add_le_add hfive (Chebyshev.psi_sub_theta_le hx)
lemma Qco {x : ℝ} (hx : 0 ≤ x) :
    Erdos970.ChebyshevPsi x = Chebyshev.psi x := by
  rw [Erdos970.ChebyshevPsi, Nat.floor_add_one hx, Nat.range_succ_eq_Icc_zero,
    Chebyshev.psi_eq_sum_Icc]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qcq (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hsq := Real.sq_sqrt (Real.log_nonneg hx)
  have hn : 0 ≤ c ^ 2 + Real.log x - c * Real.sqrt (Real.log x) := by
    nlinarith [sq_nonneg (Real.sqrt (Real.log x) - c / 2), sq_nonneg c]
  have he : Real.exp (c ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (c ^ 2 + Real.log x - c * Real.sqrt (Real.log x)) := by
    calc
      _ = Real.exp (c ^ 2) * Real.exp (Real.log x) *
          Real.exp (-c * Real.sqrt (Real.log x)) := by rw [Real.exp_log hxp]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he]
  exact Real.one_le_exp hn
theorem Qbg [Fact PsiBound] : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hO⟩ := Erdos970.Strong_PNT
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨c, |C| + 1, hc, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x h hx
  change ‖Erdos970.ChebyshevPsi x - x‖ ≤
    C * ‖x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))‖ at h
  rw [Qco (by linarith : 0 ≤ x), ← Real.sqrt_eq_rpow] at h
  change |Chebyshev.psi x - x| ≤ C * |x * Real.exp (-c * Real.sqrt (Real.log x))| at h
  have hp : 0 < x * Real.exp (-c * Real.sqrt (Real.log x)) :=
    mul_pos (by linarith) (Real.exp_pos _)
  rw [abs_of_pos hp] at h
  calc
    _ ≤ C * (x * Real.exp (-c * Real.sqrt (Real.log x))) := h
    _ ≤ (|C| + 1) * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    _ = _ := by ring
theorem Qc7 [Fact PsiBound] : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ‖Qag 1 x - (x : ℂ)‖ ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := Qbg
  let K := C + (Real.log 5 + 8) * Real.exp (c ^ 2)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨c, K, hc, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hb hx
  have herr := Qc8 hx
  have hp := Qbh c hx
  have hone := mul_le_mul_of_nonneg_left (Qcq c hx) hlog5
  have hcast : ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ = |Chebyshev.psi x - x| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = ‖(Qag 1 x - (Chebyshev.psi x : ℂ)) +
        ((Chebyshev.psi x : ℂ) - (x : ℂ))‖ := by congr 1; ring
    _ ≤ ‖Qag 1 x - (Chebyshev.psi x : ℂ)‖ +
        ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ := norm_add_le _ _
    _ ≤ (Real.log 5 + 2 * Real.sqrt x * Real.log x) +
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [hcast]
      exact add_le_add herr hb
    _ ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      dsimp [K]
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
lemma Qb1 (one : Bool) (x : ℝ) : 0 ≤ modFivePsi one x := by
  apply sum_nonneg
  intro n hn
  unfold Qao
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · rfl
lemma Qb0 (one : Bool) {x y : ℝ} (hxy : x ≤ y) :
    modFivePsi one x ≤ Chebyshev.psi y := by
  rw [modFivePsi, Chebyshev.psi_eq_sum_Icc]
  calc
    _ ≤ ∑ n ∈ Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      unfold Qao
      split_ifs
      · rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.floor_le_floor hxy))
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
lemma QbL (one : Bool) : 0 ≤ modFiveDensity one ∧ modFiveDensity one ≤ 1 := by
  cases one <;> norm_num [modFiveDensity]
lemma QbY (one : Bool) {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) :
    |modFivePsi one x - modFiveDensity one * x| ≤ Chebyshev.psi Y + Y := by
  have hd := QbL one
  have hm : 0 ≤ modFiveDensity one * x := mul_nonneg hd.1 hx
  calc
    _ ≤ |modFivePsi one x| + |modFiveDensity one * x| := abs_sub _ _
    _ = modFivePsi one x + modFiveDensity one * x := by
      rw [abs_of_nonneg (Qb1 one x), abs_of_nonneg hm]
    _ ≤ _ := add_le_add (Qb0 one hxy)
      ((mul_le_mul_of_nonneg_right hd.2 hx).trans_eq (one_mul x) |>.trans hxy)
theorem Qb7 (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbound : ∀ᶠ x : ℝ in atTop, ∀ one : Bool,
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))) :
    QaC := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  let Y := max 2 X
  let M := Chebyshev.psi Y + Y
  let K := M * Real.exp (c * Real.sqrt (Real.log Y))
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hM : 0 ≤ M := add_nonneg (Chebyshev.psi_nonneg _) (by dsimp [Y]; positivity)
  have hK : 0 ≤ K := mul_nonneg hM (Real.exp_pos _).le
  apply Qb8 c (max C K) hc (hC.trans (le_max_left _ _))
  intro one x hx
  by_cases hlarge : Y ≤ x
  · exact (hX x ((le_max_right _ _).trans hlarge) one).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C K)
        (by linarith)) (Real.exp_pos _).le)
  · have hxy : x ≤ Y := (lt_of_not_ge hlarge).le
    have hnorm := QbY one (by linarith) hxy
    have hroot : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log Y) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hxy)
    have hexp : Real.exp (-c * Real.sqrt (Real.log Y)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hc.le))
    have hprod : 1 ≤ Real.exp (c * Real.sqrt (Real.log Y)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      calc
        1 = Real.exp (c * Real.sqrt (Real.log Y)) *
            Real.exp (-c * Real.sqrt (Real.log Y)) := by rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    have hm : M ≤ K * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hh := mul_le_mul_of_nonneg_left hprod hM
      simpa only [mul_one, K, mul_assoc] using hh
    apply hnorm.trans (hm.trans ?_)
    calc
      K * Real.exp (-c * Real.sqrt (Real.log x)) ≤
          (K * x) * Real.exp (-c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (by linarith : 1 ≤ x) hK)
          (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C K) (by linarith)) (Real.exp_pos _).le
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
open scoped BigOperators Classical
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
lemma Qci : Fintype.card (DirichletCharacter ℂ 5) = 4 := by
  have hh := Qa4 1
  simp only [Nat.cast_one, map_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
    show 1 % 5 = 1 by decide, ↓reduceIte] at hh
  exact_mod_cast hh
lemma QaA {a b x : ℝ} (hab : a ≤ b) :
    Real.exp (-b * Real.sqrt (Real.log x)) ≤ Real.exp (-a * Real.sqrt (Real.log x)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.sqrt_nonneg _)
theorem Qcg [Fact PsiBound] [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5,
      ‖Qag χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨a, ha, hnp⟩ := QcP
  obtain ⟨b, B, hb, hB, hpr⟩ := Qc7
  refine ⟨min a b, B + 2, lt_min ha hb, by positivity, ?_⟩
  filter_upwards [hnp, hpr, eventually_ge_atTop (1 : ℝ)] with x hnp hpr hx χ
  by_cases hχ : χ = 1
  · subst χ
    rw [if_pos rfl]
    calc
      _ ≤ B * x * Real.exp (-b * Real.sqrt (Real.log x)) := hpr
      _ ≤ (B + 2) * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 2) (by linarith)
        · exact QaA (min_le_right _ _)
        · exact (Real.exp_pos _).le
        · positivity
  · rw [if_neg hχ, sub_zero]
    calc
      _ ≤ 2 * x * Real.exp (-a * Real.sqrt (Real.log x)) := hnp χ hχ
      _ ≤ (B + 2) * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by linarith : 2 ≤ B + 2) (by linarith)
        · exact QaA (min_le_left _ _)
        · exact (Real.exp_pos _).le
        · positivity
lemma Qde {x E : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ 5,
      ‖Qag χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ E) :
    |modFivePsi true x - x / 4| ≤ E := by
  have he : (4 : ℂ) * ((modFivePsi true x - x / 4 : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ 5,
        (Qag χ x - (if χ = 1 then (x : ℂ) else 0)) := by
    rw [sum_sub_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [← Qb3]
    push_cast
    ring
  have hn : 4 * |modFivePsi true x - x / 4| ≤ 4 * E := by
    calc
      _ = ‖(4 : ℂ) * ((modFivePsi true x - x / 4 : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      _ ≤ ∑ χ : DirichletCharacter ℂ 5,
          ‖Qag χ x - (if χ = 1 then (x : ℂ) else 0)‖ := by
        rw [he]
        exact norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ 5, E := sum_le_sum fun χ _ => h χ
      _ = _ := by simp [Qci]
  linarith
theorem Qct [Fact PsiBound] [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ᶠ x : ℝ in atTop, ∀ one : Bool,
      |modFivePsi one x - modFiveDensity one * x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨a, A, ha, hA, hchars⟩ := Qcg
  obtain ⟨b, B, hb, hB, hzeta⟩ := Qbg
  refine ⟨min a b, A + B, lt_min ha hb, by positivity, ?_⟩
  filter_upwards [hchars, hzeta, eventually_ge_atTop (1 : ℝ)] with x hchars hzeta hx one
  have htrue : |modFivePsi true x - (1 / 4) * x| ≤
      A * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) := by
    have hh := Qde hchars
    have he : x / 4 = (1 / 4 : ℝ) * x := by ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (QaA (min_le_left _ _))
      (by positivity))
  have hz : |Chebyshev.psi x - x| ≤
      B * x * Real.exp (-(min a b) * Real.sqrt (Real.log x)) :=
    hzeta.trans (mul_le_mul_of_nonneg_left (QaA (min_le_right _ _))
      (by positivity))
  cases one
  · have he : modFivePsi false x - (3 / 4) * x =
        (Chebyshev.psi x - x) - (modFivePsi true x - (1 / 4) * x) := by
      linear_combination QbZ x
    change |modFivePsi false x - (3 / 4) * x| ≤ _
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hz htrue).trans_eq (by ring))
  · change |modFivePsi true x - (1 / 4) * x| ≤ _
    exact htrue.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : A ≤ A + B) (by linarith))
      (Real.exp_pos _).le)
theorem Qb6 [Fact PsiBound] [Fact AtTwo] [Fact AtOne] [Fact DiskBounds] : QaC := by
  obtain ⟨c, C, hc, hC, h⟩ := Qct
  exact Qb7 c C hc hC h
end TPC
end OAI
open Erdos970
theorem OMA.solution : OMA.R_oeis_a349229_R1_H1_R1_H3_R1.H2 := by
  intro hd hz ht hp
  letI : Fact DiskBounds := ⟨hd⟩
  letI : Fact AtOne := ⟨hz⟩
  letI : Fact AtTwo := ⟨ht⟩
  letI : Fact PsiBound := ⟨hp⟩
  exact OAI.TPC.Qb6
