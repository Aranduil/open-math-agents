import OMAStatements.S_mo_488270
import Mathlib

-- Problem: About the existence of a map related to locally conformally flat manifolds equipped with a constant scalar curvature metric
-- Upstream: formal-conjectures statements/mo-488270.lean:0 (declaration OMA.S_mo_488270.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo488270

open scoped ContDiff Topology
open Filter

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev PS := MvPowerSeries (Fin 3) ℝ

/-- coordinate derivative -/
def dd (i : Fin 3) (f : E3 → ℝ) (z : E3) : ℝ := fderiv ℝ f z (EuclideanSpace.single i 1)

/-- smooth near the origin -/
def Sm (f : E3 → ℝ) : Prop := ∀ᶠ z in 𝓝 (0 : E3), ContDiffAt ℝ ∞ f z

theorem Sm.d {f : E3 → ℝ} (hf : Sm f) (i : Fin 3) : Sm (dd i f) := by
  filter_upwards [hf] with z hz
  exact (hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dd_congr {f g : E3 → ℝ} (h : f =ᶠ[𝓝 0] g) (i : Fin 3) : dd i f =ᶠ[𝓝 0] dd i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
  simp only [dd, hz]

theorem dd_comm {f : E3 → ℝ} (hf : Sm f) (i j : Fin 3) :
    dd i (dd j f) =ᶠ[𝓝 0] dd j (dd i f) := by
  filter_upwards [hf] with z hz
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs : IsSymmSndFDerivAt ℝ f z := hz.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ a b : Fin 3, dd a (dd b f) z =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) z _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

theorem Sm.iter {f : E3 → ℝ} (hf : Sm f) (i : Fin 3) (n : ℕ) : Sm ((dd i)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.d i

theorem iter_congr {f g : E3 → ℝ} (h : f =ᶠ[𝓝 0] g) (i : Fin 3) (n : ℕ) :
    (dd i)^[n] f =ᶠ[𝓝 0] (dd i)^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact dd_congr ih i

theorem dd_iter_comm {f : E3 → ℝ} (hf : Sm f) (i j : Fin 3) (n : ℕ) :
    dd i ((dd j)^[n] f) =ᶠ[𝓝 0] (dd j)^[n] (dd i f) := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (dd_comm (hf.iter j n) i j).trans (dd_congr ih j)

/-- Taylor series at the origin -/
def jet (f : E3 → ℝ) : PS := fun k =>
  ((dd 0)^[k 0] ((dd 1)^[k 1] ((dd 2)^[k 2] f))) 0 /
    ((k 0).factorial * (k 1).factorial * (k 2).factorial)

theorem coeff_jet (f : E3 → ℝ) (k : Fin 3 →₀ ℕ) : MvPowerSeries.coeff k (jet f) =
    ((dd 0)^[k 0] ((dd 1)^[k 1] ((dd 2)^[k 2] f))) 0 /
    ((k 0).factorial * (k 1).factorial * (k 2).factorial) := rfl

theorem jet_congr {f g : E3 → ℝ} (h : f =ᶠ[𝓝 0] g) : jet f = jet g := by
  ext k
  rw [coeff_jet, coeff_jet, (iter_congr (iter_congr (iter_congr h 2 _) 1 _) 0 _).eq_of_nhds]

theorem jet_zero_coeff (f : E3 → ℝ) : MvPowerSeries.constantCoeff (jet f) = f 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_jet]; simp

theorem pderiv_jet {f : E3 → ℝ} (hf : Sm f) (i : Fin 3) :
    MvPowerSeries.pderiv ℝ i (jet f) = jet (dd i f) := by
  ext k
  rw [MvPowerSeries.coeff_pderiv, coeff_jet, coeff_jet]
  have h2 := dd_iter_comm hf
  have h1 := fun i j n m => (dd_iter_comm (hf.iter 2 m) i j n)
  fin_cases i
  · have e : (dd 0)^[k 0 + 1] ((dd 1)^[k 1] ((dd 2)^[k 2] f)) =ᶠ[𝓝 0]
        (dd 0)^[k 0] ((dd 1)^[k 1] ((dd 2)^[k 2] (dd 0 f))) := by
      rw [Function.iterate_succ_apply]
      exact iter_congr ((h1 0 1 _ _).trans (iter_congr (h2 0 2 _) 1 _)) 0 _
    have := e.eq_of_nhds
    simp [Nat.factorial_succ] at this ⊢
    rw [this]; field_simp
  · have e : (dd 0)^[k 0] ((dd 1)^[k 1 + 1] ((dd 2)^[k 2] f)) =ᶠ[𝓝 0]
        (dd 0)^[k 0] ((dd 1)^[k 1] ((dd 2)^[k 2] (dd 1 f))) := by
      rw [Function.iterate_succ_apply]
      exact iter_congr (iter_congr (h2 1 2 _) 1 _) 0 _
    have := e.eq_of_nhds
    simp [Nat.factorial_succ] at this ⊢
    rw [this]; field_simp
  · simp [Nat.factorial_succ]
    field_simp

theorem coeff_step {F G : PS} {k : Fin 3 →₀ ℕ} {i : Fin 3} (hk : k i ≠ 0)
    (h : MvPowerSeries.coeff (k - Finsupp.single i 1) (MvPowerSeries.pderiv ℝ i F) =
      MvPowerSeries.coeff (k - Finsupp.single i 1) (MvPowerSeries.pderiv ℝ i G)) :
    MvPowerSeries.coeff k F = MvPowerSeries.coeff k G := by
  have e : k - Finsupp.single i 1 + Finsupp.single i 1 = k :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk))
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, e] at h
  exact mul_right_cancel₀ (by positivity) h

theorem degree_step {k : Fin 3 →₀ ℕ} {i : Fin 3} {n : ℕ} (hk : k i ≠ 0) (hn : k.degree = n + 1) :
    (k - Finsupp.single i 1).degree = n := by
  have e : k - Finsupp.single i 1 + Finsupp.single i 1 = k :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk))
  have := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single] at this
  omega

theorem exists_ne {k : Fin 3 →₀ ℕ} {n : ℕ} (hn : k.degree = n + 1) : ∃ i, k i ≠ 0 := by
  by_contra h
  push Not at h
  have : k = 0 := Finsupp.ext h
  simp [this] at hn

theorem Sm.add {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) : Sm (fun z => f z + g z) := by
  filter_upwards [hf, hg] with z h1 h2 using h1.add h2

theorem Sm.mul {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) : Sm (fun z => f z * g z) := by
  filter_upwards [hf, hg] with z h1 h2 using h1.mul h2

theorem dd_add {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) :
    dd i (fun z => f z + g z) =ᶠ[𝓝 0] fun z => dd i f z + dd i g z := by
  filter_upwards [hf, hg] with z h1 h2
  simp only [dd]
  rw [fderiv_fun_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
  rfl

theorem dd_mul {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) :
    dd i (fun z => f z * g z) =ᶠ[𝓝 0] fun z => f z * dd i g z + dd i f z * g z := by
  filter_upwards [hf, hg] with z h1 h2
  simp only [dd]
  rw [fderiv_fun_mul (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
  simp [mul_comm]

theorem jet_add {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) :
    jet (fun z => f z + g z) = jet f + jet g := by
  suffices H : ∀ n, ∀ f g : E3 → ℝ, Sm f → Sm g → ∀ k : Fin 3 →₀ ℕ, k.degree = n →
      MvPowerSeries.coeff k (jet (fun z => f z + g z)) = MvPowerSeries.coeff k (jet f + jet g) from
    MvPowerSeries.ext fun k => H _ f g hf hg k rfl
  intro n
  induction n with
  | zero =>
    intro f g _ _ k hk
    rw [(Finsupp.degree_eq_zero_iff k).1 hk]
    simp [jet_zero_coeff]
  | succ n ih =>
    intro f g hf hg k hk
    obtain ⟨i, hi⟩ := exists_ne hk
    refine coeff_step hi ?_
    rw [pderiv_jet (hf.add hg), jet_congr (dd_add hf hg i), ih _ _ (hf.d i) (hg.d i) _ (degree_step hi hk),
      map_add (MvPowerSeries.pderiv ℝ i), pderiv_jet hf, pderiv_jet hg]

theorem jet_mul {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) :
    jet (fun z => f z * g z) = jet f * jet g := by
  suffices H : ∀ n, ∀ f g : E3 → ℝ, Sm f → Sm g → ∀ k : Fin 3 →₀ ℕ, k.degree = n →
      MvPowerSeries.coeff k (jet (fun z => f z * g z)) = MvPowerSeries.coeff k (jet f * jet g) from
    MvPowerSeries.ext fun k => H _ f g hf hg k rfl
  intro n
  induction n with
  | zero =>
    intro f g _ _ k hk
    rw [(Finsupp.degree_eq_zero_iff k).1 hk]
    simp [jet_zero_coeff]
  | succ n ih =>
    intro f g hf hg k hk
    obtain ⟨i, hi⟩ := exists_ne hk
    refine coeff_step hi ?_
    rw [pderiv_jet (hf.mul hg), jet_congr (dd_mul hf hg i),
      jet_add (hf.mul (hg.d i)) ((hf.d i).mul hg), map_add (MvPowerSeries.coeff _),
      ih _ _ hf (hg.d i) _ (degree_step hi hk), ih _ _ (hf.d i) hg _ (degree_step hi hk),
      Derivation.leibniz, pderiv_jet hf, pderiv_jet hg]
    simp [smul_eq_mul, mul_comm]

theorem jet_const (c : ℝ) : jet (fun _ => c) = MvPowerSeries.C c := by
  have hs : Sm (fun _ : E3 => c) := Eventually.of_forall fun _ => contDiffAt_const
  have h0 : ∀ i, dd i (fun _ : E3 => c) = fun _ => 0 := by intro i; funext z; simp [dd]
  have hz : jet (fun _ : E3 => (0 : ℝ)) = 0 := by
    have hs0 : Sm (fun _ : E3 => (0 : ℝ)) := Eventually.of_forall fun _ => contDiffAt_const
    have := jet_add hs0 hs0
    simpa using this
  ext k
  rcases Nat.eq_zero_or_pos k.degree with hk | hk
  · rw [(Finsupp.degree_eq_zero_iff k).1 hk]; simp [jet_zero_coeff]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨i, hi⟩ := exists_ne hn
    refine coeff_step hi ?_
    rw [pderiv_jet hs, h0, hz, MvPowerSeries.pderiv_C]

theorem jet_coord (j : Fin 3) : jet (fun z => z j) = MvPowerSeries.X j := by
  have hs : Sm (fun z : E3 => z j) := Eventually.of_forall fun z =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have h0 : ∀ i, dd i (fun z : E3 => z j) = fun _ => if j = i then 1 else 0 := by
    intro i; funext z
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j : E3 → ℝ) z _ = _
    rw [ContinuousLinearMap.fderiv]
    simp
  ext k
  rcases Nat.eq_zero_or_pos k.degree with hk | hk
  · rw [(Finsupp.degree_eq_zero_iff k).1 hk]; simp [jet_zero_coeff]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨i, hi⟩ := exists_ne hn
    refine coeff_step hi ?_
    rw [pderiv_jet hs, h0, jet_const, MvPowerSeries.pderiv_X]
    by_cases h : j = i <;> simp [h]

end

end Mo488270

namespace Mo488270

open MvPowerSeries

noncomputable section

/-- coefficient of a power series, as a function of three exponents -/
def cf (F : PS) (a b c : ℕ) : ℝ := coeff (Finsupp.equivFunOnFinite.symm ![a, b, c]) F

def lap (F : PS) : PS := ∑ i, pderiv ℝ i (pderiv ℝ i F)

theorem ix_add (a b c : ℕ) (i : Fin 3) : (Finsupp.equivFunOnFinite.symm ![a, b, c] : Fin 3 →₀ ℕ) + Finsupp.single i 1 =
    Finsupp.equivFunOnFinite.symm ![a + if i = 0 then 1 else 0, b + if i = 1 then 1 else 0, c + if i = 2 then 1 else 0] := by
  ext j
  fin_cases i <;> fin_cases j <;> simp

theorem cf_pderiv (F : PS) (a b c : ℕ) :
    cf (pderiv ℝ 0 F) a b c = cf F (a + 1) b c * (a + 1) ∧
    cf (pderiv ℝ 1 F) a b c = cf F a (b + 1) c * (b + 1) ∧
    cf (pderiv ℝ 2 F) a b c = cf F a b (c + 1) * (c + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cf, coeff_pderiv, ix_add] <;> simp

theorem cf_lap (F : PS) (a b c : ℕ) : cf (lap F) a b c =
    (a + 2) * (a + 1) * cf F (a + 2) b c + (b + 2) * (b + 1) * cf F a (b + 2) c +
      (c + 2) * (c + 1) * cf F a b (c + 2) := by
  have h : cf (lap F) a b c = cf (pderiv ℝ 0 (pderiv ℝ 0 F)) a b c + cf (pderiv ℝ 1 (pderiv ℝ 1 F)) a b c +
      cf (pderiv ℝ 2 (pderiv ℝ 2 F)) a b c := by
    simp only [cf, lap, Fin.sum_univ_three, map_add]
  rw [h, (cf_pderiv _ a b c).1, (cf_pderiv _ _ b c).1, (cf_pderiv _ a b c).2.1, (cf_pderiv _ a _ c).2.1,
    (cf_pderiv _ a b c).2.2, (cf_pderiv _ a b _).2.2]
  push_cast
  ring

theorem cf_ext {F G : PS} (h : ∀ a b c, cf F a b c = cf G a b c) : F = G := by
  ext k
  have := h (k 0) (k 1) (k 2)
  have e : (Finsupp.equivFunOnFinite.symm ![k 0, k 1, k 2] : Fin 3 →₀ ℕ) = k := by
    ext j; fin_cases j <;> simp
  simpa only [cf, e] using this

/-- multiplication by a monomial shifts the coefficients -/
theorem cf_monomial_mul (i j k : ℕ) (v : ℝ) (F : PS) (a b c : ℕ) :
    cf (monomial (Finsupp.equivFunOnFinite.symm ![i, j, k]) v * F) a b c =
      v * if i ≤ a ∧ j ≤ b ∧ k ≤ c then cf F (a - i) (b - j) (c - k) else 0 := by
  classical
  have hle : (Finsupp.equivFunOnFinite.symm ![i, j, k] : Fin 3 →₀ ℕ) ≤ Finsupp.equivFunOnFinite.symm ![a, b, c] ↔
      i ≤ a ∧ j ≤ b ∧ k ≤ c := by
    rw [Finsupp.le_def]; simp [Fin.forall_fin_succ]
  have hsub : (Finsupp.equivFunOnFinite.symm ![a, b, c] : Fin 3 →₀ ℕ) - Finsupp.equivFunOnFinite.symm ![i, j, k] =
      Finsupp.equivFunOnFinite.symm ![a - i, b - j, c - k] := by
    ext t; fin_cases t <;> simp
  rw [cf, coeff_monomial_mul]
  simp only [hle, hsub, cf]
  split_ifs <;> simp

end

end Mo488270

namespace Mo488270

/-- coefficient of `x^i y^j z^k * F` -/
def sh (i j k : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  if i ≤ a ∧ j ≤ b ∧ k ≤ c then F (a - i) (b - j) (c - k) else 0

/-- coefficient of `F₀ P_x + F₁ P_y + F₂ P_z` -/
def gr (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  (5) * sh 0 1 9 F₀ a b c + (-30) * sh 0 3 7 F₀ a b c + (63) * sh 0 5 5 F₀ a b c + (-30) * sh 0 7 3 F₀ a b c + (5) * sh 0 9 1 F₀ a b c + (-90) * sh 2 1 7 F₀ a b c + (-90) * sh 2 7 1 F₀ a b c + (315) * sh 4 1 5 F₀ a b c + (315) * sh 4 5 1 F₀ a b c + (-210) * sh 6 1 3 F₀ a b c + (-210) * sh 6 3 1 F₀ a b c + (45) * sh 8 1 1 F₀ a b c +
  (5) * sh 1 0 9 F₁ a b c + (-90) * sh 1 2 7 F₁ a b c + (315) * sh 1 4 5 F₁ a b c + (-210) * sh 1 6 3 F₁ a b c + (45) * sh 1 8 1 F₁ a b c + (-30) * sh 3 0 7 F₁ a b c + (-210) * sh 3 6 1 F₁ a b c + (63) * sh 5 0 5 F₁ a b c + (315) * sh 5 4 1 F₁ a b c + (-30) * sh 7 0 3 F₁ a b c + (-90) * sh 7 2 1 F₁ a b c + (5) * sh 9 0 1 F₁ a b c +
  (45) * sh 1 1 8 F₂ a b c + (-210) * sh 1 3 6 F₂ a b c + (315) * sh 1 5 4 F₂ a b c + (-90) * sh 1 7 2 F₂ a b c + (5) * sh 1 9 0 F₂ a b c + (-210) * sh 3 1 6 F₂ a b c + (-30) * sh 3 7 0 F₂ a b c + (315) * sh 5 1 4 F₂ a b c + (63) * sh 5 5 0 F₂ a b c + (-90) * sh 7 1 2 F₂ a b c + (-30) * sh 7 3 0 F₂ a b c + (5) * sh 9 1 0 F₂ a b c

/-- coefficient of the Laplacian -/
def lp (H : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  (a + 2) * (a + 1) * H (a + 2) b c + (b + 2) * (b + 1) * H a (b + 2) c + (c + 2) * (c + 1) * H a b (c + 2)

set_option maxHeartbeats 4000000 in
theorem ker3_001 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 11 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 1 2 = 0 ∧ F₀ 0 3 0 = 0 ∧ F₀ 2 1 0 = 0 ∧ F₁ 1 0 2 = 0 ∧ F₁ 1 2 0 = 0 ∧ F₁ 3 0 0 = 0 ∧ F₂ 1 1 1 = 0 := by
  have e0 := h 0 0 11 rfl
  have e1 := h 0 2 9 rfl
  have e2 := h 0 10 1 rfl
  have e3 := h 2 0 9 rfl
  have e4 := h 2 4 5 rfl
  have e5 := h 4 2 5 rfl
  have e6 := h 10 0 1 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6
  norm_num at e0 e1 e2 e3 e4 e5 e6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker3_111 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 11 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 1 0 2 = 0 ∧ F₀ 1 2 0 = 0 ∧ F₀ 3 0 0 = 0 ∧ F₁ 0 1 2 = 0 ∧ F₁ 0 3 0 = 0 ∧ F₁ 2 1 0 = 0 ∧ F₂ 0 0 3 = 0 ∧ F₂ 0 2 1 = 0 ∧ F₂ 2 0 1 = 0 := by
  have e0 := h 1 1 9 rfl
  have e1 := h 1 3 7 rfl
  have e2 := h 1 5 5 rfl
  have e3 := h 1 7 3 rfl
  have e4 := h 3 1 7 rfl
  have e5 := h 3 3 5 rfl
  have e6 := h 3 5 3 rfl
  have e7 := h 3 7 1 rfl
  have e8 := h 5 1 5 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker4_000 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 12 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 1 3 = 0 ∧ F₀ 0 3 1 = 0 ∧ F₀ 2 1 1 = 0 ∧ F₁ 1 0 3 = 0 ∧ F₁ 1 2 1 = 0 ∧ F₁ 3 0 1 = 0 ∧ F₂ 1 1 2 = 0 ∧ F₂ 1 3 0 = 0 ∧ F₂ 3 1 0 = 0 := by
  have e0 := h 0 0 12 rfl
  have e1 := h 0 2 10 rfl
  have e2 := h 0 10 2 rfl
  have e3 := h 0 12 0 rfl
  have e4 := h 2 0 10 rfl
  have e5 := h 2 10 0 rfl
  have e6 := h 10 0 2 rfl
  have e7 := h 10 2 0 rfl
  have e8 := h 12 0 0 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker4_011 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 12 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 0 4 = 0 ∧ F₀ 0 2 2 = 0 ∧ F₀ 0 4 0 = 0 ∧ F₀ 2 0 2 = 0 ∧ F₀ 2 2 0 = 0 ∧ F₀ 4 0 0 = 0 ∧ F₁ 1 1 2 = 0 ∧ F₁ 1 3 0 = 0 ∧ F₁ 3 1 0 = 0 ∧ F₂ 1 0 3 = 0 ∧ F₂ 1 2 1 = 0 ∧ F₂ 3 0 1 = 0 := by
  have e0 := h 0 1 11 rfl
  have e1 := h 0 3 9 rfl
  have e2 := h 0 5 7 rfl
  have e3 := h 0 11 1 rfl
  have e4 := h 2 1 9 rfl
  have e5 := h 2 3 7 rfl
  have e6 := h 2 5 5 rfl
  have e7 := h 2 7 3 rfl
  have e8 := h 4 1 7 rfl
  have e9 := h 4 3 5 rfl
  have e10 := h 4 5 3 rfl
  have e11 := h 10 1 1 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker5_001 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 13 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 1 4 = 0 ∧ F₀ 0 3 2 = 0 ∧ F₀ 0 5 0 = 0 ∧ F₀ 2 1 2 = 0 ∧ F₀ 2 3 0 = 0 ∧ F₀ 4 1 0 = 0 ∧ F₁ 1 0 4 = 0 ∧ F₁ 1 2 2 = 0 ∧ F₁ 1 4 0 = 0 ∧ F₁ 3 0 2 = 0 ∧ F₁ 3 2 0 = 0 ∧ F₁ 5 0 0 = 0 ∧ F₂ 1 1 3 = 0 ∧ F₂ 1 3 1 = 0 ∧ F₂ 3 1 1 = 0 := by
  have e0 := h 0 0 13 rfl
  have e1 := h 0 2 11 rfl
  have e2 := h 0 4 9 rfl
  have e3 := h 0 10 3 rfl
  have e4 := h 0 12 1 rfl
  have e5 := h 2 0 11 rfl
  have e6 := h 2 6 5 rfl
  have e7 := h 2 10 1 rfl
  have e8 := h 4 0 9 rfl
  have e9 := h 4 6 3 rfl
  have e10 := h 6 2 5 rfl
  have e11 := h 6 4 3 rfl
  have e12 := h 10 0 3 rfl
  have e13 := h 10 2 1 rfl
  have e14 := h 12 0 1 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker5_111 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 13 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 1 0 4 = 0 ∧ F₀ 1 2 2 = 0 ∧ F₀ 1 4 0 = 0 ∧ F₀ 3 0 2 = 0 ∧ F₀ 3 2 0 = 0 ∧ F₀ 5 0 0 = 0 ∧ F₁ 0 1 4 = 0 ∧ F₁ 0 3 2 = 0 ∧ F₁ 0 5 0 = 0 ∧ F₁ 2 1 2 = 0 ∧ F₁ 2 3 0 = 0 ∧ F₁ 4 1 0 = 0 ∧ F₂ 0 0 5 = 0 ∧ F₂ 0 2 3 = 0 ∧ F₂ 0 4 1 = 0 ∧ F₂ 2 0 3 = 0 ∧ F₂ 2 2 1 = 0 ∧ F₂ 4 0 1 = 0 := by
  have e0 := h 1 1 11 rfl
  have e1 := h 1 3 9 rfl
  have e2 := h 1 5 7 rfl
  have e3 := h 1 7 5 rfl
  have e4 := h 1 9 3 rfl
  have e5 := h 1 11 1 rfl
  have e6 := h 3 1 9 rfl
  have e7 := h 3 3 7 rfl
  have e8 := h 3 5 5 rfl
  have e9 := h 3 7 3 rfl
  have e10 := h 3 9 1 rfl
  have e11 := h 5 1 7 rfl
  have e12 := h 5 3 5 rfl
  have e13 := h 5 5 3 rfl
  have e14 := h 5 7 1 rfl
  have e15 := h 7 1 5 rfl
  have e16 := h 7 3 3 rfl
  have e17 := h 11 1 1 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker6_000 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 14 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 1 5 = 0 ∧ F₀ 0 3 3 = 0 ∧ F₀ 0 5 1 = 0 ∧ F₀ 2 1 3 = 0 ∧ F₀ 2 3 1 = 0 ∧ F₀ 4 1 1 = 0 ∧ F₁ 1 0 5 = 0 ∧ F₁ 1 2 3 = 0 ∧ F₁ 1 4 1 = 0 ∧ F₁ 3 0 3 = 0 ∧ F₁ 3 2 1 = 0 ∧ F₁ 5 0 1 = 0 ∧ F₂ 1 1 4 = 0 ∧ F₂ 1 3 2 = 0 ∧ F₂ 1 5 0 = 0 ∧ F₂ 3 1 2 = 0 ∧ F₂ 3 3 0 = 0 ∧ F₂ 5 1 0 = 0 := by
  have e0 := h 0 0 14 rfl
  have e1 := h 0 2 12 rfl
  have e2 := h 0 4 10 rfl
  have e3 := h 0 10 4 rfl
  have e4 := h 0 12 2 rfl
  have e5 := h 0 14 0 rfl
  have e6 := h 2 0 12 rfl
  have e7 := h 2 2 10 rfl
  have e8 := h 2 10 2 rfl
  have e9 := h 2 12 0 rfl
  have e10 := h 4 0 10 rfl
  have e11 := h 4 10 0 rfl
  have e12 := h 10 0 4 rfl
  have e13 := h 10 2 2 rfl
  have e14 := h 10 4 0 rfl
  have e15 := h 12 0 2 rfl
  have e16 := h 12 2 0 rfl
  have e17 := h 14 0 0 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 4000000 in
theorem ker6_011 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 14 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 0 6 = 0 ∧ F₀ 0 2 4 = 0 ∧ F₀ 0 4 2 = 0 ∧ F₀ 0 6 0 = 0 ∧ F₀ 2 0 4 = 0 ∧ F₀ 2 2 2 = 0 ∧ F₀ 2 4 0 = 0 ∧ F₀ 4 0 2 = 0 ∧ F₀ 4 2 0 = 0 ∧ F₀ 6 0 0 = 0 ∧ F₁ 1 1 4 = 0 ∧ F₁ 1 3 2 = 0 ∧ F₁ 1 5 0 = 0 ∧ F₁ 3 1 2 = 0 ∧ F₁ 3 3 0 = 0 ∧ F₁ 5 1 0 = 0 ∧ F₂ 1 0 5 = 0 ∧ F₂ 1 2 3 = 0 ∧ F₂ 1 4 1 = 0 ∧ F₂ 3 0 3 = 0 ∧ F₂ 3 2 1 = 0 ∧ F₂ 5 0 1 = 0 := by
  have e0 := h 0 1 13 rfl
  have e1 := h 0 3 11 rfl
  have e2 := h 0 5 9 rfl
  have e3 := h 0 7 7 rfl
  have e4 := h 0 11 3 rfl
  have e5 := h 0 13 1 rfl
  have e6 := h 2 1 11 rfl
  have e7 := h 2 3 9 rfl
  have e8 := h 2 5 7 rfl
  have e9 := h 2 7 5 rfl
  have e10 := h 2 9 3 rfl
  have e11 := h 2 11 1 rfl
  have e12 := h 4 1 9 rfl
  have e13 := h 4 3 7 rfl
  have e14 := h 4 7 3 rfl
  have e15 := h 4 9 1 rfl
  have e16 := h 6 1 7 rfl
  have e17 := h 6 3 5 rfl
  have e18 := h 6 5 3 rfl
  have e19 := h 10 1 3 rfl
  have e20 := h 10 3 1 rfl
  have e21 := h 12 1 1 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Mo488270

namespace Mo488270

/-- the functional `nu` on degree 22 -/
def nu (H : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (683347227309462051) * H 0 0 22 +
  (4337387469892575) * H 0 2 20 +
  (1680378439578111) * H 0 4 18 +
  (47200075431075) * H 0 6 16 +
  (-134263629598245) * H 0 8 14 +
  (-68286014519625) * H 0 10 12 +
  (-68286014519625) * H 0 12 10 +
  (-134263629598245) * H 0 14 8 +
  (47200075431075) * H 0 16 6 +
  (1680378439578111) * H 0 18 4 +
  (4337387469892575) * H 0 20 2 +
  (683347227309462051) * H 0 22 0 +
  (4337387469892575) * H 2 0 20 +
  (15274650022569) * H 2 2 18 +
  (3325816876095) * H 2 4 16 +
  (5807784187065) * H 2 6 14 +
  (3548273246175) * H 2 8 12 +
  (2106127571625) * H 2 10 10 +
  (3548273246175) * H 2 12 8 +
  (5807784187065) * H 2 14 6 +
  (3325816876095) * H 2 16 4 +
  (15274650022569) * H 2 18 2 +
  (4337387469892575) * H 2 20 0 +
  (1680378439578111) * H 4 0 18 +
  (3325816876095) * H 4 2 16 +
  (1954338975099) * H 4 4 14 +
  (668899883475) * H 4 6 12 +
  (684700129575) * H 4 8 10 +
  (684700129575) * H 4 10 8 +
  (668899883475) * H 4 12 6 +
  (1954338975099) * H 4 14 4 +
  (3325816876095) * H 4 16 2 +
  (1680378439578111) * H 4 18 0 +
  (47200075431075) * H 6 0 16 +
  (5807784187065) * H 6 2 14 +
  (668899883475) * H 6 4 12 +
  (370450517625) * H 6 6 10 +
  (90853346675) * H 6 8 8 +
  (370450517625) * H 6 10 6 +
  (668899883475) * H 6 12 4 +
  (5807784187065) * H 6 14 2 +
  (47200075431075) * H 6 16 0 +
  (-134263629598245) * H 8 0 14 +
  (3548273246175) * H 8 2 12 +
  (684700129575) * H 8 4 10 +
  (90853346675) * H 8 6 8 +
  (90853346675) * H 8 8 6 +
  (684700129575) * H 8 10 4 +
  (3548273246175) * H 8 12 2 +
  (-134263629598245) * H 8 14 0 +
  (-68286014519625) * H 10 0 12 +
  (2106127571625) * H 10 2 10 +
  (684700129575) * H 10 4 8 +
  (370450517625) * H 10 6 6 +
  (684700129575) * H 10 8 4 +
  (2106127571625) * H 10 10 2 +
  (-68286014519625) * H 10 12 0 +
  (-68286014519625) * H 12 0 10 +
  (3548273246175) * H 12 2 8 +
  (668899883475) * H 12 4 6 +
  (668899883475) * H 12 6 4 +
  (3548273246175) * H 12 8 2 +
  (-68286014519625) * H 12 10 0 +
  (-134263629598245) * H 14 0 8 +
  (5807784187065) * H 14 2 6 +
  (1954338975099) * H 14 4 4 +
  (5807784187065) * H 14 6 2 +
  (-134263629598245) * H 14 8 0 +
  (47200075431075) * H 16 0 6 +
  (3325816876095) * H 16 2 4 +
  (3325816876095) * H 16 4 2 +
  (47200075431075) * H 16 6 0 +
  (1680378439578111) * H 18 0 4 +
  (15274650022569) * H 18 2 2 +
  (1680378439578111) * H 18 4 0 +
  (4337387469892575) * H 20 0 2 +
  (4337387469892575) * H 20 2 0 +
  (683347227309462051) * H 22 0 0

set_option maxHeartbeats 4000000 in
theorem nu_lp_gr (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ) : nu (lp (gr F₀ F₁ F₂)) = 0 := by
  simp only [nu, lp, gr, sh]
  norm_num
  ring

/-- coefficient of `P` -/
def cP (a b c : ℕ) : ℝ :=
  (if a = 1 ∧ b = 1 ∧ c = 9 then (5) else 0) + (if a = 1 ∧ b = 3 ∧ c = 7 then (-30) else 0) + (if a = 1 ∧ b = 5 ∧ c = 5 then (63) else 0) + (if a = 1 ∧ b = 7 ∧ c = 3 then (-30) else 0) + (if a = 1 ∧ b = 9 ∧ c = 1 then (5) else 0) + (if a = 3 ∧ b = 1 ∧ c = 7 then (-30) else 0) + (if a = 3 ∧ b = 7 ∧ c = 1 then (-30) else 0) + (if a = 5 ∧ b = 1 ∧ c = 5 then (63) else 0) + (if a = 5 ∧ b = 5 ∧ c = 1 then (63) else 0) + (if a = 7 ∧ b = 1 ∧ c = 3 then (-30) else 0) + (if a = 7 ∧ b = 3 ∧ c = 1 then (-30) else 0) + (if a = 9 ∧ b = 1 ∧ c = 1 then (5) else 0)

set_option maxHeartbeats 4000000 in
theorem b_zero (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ) (p q r t : ℝ)
    (h : ∀ a b c, a + b + c = 13 → lp (gr F₀ F₁ F₂) a b c =
      (p ^ 2 + t) * sh 2 0 0 cP a b c + (q ^ 2 + t) * sh 0 2 0 cP a b c + (r ^ 2 + t) * sh 0 0 2 cP a b c +
        2 * p * q * sh 1 1 0 cP a b c + 2 * p * r * sh 1 0 1 cP a b c + 2 * q * r * sh 0 1 1 cP a b c) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have g0 : p * q = 0 := by
    have e0 := h 0 0 13 rfl
    have e2 := h 0 2 11 rfl
    have e4 := h 0 4 9 rfl
    have e6 := h 0 6 7 rfl
    have e8 := h 0 8 5 rfl
    have e27 := h 2 0 11 rfl
    have e29 := h 2 2 9 rfl
    have e31 := h 2 4 7 rfl
    have e33 := h 2 6 5 rfl
    have e35 := h 2 8 3 rfl
    have e37 := h 2 10 1 rfl
    have e50 := h 4 0 9 rfl
    have e52 := h 4 2 7 rfl
    have e54 := h 4 4 5 rfl
    have e56 := h 4 6 3 rfl
    have e69 := h 6 0 7 rfl
    simp only [lp, gr, sh, cP] at e0 e2 e4 e6 e8 e27 e29 e31 e33 e35 e37 e50 e52 e54 e56 e69
    norm_num at e0 e2 e4 e6 e8 e27 e29 e31 e33 e35 e37 e50 e52 e54 e56 e69
    linear_combination (-537069/17600) * e0 + (1921989/149600) * e2 + (148833/37400) * e4 + (54017/59840) * e6 + (32041/179520) * e8 + (5543/1760) * e27 + (-833/8800) * e29 + (1/1600) * e31 + (-13/1680) * e33 + (-487/52800) * e35 + (27/8800) * e37 + (2991/3520) * e50 + (-1/160) * e52 + (-9/24640) * e54 + (1/24640) * e56 + (3/32) * e69
  have g1 : p * r = 0 := by
    have e1 := h 0 1 12 rfl
    have e3 := h 0 3 10 rfl
    have e5 := h 0 5 8 rfl
    have e7 := h 0 7 6 rfl
    have e9 := h 0 9 4 rfl
    have e28 := h 2 1 10 rfl
    have e30 := h 2 3 8 rfl
    have e32 := h 2 5 6 rfl
    have e34 := h 2 7 4 rfl
    have e36 := h 2 9 2 rfl
    have e38 := h 2 11 0 rfl
    have e51 := h 4 1 8 rfl
    have e53 := h 4 3 6 rfl
    have e55 := h 4 5 4 rfl
    have e57 := h 4 7 2 rfl
    have e70 := h 6 1 6 rfl
    simp only [lp, gr, sh, cP] at e1 e3 e5 e7 e9 e28 e30 e32 e34 e36 e38 e51 e53 e55 e57 e70
    norm_num at e1 e3 e5 e7 e9 e28 e30 e32 e34 e36 e38 e51 e53 e55 e57 e70
    linear_combination (-13403019/118400) * e1 + (-16490507157/436422400) * e3 + (-2452293863/261853440) * e5 + (-86089051/87284480) * e7 + (-267867/87284480) * e9 + (-85483/236800) * e28 + (21733/236800) * e30 + (56177/497280) * e32 + (180049/710400) * e34 + (123107/236800) * e36 + (24741/11840) * e38 + (-587/4440) * e51 + (1769/23680) * e53 + (351/5920) * e55 + (143/4440) * e57 + (-15/896) * e70
  have g2 : q * r = 0 := by
    have e14 := h 1 0 12 rfl
    have e16 := h 1 2 10 rfl
    have e18 := h 1 4 8 rfl
    have e20 := h 1 6 6 rfl
    have e22 := h 1 8 4 rfl
    have e24 := h 1 10 2 rfl
    have e26 := h 1 12 0 rfl
    have e39 := h 3 0 10 rfl
    have e41 := h 3 2 8 rfl
    have e43 := h 3 4 6 rfl
    have e45 := h 3 6 4 rfl
    have e47 := h 3 8 2 rfl
    have e49 := h 3 10 0 rfl
    have e60 := h 5 0 8 rfl
    have e62 := h 5 2 6 rfl
    have e64 := h 5 4 4 rfl
    simp only [lp, gr, sh, cP] at e14 e16 e18 e20 e22 e24 e26 e39 e41 e43 e45 e47 e49 e60 e62 e64
    norm_num at e14 e16 e18 e20 e22 e24 e26 e39 e41 e43 e45 e47 e49 e60 e62 e64
    linear_combination (-16427473/677840) * e14 + (1856989/6778400) * e16 + (4292663/20335200) * e18 + (2877773/28469280) * e20 + (3759713/20335200) * e22 + (140033/847300) * e24 + (-3171089/338920) * e26 + (-1542501/271136) * e39 + (-443707/4067040) * e41 + (-7859/948976) * e43 + (793/1897952) * e45 + (-96349/1355680) * e47 + (-191589/135568) * e49 + (-136895/203352) * e60 + (-1045/25419) * e62 + (-73543/1016760) * e64
  have g3 : p ^ 2 = q ^ 2 := by
    have e15 := h 1 1 11 rfl
    have e17 := h 1 3 9 rfl
    have e19 := h 1 5 7 rfl
    have e21 := h 1 7 5 rfl
    have e23 := h 1 9 3 rfl
    have e25 := h 1 11 1 rfl
    have e40 := h 3 1 9 rfl
    have e42 := h 3 3 7 rfl
    have e44 := h 3 5 5 rfl
    have e46 := h 3 7 3 rfl
    have e48 := h 3 9 1 rfl
    have e61 := h 5 1 7 rfl
    have e63 := h 5 3 5 rfl
    have e65 := h 5 5 3 rfl
    have e67 := h 5 7 1 rfl
    have e78 := h 7 1 5 rfl
    have e80 := h 7 3 3 rfl
    have e82 := h 7 5 1 rfl
    have e91 := h 9 1 3 rfl
    have e93 := h 9 3 1 rfl
    simp only [lp, gr, sh, cP] at e15 e17 e19 e21 e23 e25 e40 e42 e44 e46 e48 e61 e63 e65 e67 e78 e80 e82 e91 e93
    norm_num at e15 e17 e19 e21 e23 e25 e40 e42 e44 e46 e48 e61 e63 e65 e67 e78 e80 e82 e91 e93
    linear_combination (-17177/15960) * e15 + (-13273/175560) * e17 + (-255/1232) * e19 + (-6627/23408) * e21 + (-77227/175560) * e23 + (-17177/7980) * e25 + (-12827/25080) * e40 + (-17177/175560) * e42 + (-160361/1474704) * e44 + (-27439/210672) * e46 + (-7699/11704) * e48 + (-25103/210672) * e61 + (-45763/1474704) * e63 + (-17177/245784) * e65 + (-6299/26334) * e67 + (-1295/30096) * e78 + (-9847/150480) * e80 + (-241/2772) * e82 + (-5167/35112) * e91 + (4141/58520) * e93
  have g4 : q ^ 2 = r ^ 2 := by
    have e15 := h 1 1 11 rfl
    have e17 := h 1 3 9 rfl
    have e19 := h 1 5 7 rfl
    have e21 := h 1 7 5 rfl
    have e23 := h 1 9 3 rfl
    have e25 := h 1 11 1 rfl
    have e40 := h 3 1 9 rfl
    have e42 := h 3 3 7 rfl
    have e46 := h 3 7 3 rfl
    have e48 := h 3 9 1 rfl
    have e61 := h 5 1 7 rfl
    have e63 := h 5 3 5 rfl
    have e65 := h 5 5 3 rfl
    have e67 := h 5 7 1 rfl
    have e78 := h 7 1 5 rfl
    have e82 := h 7 5 1 rfl
    have e91 := h 9 1 3 rfl
    have e93 := h 9 3 1 rfl
    simp only [lp, gr, sh, cP] at e15 e17 e19 e21 e23 e25 e40 e42 e46 e48 e61 e63 e65 e67 e78 e82 e91 e93
    norm_num at e15 e17 e19 e21 e23 e25 e40 e42 e46 e48 e61 e63 e65 e67 e78 e82 e91 e93
    linear_combination (-17177/15960) * e15 + (-51/140) * e17 + (-81/1064) * e19 + (81/1064) * e21 + (51/140) * e23 + (17177/15960) * e25 + (-292/1995) * e40 + (-3103/95760) * e42 + (3103/95760) * e46 + (292/1995) * e48 + (-121/1008) * e61 + (-5209/134064) * e63 + (5209/134064) * e65 + (121/1008) * e67 + (-841/19152) * e78 + (841/19152) * e82 + (1739/7980) * e91 + (-1739/7980) * e93
  have hp : p ^ 2 * p ^ 2 = 0 := by rw [show p ^ 2 * p ^ 2 = p ^ 2 * q ^ 2 by rw [← g3], ← mul_pow, g0]; norm_num
  have h0 : p = 0 := by simpa using hp
  subst h0
  have h1 : q = 0 := by simpa using g3.symm
  subst h1
  exact ⟨rfl, rfl, by simpa using g4.symm⟩

end Mo488270

namespace Mo488270

open MvPowerSeries

noncomputable section

/-- the monomial `v x^i y^j z^k` -/
def mo (i j k : ℕ) (v : ℝ) : PS := monomial (Finsupp.equivFunOnFinite.symm ![i, j, k]) v

theorem cf_mo (i j k : ℕ) (v : ℝ) (a b c : ℕ) :
    cf (mo i j k v) a b c = if a = i ∧ b = j ∧ c = k then v else 0 := by
  classical
  have h : (Finsupp.equivFunOnFinite.symm ![a, b, c] : Fin 3 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![i, j, k] ↔
      a = i ∧ b = j ∧ c = k := by
    rw [Finsupp.ext_iff]; simp [Fin.forall_fin_succ]
  rw [cf, mo, coeff_monomial]; simp only [h]

theorem cf_mo_mul (i j k : ℕ) (v : ℝ) (F : PS) (a b c : ℕ) :
    cf (mo i j k v * F) a b c = v * sh i j k (cf F) a b c := cf_monomial_mul i j k v F a b c

theorem cf_add (F G : PS) (a b c : ℕ) : cf (F + G) a b c = cf F a b c + cf G a b c := by
  simp only [cf, map_add]

theorem pderiv_mo (i j k : ℕ) (v : ℝ) :
    pderiv ℝ 0 (mo i j k v) = mo (i - 1) j k (v * i) ∧ pderiv ℝ 1 (mo i j k v) = mo i (j - 1) k (v * j) ∧
      pderiv ℝ 2 (mo i j k v) = mo i j (k - 1) (v * k) := by
  refine ⟨cf_ext fun a b c => ?_, cf_ext fun a b c => ?_, cf_ext fun a b c => ?_⟩
  · rw [(cf_pderiv _ a b c).1, cf_mo, cf_mo]
    rcases i with _ | i
    · simp
    · by_cases h : a = i ∧ b = j ∧ c = k <;> simp [h]
  · rw [(cf_pderiv _ a b c).2.1, cf_mo, cf_mo]
    rcases j with _ | j
    · simp
    · by_cases h : a = i ∧ b = j ∧ c = k <;> simp [h]
  · rw [(cf_pderiv _ a b c).2.2, cf_mo, cf_mo]
    rcases k with _ | k
    · simp
    · by_cases h : a = i ∧ b = j ∧ c = k <;> simp [h]

/-- the harmonic polynomial of degree 11 -/
def PP : PS := mo 1 1 9 (5) + mo 1 3 7 (-30) + mo 1 5 5 (63) + mo 1 7 3 (-30) + mo 1 9 1 (5) + mo 3 1 7 (-30) + mo 3 7 1 (-30) + mo 5 1 5 (63) + mo 5 5 1 (63) + mo 7 1 3 (-30) + mo 7 3 1 (-30) + mo 9 1 1 (5)

theorem cf_PP (a b c : ℕ) : cf PP a b c = cP a b c := by
  simp only [PP, cP, cf_add, cf_mo]

theorem cf_grad (F₀ F₁ F₂ : PS) (a b c : ℕ) :
    cf (F₀ * pderiv ℝ 0 PP + F₁ * pderiv ℝ 1 PP + F₂ * pderiv ℝ 2 PP) a b c =
      gr (cf F₀) (cf F₁) (cf F₂) a b c := by
  rw [mul_comm F₀, mul_comm F₁, mul_comm F₂]
  simp only [PP, map_add, (pderiv_mo _ _ _ _).1, (pderiv_mo _ _ _ _).2.1, (pderiv_mo _ _ _ _).2.2, add_mul,
    cf_add, cf_mo_mul, gr]
  norm_num
  ring

theorem lap_PP : lap PP = 0 := by
  simp only [lap, PP, Fin.sum_univ_three, map_add, (pderiv_mo _ _ _ _).1, (pderiv_mo _ _ _ _).2.1, (pderiv_mo _ _ _ _).2.2]
  refine cf_ext fun a b c => ?_
  have h0 : cf 0 a b c = 0 := by simp [cf]
  have hs : ∀ i j k v, mo i j k v = (v : ℝ) • mo i j k 1 := by
    intro i j k v; refine cf_ext fun a b c => ?_
    rw [cf_mo]; simp only [cf, map_smul]; change _ = v * cf (mo i j k 1) a b c; rw [cf_mo]; simp
  have hz : ∀ i j k, cf (mo i j k 0) a b c = 0 := by intro i j k; rw [cf_mo]; simp
  rw [h0]
  norm_num [cf_add, hz]
  simp only [cf_mo]
  split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
theorem nu_sq : nu (cf (PP * PP)) = 7876723712457600 := by
  have e : ∀ a b c, cf (PP * PP) a b c = (5) * sh 1 1 9 cP a b c + (-30) * sh 1 3 7 cP a b c + (63) * sh 1 5 5 cP a b c + (-30) * sh 1 7 3 cP a b c + (5) * sh 1 9 1 cP a b c + (-30) * sh 3 1 7 cP a b c + (-30) * sh 3 7 1 cP a b c + (63) * sh 5 1 5 cP a b c + (63) * sh 5 5 1 cP a b c + (-30) * sh 7 1 3 cP a b c + (-30) * sh 7 3 1 cP a b c + (5) * sh 9 1 1 cP a b c := by
    intro a b c
    have : cf PP = cP := by funext a b c; exact cf_PP a b c
    conv_lhs => rw [show PP * PP = (mo 1 1 9 (5) + mo 1 3 7 (-30) + mo 1 5 5 (63) + mo 1 7 3 (-30) + mo 1 9 1 (5) + mo 3 1 7 (-30) + mo 3 7 1 (-30) + mo 5 1 5 (63) + mo 5 5 1 (63) + mo 7 1 3 (-30) + mo 7 3 1 (-30) + mo 9 1 1 (5)) * PP from rfl]
    simp only [add_mul, cf_add, cf_mo_mul, this]
  simp only [nu, e, sh, cP]
  norm_num

end

end Mo488270

namespace Mo488270

set_option maxHeartbeats 4000000 in
theorem ker8_000 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 16 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 1 7 = 0 ∧ F₀ 0 3 5 = 0 ∧ F₀ 0 5 3 = 0 ∧ F₀ 0 7 1 = 0 ∧ F₀ 2 1 5 = 0 ∧ F₀ 2 3 3 = 0 ∧ F₀ 2 5 1 = 0 ∧ F₀ 4 1 3 = 0 ∧ F₀ 4 3 1 = 0 ∧ F₀ 6 1 1 = 0 ∧ F₁ 1 0 7 = 0 ∧ F₁ 1 2 5 = 0 ∧ F₁ 1 4 3 = 0 ∧ F₁ 1 6 1 = 0 ∧ F₁ 3 0 5 = 0 ∧ F₁ 3 2 3 = 0 ∧ F₁ 3 4 1 = 0 ∧ F₁ 5 0 3 = 0 ∧ F₁ 5 2 1 = 0 ∧ F₁ 7 0 1 = 0 ∧ F₂ 1 1 6 = 0 ∧ F₂ 1 3 4 = 0 ∧ F₂ 1 5 2 = 0 ∧ F₂ 1 7 0 = 0 ∧ F₂ 3 1 4 = 0 ∧ F₂ 3 3 2 = 0 ∧ F₂ 3 5 0 = 0 ∧ F₂ 5 1 2 = 0 ∧ F₂ 5 3 0 = 0 ∧ F₂ 7 1 0 = 0 := by
  have e0 := h 0 0 16 rfl
  simp only [lp, gr, sh] at e0
  norm_num at e0
  have e1 := h 0 2 14 rfl
  simp only [lp, gr, sh] at e1
  norm_num at e1
  have e2 := h 0 4 12 rfl
  simp only [lp, gr, sh] at e2
  norm_num at e2
  have e3 := h 0 6 10 rfl
  simp only [lp, gr, sh] at e3
  norm_num at e3
  have e4 := h 0 10 6 rfl
  simp only [lp, gr, sh] at e4
  norm_num at e4
  have e5 := h 0 12 4 rfl
  simp only [lp, gr, sh] at e5
  norm_num at e5
  have e6 := h 0 14 2 rfl
  simp only [lp, gr, sh] at e6
  norm_num at e6
  have e7 := h 0 16 0 rfl
  simp only [lp, gr, sh] at e7
  norm_num at e7
  have e8 := h 2 0 14 rfl
  simp only [lp, gr, sh] at e8
  norm_num at e8
  have e9 := h 2 2 12 rfl
  simp only [lp, gr, sh] at e9
  norm_num at e9
  have e10 := h 2 4 10 rfl
  simp only [lp, gr, sh] at e10
  norm_num at e10
  have e11 := h 2 10 4 rfl
  simp only [lp, gr, sh] at e11
  norm_num at e11
  have e12 := h 2 12 2 rfl
  simp only [lp, gr, sh] at e12
  norm_num at e12
  have e13 := h 2 14 0 rfl
  simp only [lp, gr, sh] at e13
  norm_num at e13
  have e14 := h 4 0 12 rfl
  simp only [lp, gr, sh] at e14
  norm_num at e14
  have e15 := h 4 2 10 rfl
  simp only [lp, gr, sh] at e15
  norm_num at e15
  have e16 := h 4 10 2 rfl
  simp only [lp, gr, sh] at e16
  norm_num at e16
  have e17 := h 4 12 0 rfl
  simp only [lp, gr, sh] at e17
  norm_num at e17
  have e18 := h 6 0 10 rfl
  simp only [lp, gr, sh] at e18
  norm_num at e18
  have e19 := h 6 10 0 rfl
  simp only [lp, gr, sh] at e19
  norm_num at e19
  have e20 := h 10 0 6 rfl
  simp only [lp, gr, sh] at e20
  norm_num at e20
  have e21 := h 10 2 4 rfl
  simp only [lp, gr, sh] at e21
  norm_num at e21
  have e22 := h 10 4 2 rfl
  simp only [lp, gr, sh] at e22
  norm_num at e22
  have e23 := h 10 6 0 rfl
  simp only [lp, gr, sh] at e23
  norm_num at e23
  have e24 := h 12 0 4 rfl
  simp only [lp, gr, sh] at e24
  norm_num at e24
  have e25 := h 12 2 2 rfl
  simp only [lp, gr, sh] at e25
  norm_num at e25
  have e26 := h 12 4 0 rfl
  simp only [lp, gr, sh] at e26
  norm_num at e26
  have e27 := h 14 0 2 rfl
  simp only [lp, gr, sh] at e27
  norm_num at e27
  have e28 := h 14 2 0 rfl
  simp only [lp, gr, sh] at e28
  norm_num at e28
  have e29 := h 16 0 0 rfl
  simp only [lp, gr, sh] at e29
  norm_num at e29
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/20) * e0 + (-309/289280) * e1 + (-99/144640) * e2 + (-9/57856) * e3 + (-101/2024960) * e4 + (-1591/5062400) * e5 + (-5381/4339200) * e6 + (133/4520) * e7 + (309/289280) * e8 + (3/289280) * e10 + (101/30374400) * e11 + (1/63280) * e12 + (-859/4339200) * e13 + (99/144640) * e14 + (-3/289280) * e15 + (-101/30374400) * e16 + (631/5062400) * e17 + (9/57856) * e18 + (101/2024960) * e19 + (101/2024960) * e20 + (-101/30374400) * e21 + (101/30374400) * e22 + (-101/2024960) * e23 + (1591/5062400) * e24 + (-1/63280) * e25 + (-631/5062400) * e26 + (5381/4339200) * e27 + (859/4339200) * e28 + (-133/4520) * e29
  · linear_combination (-2905/18532) * e0 + (497297/17790720) * e1 + (30237/2965120) * e2 + (63/28928) * e3 + (21/144640) * e4 + (91853/44476800) * e5 + (3263761/266860800) * e6 + (-248731/555960) * e7 + (-331313/17790720) * e8 + (-19/185320) * e9 + (-21/144640) * e10 + (-7/723200) * e11 + (-793/3335760) * e12 + (2509279/266860800) * e13 + (-26589/2965120) * e14 + (21/144640) * e15 + (7/723200) * e16 + (35027/44476800) * e17 + (-63/28928) * e18 + (-21/144640) * e19 + (-181/144640) * e20 + (181/2169600) * e21 + (-181/2169600) * e22 + (181/144640) * e23 + (-299533/44476800) * e24 + (683/3335760) * e25 + (190253/44476800) * e26 + (-6002321/266860800) * e27 + (1030081/266860800) * e28 + (209321/555960) * e29
  · linear_combination (-248731/555960) * e0 + (3263761/266860800) * e1 + (91853/44476800) * e2 + (21/144640) * e3 + (63/28928) * e4 + (30237/2965120) * e5 + (497297/17790720) * e6 + (-2905/18532) * e7 + (2509279/266860800) * e8 + (-793/3335760) * e9 + (-7/723200) * e10 + (-21/144640) * e11 + (-19/185320) * e12 + (-331313/17790720) * e13 + (35027/44476800) * e14 + (7/723200) * e15 + (21/144640) * e16 + (-26589/2965120) * e17 + (-21/144640) * e18 + (-63/28928) * e19 + (181/144640) * e20 + (-181/2169600) * e21 + (181/2169600) * e22 + (-181/144640) * e23 + (190253/44476800) * e24 + (683/3335760) * e25 + (-299533/44476800) * e26 + (1030081/266860800) * e27 + (-6002321/266860800) * e28 + (209321/555960) * e29
  · linear_combination (133/4520) * e0 + (-5381/4339200) * e1 + (-1591/5062400) * e2 + (-101/2024960) * e3 + (-9/57856) * e4 + (-99/144640) * e5 + (-309/289280) * e6 + (1/20) * e7 + (-859/4339200) * e8 + (1/63280) * e9 + (101/30374400) * e10 + (3/289280) * e11 + (309/289280) * e13 + (631/5062400) * e14 + (-101/30374400) * e15 + (-3/289280) * e16 + (99/144640) * e17 + (101/2024960) * e18 + (9/57856) * e19 + (-101/2024960) * e20 + (101/30374400) * e21 + (-101/30374400) * e22 + (101/2024960) * e23 + (-631/5062400) * e24 + (-1/63280) * e25 + (1591/5062400) * e26 + (859/4339200) * e27 + (5381/4339200) * e28 + (-133/4520) * e29
  · linear_combination (6706323/50407040) * e0 + (31419891/443581952) * e1 + (35007099/1108954880) * e2 + (78399/10819072) * e3 + (278469/54095360) * e4 + (13377899/504070400) * e5 + (2933952143/33268646400) * e6 + (-740565559/554477440) * e7 + (-257724031/2217909760) * e8 + (57/185320) * e9 + (-147/289280) * e10 + (-1187/4339200) * e11 + (-403/555960) * e12 + (-604543/59302400) * e13 + (-7569849/221790976) * e14 + (147/289280) * e15 + (1187/4339200) * e16 + (-406377/29651200) * e17 + (-41787/10819072) * e18 + (-1187/289280) * e19 + (-607449/54095360) * e20 + (227/4339200) * e21 + (-227/4339200) * e22 + (227/289280) * e23 + (-25080429/504070400) * e24 + (229/277980) * e25 + (-391/262400) * e26 + (-1837450501/11089548800) * e27 + (-5265091/177907200) * e28 + (429552867/277238720) * e29
  · linear_combination (-1956309963/554477440) * e0 + (125994483/277238720) * e1 + (2159433/17327420) * e2 + (27669/1352384) * e3 + (27669/1352384) * e4 + (2159433/17327420) * e5 + (125994483/277238720) * e6 + (-1956309963/554477440) * e7 + (67003369/831716160) * e8 + (-113419/24462240) * e9 + (-157/397760) * e10 + (-157/397760) * e11 + (-113419/24462240) * e12 + (67003369/831716160) * e13 + (-3620213/554477440) * e14 + (-69/397760) * e15 + (-69/397760) * e16 + (-3620213/554477440) * e17 + (-32625/2704768) * e18 + (-32625/2704768) * e19 + (533/23936) * e20 + (1/10560) * e21 + (1/10560) * e22 + (533/23936) * e23 + (120898847/1663432320) * e24 + (131899/73386720) * e25 + (120898847/1663432320) * e26 + (430914163/2495148480) * e27 + (430914163/2495148480) * e28 + (22759319/15122112) * e29
  · linear_combination (-740565559/554477440) * e0 + (2933952143/33268646400) * e1 + (13377899/504070400) * e2 + (278469/54095360) * e3 + (78399/10819072) * e4 + (35007099/1108954880) * e5 + (31419891/443581952) * e6 + (6706323/50407040) * e7 + (-604543/59302400) * e8 + (-403/555960) * e9 + (-1187/4339200) * e10 + (-147/289280) * e11 + (57/185320) * e12 + (-257724031/2217909760) * e13 + (-406377/29651200) * e14 + (1187/4339200) * e15 + (147/289280) * e16 + (-7569849/221790976) * e17 + (-1187/289280) * e18 + (-41787/10819072) * e19 + (227/289280) * e20 + (-227/4339200) * e21 + (227/4339200) * e22 + (-607449/54095360) * e23 + (-391/262400) * e24 + (229/277980) * e25 + (-25080429/504070400) * e26 + (-5265091/177907200) * e27 + (-1837450501/11089548800) * e28 + (429552867/277238720) * e29
  · linear_combination (356401755/110895488) * e0 + (-254233143/5544774400) * e1 + (27141447/5544774400) * e2 + (28773/6761920) * e3 + (-28683/3380960) * e4 + (-145267079/5544774400) * e5 + (-298381727/16634323200) * e6 + (-140435501/50407040) * e7 + (-1819260133/5544774400) * e8 + (162473/81540800) * e9 + (-1479/7955200) * e10 + (3243/7955200) * e11 + (-394573/244622400) * e12 + (1893383563/16634323200) * e13 + (-542988973/5544774400) * e14 + (1931/7955200) * e15 + (-10181/23865600) * e16 + (160032861/5544774400) * e17 + (-287049/13523840) * e18 + (54503/13523840) * e19 + (-107529/13523840) * e20 + (7321/7955200) * e21 + (-6869/7955200) * e22 + (194991/13523840) * e23 + (-927819769/16634323200) * e24 + (966157/733867200) * e25 + (892746281/16634323200) * e26 + (-9068146927/49902969600) * e27 + (4704742403/49902969600) * e28 + (328084793/207929040) * e29
  · linear_combination (-140435501/50407040) * e0 + (-298381727/16634323200) * e1 + (-145267079/5544774400) * e2 + (-28683/3380960) * e3 + (28773/6761920) * e4 + (27141447/5544774400) * e5 + (-254233143/5544774400) * e6 + (356401755/110895488) * e7 + (1893383563/16634323200) * e8 + (-394573/244622400) * e9 + (3243/7955200) * e10 + (-1479/7955200) * e11 + (162473/81540800) * e12 + (-1819260133/5544774400) * e13 + (160032861/5544774400) * e14 + (-10181/23865600) * e15 + (1931/7955200) * e16 + (-542988973/5544774400) * e17 + (54503/13523840) * e18 + (-287049/13523840) * e19 + (194991/13523840) * e20 + (-6869/7955200) * e21 + (7321/7955200) * e22 + (-107529/13523840) * e23 + (892746281/16634323200) * e24 + (966157/733867200) * e25 + (-927819769/16634323200) * e26 + (4704742403/49902969600) * e27 + (-9068146927/49902969600) * e28 + (328084793/207929040) * e29
  · linear_combination (-3/23936) * e0 + (-3/23936) * e7 + (9/748) * e8 + (9/748) * e13 + (9/2176) * e14 + (9/2176) * e17 + (25/23936) * e18 + (25/23936) * e19 + (-9/23936) * e20 + (-9/23936) * e23 + (-3/23936) * e24 + (-3/23936) * e26 + (7/935) * e27 + (7/935) * e28 + (-1043/5440) * e29
  · linear_combination (1/20) * e0 + (309/289280) * e1 + (99/144640) * e2 + (9/57856) * e3 + (101/2024960) * e4 + (1591/5062400) * e5 + (5381/4339200) * e6 + (-133/4520) * e7 + (-309/289280) * e8 + (-3/289280) * e10 + (-101/30374400) * e11 + (-1/63280) * e12 + (859/4339200) * e13 + (-99/144640) * e14 + (3/289280) * e15 + (101/30374400) * e16 + (-631/5062400) * e17 + (-9/57856) * e18 + (-101/2024960) * e19 + (-101/2024960) * e20 + (101/30374400) * e21 + (-101/30374400) * e22 + (101/2024960) * e23 + (-1591/5062400) * e24 + (1/63280) * e25 + (631/5062400) * e26 + (-5381/4339200) * e27 + (-859/4339200) * e28 + (133/4520) * e29
  · linear_combination (6706323/50407040) * e0 + (-257724031/2217909760) * e1 + (-7569849/221790976) * e2 + (-41787/10819072) * e3 + (-607449/54095360) * e4 + (-25080429/504070400) * e5 + (-1837450501/11089548800) * e6 + (429552867/277238720) * e7 + (31419891/443581952) * e8 + (57/185320) * e9 + (147/289280) * e10 + (227/4339200) * e11 + (229/277980) * e12 + (-5265091/177907200) * e13 + (35007099/1108954880) * e14 + (-147/289280) * e15 + (-227/4339200) * e16 + (-391/262400) * e17 + (78399/10819072) * e18 + (227/289280) * e19 + (278469/54095360) * e20 + (-1187/4339200) * e21 + (1187/4339200) * e22 + (-1187/289280) * e23 + (13377899/504070400) * e24 + (-403/555960) * e25 + (-406377/29651200) * e26 + (2933952143/33268646400) * e27 + (-604543/59302400) * e28 + (-740565559/554477440) * e29
  · linear_combination (356401755/110895488) * e0 + (-1819260133/5544774400) * e1 + (-542988973/5544774400) * e2 + (-287049/13523840) * e3 + (-107529/13523840) * e4 + (-927819769/16634323200) * e5 + (-9068146927/49902969600) * e6 + (328084793/207929040) * e7 + (-254233143/5544774400) * e8 + (162473/81540800) * e9 + (1931/7955200) * e10 + (7321/7955200) * e11 + (966157/733867200) * e12 + (4704742403/49902969600) * e13 + (27141447/5544774400) * e14 + (-1479/7955200) * e15 + (-6869/7955200) * e16 + (892746281/16634323200) * e17 + (28773/6761920) * e18 + (194991/13523840) * e19 + (-28683/3380960) * e20 + (3243/7955200) * e21 + (-10181/23865600) * e22 + (54503/13523840) * e23 + (-145267079/5544774400) * e24 + (-394573/244622400) * e25 + (160032861/5544774400) * e26 + (-298381727/16634323200) * e27 + (1893383563/16634323200) * e28 + (-140435501/50407040) * e29
  · linear_combination (-3/23936) * e0 + (9/748) * e1 + (9/2176) * e2 + (25/23936) * e3 + (-9/23936) * e4 + (-3/23936) * e5 + (7/935) * e6 + (-1043/5440) * e7 + (7/935) * e13 + (-3/23936) * e17 + (-9/23936) * e19 + (25/23936) * e23 + (9/2176) * e26 + (9/748) * e28 + (-3/23936) * e29
  · linear_combination (-2905/18532) * e0 + (-331313/17790720) * e1 + (-26589/2965120) * e2 + (-63/28928) * e3 + (-181/144640) * e4 + (-299533/44476800) * e5 + (-6002321/266860800) * e6 + (209321/555960) * e7 + (497297/17790720) * e8 + (-19/185320) * e9 + (21/144640) * e10 + (181/2169600) * e11 + (683/3335760) * e12 + (1030081/266860800) * e13 + (30237/2965120) * e14 + (-21/144640) * e15 + (-181/2169600) * e16 + (190253/44476800) * e17 + (63/28928) * e18 + (181/144640) * e19 + (21/144640) * e20 + (-7/723200) * e21 + (7/723200) * e22 + (-21/144640) * e23 + (91853/44476800) * e24 + (-793/3335760) * e25 + (35027/44476800) * e26 + (3263761/266860800) * e27 + (2509279/266860800) * e28 + (-248731/555960) * e29
  · linear_combination (-1956309963/554477440) * e0 + (67003369/831716160) * e1 + (-3620213/554477440) * e2 + (-32625/2704768) * e3 + (533/23936) * e4 + (120898847/1663432320) * e5 + (430914163/2495148480) * e6 + (22759319/15122112) * e7 + (125994483/277238720) * e8 + (-113419/24462240) * e9 + (-69/397760) * e10 + (1/10560) * e11 + (131899/73386720) * e12 + (430914163/2495148480) * e13 + (2159433/17327420) * e14 + (-157/397760) * e15 + (1/10560) * e16 + (120898847/1663432320) * e17 + (27669/1352384) * e18 + (533/23936) * e19 + (27669/1352384) * e20 + (-157/397760) * e21 + (-69/397760) * e22 + (-32625/2704768) * e23 + (2159433/17327420) * e24 + (-113419/24462240) * e25 + (-3620213/554477440) * e26 + (125994483/277238720) * e27 + (67003369/831716160) * e28 + (-1956309963/554477440) * e29
  · linear_combination (-140435501/50407040) * e0 + (1893383563/16634323200) * e1 + (160032861/5544774400) * e2 + (54503/13523840) * e3 + (194991/13523840) * e4 + (892746281/16634323200) * e5 + (4704742403/49902969600) * e6 + (328084793/207929040) * e7 + (-298381727/16634323200) * e8 + (-394573/244622400) * e9 + (-10181/23865600) * e10 + (-6869/7955200) * e11 + (966157/733867200) * e12 + (-9068146927/49902969600) * e13 + (-145267079/5544774400) * e14 + (3243/7955200) * e15 + (7321/7955200) * e16 + (-927819769/16634323200) * e17 + (-28683/3380960) * e18 + (-107529/13523840) * e19 + (28773/6761920) * e20 + (-1479/7955200) * e21 + (1931/7955200) * e22 + (-287049/13523840) * e23 + (27141447/5544774400) * e24 + (162473/81540800) * e25 + (-542988973/5544774400) * e26 + (-254233143/5544774400) * e27 + (-1819260133/5544774400) * e28 + (356401755/110895488) * e29
  · linear_combination (-248731/555960) * e0 + (2509279/266860800) * e1 + (35027/44476800) * e2 + (-21/144640) * e3 + (181/144640) * e4 + (190253/44476800) * e5 + (1030081/266860800) * e6 + (209321/555960) * e7 + (3263761/266860800) * e8 + (-793/3335760) * e9 + (7/723200) * e10 + (-181/2169600) * e11 + (683/3335760) * e12 + (-6002321/266860800) * e13 + (91853/44476800) * e14 + (-7/723200) * e15 + (181/2169600) * e16 + (-299533/44476800) * e17 + (21/144640) * e18 + (-181/144640) * e19 + (63/28928) * e20 + (-21/144640) * e21 + (21/144640) * e22 + (-63/28928) * e23 + (30237/2965120) * e24 + (-19/185320) * e25 + (-26589/2965120) * e26 + (497297/17790720) * e27 + (-331313/17790720) * e28 + (-2905/18532) * e29
  · linear_combination (-740565559/554477440) * e0 + (-604543/59302400) * e1 + (-406377/29651200) * e2 + (-1187/289280) * e3 + (227/289280) * e4 + (-391/262400) * e5 + (-5265091/177907200) * e6 + (429552867/277238720) * e7 + (2933952143/33268646400) * e8 + (-403/555960) * e9 + (1187/4339200) * e10 + (-227/4339200) * e11 + (229/277980) * e12 + (-1837450501/11089548800) * e13 + (13377899/504070400) * e14 + (-1187/4339200) * e15 + (227/4339200) * e16 + (-25080429/504070400) * e17 + (278469/54095360) * e18 + (-607449/54095360) * e19 + (78399/10819072) * e20 + (-147/289280) * e21 + (147/289280) * e22 + (-41787/10819072) * e23 + (35007099/1108954880) * e24 + (57/185320) * e25 + (-7569849/221790976) * e26 + (31419891/443581952) * e27 + (-257724031/2217909760) * e28 + (6706323/50407040) * e29
  · linear_combination (133/4520) * e0 + (-859/4339200) * e1 + (631/5062400) * e2 + (101/2024960) * e3 + (-101/2024960) * e4 + (-631/5062400) * e5 + (859/4339200) * e6 + (-133/4520) * e7 + (-5381/4339200) * e8 + (1/63280) * e9 + (-101/30374400) * e10 + (101/30374400) * e11 + (-1/63280) * e12 + (5381/4339200) * e13 + (-1591/5062400) * e14 + (101/30374400) * e15 + (-101/30374400) * e16 + (1591/5062400) * e17 + (-101/2024960) * e18 + (101/2024960) * e19 + (-9/57856) * e20 + (3/289280) * e21 + (-3/289280) * e22 + (9/57856) * e23 + (-99/144640) * e24 + (99/144640) * e26 + (-309/289280) * e27 + (309/289280) * e28 + (1/20) * e29
  · linear_combination (-1043/5440) * e0 + (7/935) * e1 + (-3/23936) * e2 + (-9/23936) * e3 + (25/23936) * e4 + (9/2176) * e5 + (9/748) * e6 + (-3/23936) * e7 + (7/935) * e8 + (-3/23936) * e14 + (-9/23936) * e18 + (25/23936) * e20 + (9/2176) * e24 + (9/748) * e27 + (-3/23936) * e29
  · linear_combination (328084793/207929040) * e0 + (-9068146927/49902969600) * e1 + (-927819769/16634323200) * e2 + (-107529/13523840) * e3 + (-287049/13523840) * e4 + (-542988973/5544774400) * e5 + (-1819260133/5544774400) * e6 + (356401755/110895488) * e7 + (4704742403/49902969600) * e8 + (966157/733867200) * e9 + (7321/7955200) * e10 + (1931/7955200) * e11 + (162473/81540800) * e12 + (-254233143/5544774400) * e13 + (892746281/16634323200) * e14 + (-6869/7955200) * e15 + (-1479/7955200) * e16 + (27141447/5544774400) * e17 + (194991/13523840) * e18 + (28773/6761920) * e19 + (54503/13523840) * e20 + (-10181/23865600) * e21 + (3243/7955200) * e22 + (-28683/3380960) * e23 + (160032861/5544774400) * e24 + (-394573/244622400) * e25 + (-145267079/5544774400) * e26 + (1893383563/16634323200) * e27 + (-298381727/16634323200) * e28 + (-140435501/50407040) * e29
  · linear_combination (429552867/277238720) * e0 + (-1837450501/11089548800) * e1 + (-25080429/504070400) * e2 + (-607449/54095360) * e3 + (-41787/10819072) * e4 + (-7569849/221790976) * e5 + (-257724031/2217909760) * e6 + (6706323/50407040) * e7 + (-5265091/177907200) * e8 + (229/277980) * e9 + (227/4339200) * e10 + (147/289280) * e11 + (57/185320) * e12 + (31419891/443581952) * e13 + (-391/262400) * e14 + (-227/4339200) * e15 + (-147/289280) * e16 + (35007099/1108954880) * e17 + (227/289280) * e18 + (78399/10819072) * e19 + (-1187/289280) * e20 + (1187/4339200) * e21 + (-1187/4339200) * e22 + (278469/54095360) * e23 + (-406377/29651200) * e24 + (-403/555960) * e25 + (13377899/504070400) * e26 + (-604543/59302400) * e27 + (2933952143/33268646400) * e28 + (-740565559/554477440) * e29
  · linear_combination (-133/4520) * e0 + (5381/4339200) * e1 + (1591/5062400) * e2 + (101/2024960) * e3 + (9/57856) * e4 + (99/144640) * e5 + (309/289280) * e6 + (1/20) * e7 + (859/4339200) * e8 + (-1/63280) * e9 + (-101/30374400) * e10 + (-3/289280) * e11 + (-309/289280) * e13 + (-631/5062400) * e14 + (101/30374400) * e15 + (3/289280) * e16 + (-99/144640) * e17 + (-101/2024960) * e18 + (-9/57856) * e19 + (101/2024960) * e20 + (-101/30374400) * e21 + (101/30374400) * e22 + (-101/2024960) * e23 + (631/5062400) * e24 + (1/63280) * e25 + (-1591/5062400) * e26 + (-859/4339200) * e27 + (-5381/4339200) * e28 + (133/4520) * e29
  · linear_combination (328084793/207929040) * e0 + (4704742403/49902969600) * e1 + (892746281/16634323200) * e2 + (194991/13523840) * e3 + (54503/13523840) * e4 + (160032861/5544774400) * e5 + (1893383563/16634323200) * e6 + (-140435501/50407040) * e7 + (-9068146927/49902969600) * e8 + (966157/733867200) * e9 + (-6869/7955200) * e10 + (-10181/23865600) * e11 + (-394573/244622400) * e12 + (-298381727/16634323200) * e13 + (-927819769/16634323200) * e14 + (7321/7955200) * e15 + (3243/7955200) * e16 + (-145267079/5544774400) * e17 + (-107529/13523840) * e18 + (-28683/3380960) * e19 + (-287049/13523840) * e20 + (1931/7955200) * e21 + (-1479/7955200) * e22 + (28773/6761920) * e23 + (-542988973/5544774400) * e24 + (162473/81540800) * e25 + (27141447/5544774400) * e26 + (-1819260133/5544774400) * e27 + (-254233143/5544774400) * e28 + (356401755/110895488) * e29
  · linear_combination (22759319/15122112) * e0 + (430914163/2495148480) * e1 + (120898847/1663432320) * e2 + (533/23936) * e3 + (-32625/2704768) * e4 + (-3620213/554477440) * e5 + (67003369/831716160) * e6 + (-1956309963/554477440) * e7 + (430914163/2495148480) * e8 + (131899/73386720) * e9 + (1/10560) * e10 + (-69/397760) * e11 + (-113419/24462240) * e12 + (125994483/277238720) * e13 + (120898847/1663432320) * e14 + (1/10560) * e15 + (-157/397760) * e16 + (2159433/17327420) * e17 + (533/23936) * e18 + (27669/1352384) * e19 + (-32625/2704768) * e20 + (-69/397760) * e21 + (-157/397760) * e22 + (27669/1352384) * e23 + (-3620213/554477440) * e24 + (-113419/24462240) * e25 + (2159433/17327420) * e26 + (67003369/831716160) * e27 + (125994483/277238720) * e28 + (-1956309963/554477440) * e29
  · linear_combination (209321/555960) * e0 + (-6002321/266860800) * e1 + (-299533/44476800) * e2 + (-181/144640) * e3 + (-63/28928) * e4 + (-26589/2965120) * e5 + (-331313/17790720) * e6 + (-2905/18532) * e7 + (1030081/266860800) * e8 + (683/3335760) * e9 + (181/2169600) * e10 + (21/144640) * e11 + (-19/185320) * e12 + (497297/17790720) * e13 + (190253/44476800) * e14 + (-181/2169600) * e15 + (-21/144640) * e16 + (30237/2965120) * e17 + (181/144640) * e18 + (63/28928) * e19 + (-21/144640) * e20 + (7/723200) * e21 + (-7/723200) * e22 + (21/144640) * e23 + (35027/44476800) * e24 + (-793/3335760) * e25 + (91853/44476800) * e26 + (2509279/266860800) * e27 + (3263761/266860800) * e28 + (-248731/555960) * e29
  · linear_combination (429552867/277238720) * e0 + (-5265091/177907200) * e1 + (-391/262400) * e2 + (227/289280) * e3 + (-1187/289280) * e4 + (-406377/29651200) * e5 + (-604543/59302400) * e6 + (-740565559/554477440) * e7 + (-1837450501/11089548800) * e8 + (229/277980) * e9 + (-227/4339200) * e10 + (1187/4339200) * e11 + (-403/555960) * e12 + (2933952143/33268646400) * e13 + (-25080429/504070400) * e14 + (227/4339200) * e15 + (-1187/4339200) * e16 + (13377899/504070400) * e17 + (-607449/54095360) * e18 + (278469/54095360) * e19 + (-41787/10819072) * e20 + (147/289280) * e21 + (-147/289280) * e22 + (78399/10819072) * e23 + (-7569849/221790976) * e24 + (57/185320) * e25 + (35007099/1108954880) * e26 + (-257724031/2217909760) * e27 + (31419891/443581952) * e28 + (6706323/50407040) * e29
  · linear_combination (209321/555960) * e0 + (1030081/266860800) * e1 + (190253/44476800) * e2 + (181/144640) * e3 + (-21/144640) * e4 + (35027/44476800) * e5 + (2509279/266860800) * e6 + (-248731/555960) * e7 + (-6002321/266860800) * e8 + (683/3335760) * e9 + (-181/2169600) * e10 + (7/723200) * e11 + (-793/3335760) * e12 + (3263761/266860800) * e13 + (-299533/44476800) * e14 + (181/2169600) * e15 + (-7/723200) * e16 + (91853/44476800) * e17 + (-181/144640) * e18 + (21/144640) * e19 + (-63/28928) * e20 + (21/144640) * e21 + (-21/144640) * e22 + (63/28928) * e23 + (-26589/2965120) * e24 + (-19/185320) * e25 + (30237/2965120) * e26 + (-331313/17790720) * e27 + (497297/17790720) * e28 + (-2905/18532) * e29
  · linear_combination (-133/4520) * e0 + (859/4339200) * e1 + (-631/5062400) * e2 + (-101/2024960) * e3 + (101/2024960) * e4 + (631/5062400) * e5 + (-859/4339200) * e6 + (133/4520) * e7 + (5381/4339200) * e8 + (-1/63280) * e9 + (101/30374400) * e10 + (-101/30374400) * e11 + (1/63280) * e12 + (-5381/4339200) * e13 + (1591/5062400) * e14 + (-101/30374400) * e15 + (101/30374400) * e16 + (-1591/5062400) * e17 + (101/2024960) * e18 + (-101/2024960) * e19 + (9/57856) * e20 + (-3/289280) * e21 + (3/289280) * e22 + (-9/57856) * e23 + (99/144640) * e24 + (-99/144640) * e26 + (309/289280) * e27 + (-309/289280) * e28 + (1/20) * e29

end Mo488270

/-! Local copies of the statement's `E` and `coordDeriv` (same definitions, so `rfl`-equal). -/

namespace Mo488270.Geo

open scoped Topology BigOperators

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coordDeriv {n : ℕ} (i : Fin n) (f : E n → ℝ) (z : E n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

/-- derivative of the coefficients of `s • Jᵀ J` -/
theorem coordDeriv_gram {n : ℕ} {G : E n → Matrix (Fin n) (Fin n) ℝ} {J : Fin n → Fin n → E n → ℝ}
    {s : E n → ℝ} {z : E n} (hG : ∀ᶠ w in 𝓝 z, ∀ i j, G w i j = s w * ∑ c, J c i w * J c j w)
    (hs : DifferentiableAt ℝ s z) (hJ : ∀ c i, DifferentiableAt ℝ (J c i) z) (i j b : Fin n) :
    coordDeriv i (fun w => G w j b) z = coordDeriv i s z * ∑ c, J c j z * J c b z +
      s z * ∑ c, (coordDeriv i (J c j) z * J c b z + J c j z * coordDeriv i (J c b) z) := by
  have e : (fun w => G w j b) =ᶠ[𝓝 z] fun w => s w * ∑ c, J c j w * J c b w := by
    filter_upwards [hG] with w hw using hw j b
  have h1 : HasFDerivAt (fun w => ∑ c, J c j w * J c b w)
      (∑ c, (J c j z • fderiv ℝ (J c b) z + J c b z • fderiv ℝ (J c j) z)) z :=
    HasFDerivAt.fun_sum fun c _ => (hJ c j).hasFDerivAt.mul (hJ c b).hasFDerivAt
  have h2 : HasFDerivAt (fun w => s w * ∑ c, J c j w * J c b w) _ z := hs.hasFDerivAt.mul h1
  simp only [coordDeriv]
  rw [e.fderiv_eq, h2.fderiv]
  simp only [smul_eq_mul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  rw [add_comm, mul_comm (∑ c, J c j z * J c b z)]
  congr 2
  exact Finset.sum_congr rfl fun c _ => by ring

abbrev Coefficients (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ

def christoffel {n : ℕ} (G : Coefficients n) (z : E n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z)

/-- Christoffel symbols of `s • Jᵀ J` for a closed frame `J` with inverse `K` -/
theorem christoffel_frame {n : ℕ} {G : Coefficients n} {J : Fin n → Fin n → E n → ℝ}
    {s : E n → ℝ} {z : E n} (hG : ∀ᶠ w in 𝓝 z, ∀ i j, G w i j = s w * ∑ c, J c i w * J c j w)
    (hs : DifferentiableAt ℝ s z) (hJ : ∀ c i, DifferentiableAt ℝ (J c i) z) (hs0 : s z ≠ 0)
    (hsym : ∀ c i j, coordDeriv i (J c j) z = coordDeriv j (J c i) z)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K * Matrix.of (fun c i => J c i z) = 1) (a i j : Fin n) :
    christoffel G z a i j = ∑ c, K a c * (coordDeriv i (J c j) z + (1 / (2 * s z)) *
      (coordDeriv i s z * J c j z + coordDeriv j s z * J c i z -
        (∑ d, J d i z * J d j z) * ∑ b, K b c * coordDeriv b s z)) := by
  have hK' := mul_eq_one_comm.1 hK
  have h1 : ∀ c d, ∑ b, J c b z * K b d = if c = d then 1 else 0 := by
    intro c d
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hK' c) d
  have hinv : (G z)⁻¹ = (s z)⁻¹ • (K * K.transpose) := by
    have hGz : G z = s z • ((Matrix.of fun c i => J c i z).transpose * Matrix.of fun c i => J c i z) := by
      ext i j; simp [hG.self_of_nhds i j, Matrix.mul_apply]
    refine Matrix.inv_eq_left_inv ?_
    rw [hGz, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc K.transpose, ← Matrix.transpose_mul, hK', Matrix.transpose_one, Matrix.one_mul, hK]
  have key : ∀ (u : Fin n → ℝ) c, ∑ b, K b c * ∑ d, u d * J d b z = u c := by
    intro u c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ d, ∑ b, K b c * (u d * J d b z) = u d * if d = c then 1 else 0 := by
      intro d; rw [← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    simp [this]
  have hb : ∀ b, coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
      coordDeriv b (fun y => G y i j) z =
      (∑ d, (coordDeriv i s z * J d j z + coordDeriv j s z * J d i z + 2 * s z * coordDeriv i (J d j) z) * J d b z) -
        (∑ d, J d i z * J d j z) * coordDeriv b s z := by
    intro b
    rw [coordDeriv_gram hG hs hJ, coordDeriv_gram hG hs hJ, coordDeriv_gram hG hs hJ]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hsym d j i, hsym d j b, hsym d i b]
    ring
  rw [christoffel, hinv]
  simp only [hb, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  have e2 : ∀ (B : Fin n → ℝ), ∑ b, (s z)⁻¹ * (∑ c, K a c * K b c) * B b =
      (s z)⁻¹ * ∑ c, K a c * ∑ b, K b c * B b := by
    intro B
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e2, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [key]
  have e3 : ∑ b, K b c * ((∑ d, J d i z * J d j z) * coordDeriv b s z) =
      (∑ d, J d i z * J d j z) * ∑ b, K b c * coordDeriv b s z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e3]
  field_simp
  ring

/-- derivative of the inverse frame: `d K = - K (d J) K` -/
theorem coordDeriv_inv {n : ℕ} {K J : Fin n → Fin n → E n → ℝ} {z : E n}
    (hKJ : ∀ᶠ w in 𝓝 z, ∀ a j, ∑ c, K a c w * J c j w = if a = j then 1 else 0)
    (hJK : ∀ c d, ∑ b, J c b z * K b d z = if c = d then 1 else 0)
    (hK : ∀ a c, DifferentiableAt ℝ (K a c) z) (hJ : ∀ c i, DifferentiableAt ℝ (J c i) z) (i a d : Fin n) :
    coordDeriv i (K a d) z = -∑ c, K a c z * ∑ b, coordDeriv i (J c b) z * K b d z := by
  have h0 : ∀ b, ∑ c, (K a c z * coordDeriv i (J c b) z + J c b z * coordDeriv i (K a c) z) = 0 := by
    intro b
    have h1 : HasFDerivAt (fun w => ∑ c, K a c w * J c b w)
        (∑ c, (K a c z • fderiv ℝ (J c b) z + J c b z • fderiv ℝ (K a c) z)) z :=
      HasFDerivAt.fun_sum fun c _ => (hK a c).hasFDerivAt.mul (hJ c b).hasFDerivAt
    have h2 : (fun w => ∑ c, K a c w * J c b w) =ᶠ[𝓝 z] fun _ => if a = b then 1 else 0 := by
      filter_upwards [hKJ] with w hw using hw a b
    have h3 := h1.fderiv.symm.trans (h2.fderiv_eq.trans (fderiv_const_apply _))
    have h4 := congrArg (fun L => L (EuclideanSpace.single i 1)) h3
    simpa [coordDeriv] using h4
  have h5 : ∑ b, (∑ c, (K a c z * coordDeriv i (J c b) z + J c b z * coordDeriv i (K a c) z)) * K b d z = 0 := by
    simp [h0]
  have h6 : ∑ b, (∑ c, (K a c z * coordDeriv i (J c b) z + J c b z * coordDeriv i (K a c) z)) * K b d z =
      (∑ c, K a c z * ∑ b, coordDeriv i (J c b) z * K b d z) + ∑ c, coordDeriv i (K a c) z * ∑ b, J c b z * K b d z := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h6] at h5
  simp only [hJK, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
  linarith

end

end Mo488270.Geo

namespace Mo488270

set_option maxHeartbeats 4000000 in
theorem ker8_011 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a + b + c = 16 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 0 8 = 0 ∧ F₀ 0 2 6 = 0 ∧ F₀ 0 4 4 = 0 ∧ F₀ 0 6 2 = 0 ∧ F₀ 0 8 0 = 0 ∧ F₀ 2 0 6 = 0 ∧ F₀ 2 2 4 = 0 ∧ F₀ 2 4 2 = 0 ∧ F₀ 2 6 0 = 0 ∧ F₀ 4 0 4 = 0 ∧ F₀ 4 2 2 = 0 ∧ F₀ 4 4 0 = 0 ∧ F₀ 6 0 2 = 0 ∧ F₀ 6 2 0 = 0 ∧ F₀ 8 0 0 = 0 ∧ F₁ 1 1 6 = 0 ∧ F₁ 1 3 4 = 0 ∧ F₁ 1 5 2 = 0 ∧ F₁ 1 7 0 = 0 ∧ F₁ 3 1 4 = 0 ∧ F₁ 3 3 2 = 0 ∧ F₁ 3 5 0 = 0 ∧ F₁ 5 1 2 = 0 ∧ F₁ 5 3 0 = 0 ∧ F₁ 7 1 0 = 0 ∧ F₂ 1 0 7 = 0 ∧ F₂ 1 2 5 = 0 ∧ F₂ 1 4 3 = 0 ∧ F₂ 1 6 1 = 0 ∧ F₂ 3 0 5 = 0 ∧ F₂ 3 2 3 = 0 ∧ F₂ 3 4 1 = 0 ∧ F₂ 5 0 3 = 0 ∧ F₂ 5 2 1 = 0 ∧ F₂ 7 0 1 = 0 := by
  have e0 := h 0 1 15 rfl
  simp only [lp, gr, sh] at e0
  norm_num at e0
  have e1 := h 0 3 13 rfl
  simp only [lp, gr, sh] at e1
  norm_num at e1
  have e2 := h 0 5 11 rfl
  simp only [lp, gr, sh] at e2
  norm_num at e2
  have e3 := h 0 7 9 rfl
  simp only [lp, gr, sh] at e3
  norm_num at e3
  have e4 := h 0 9 7 rfl
  simp only [lp, gr, sh] at e4
  norm_num at e4
  have e5 := h 0 11 5 rfl
  simp only [lp, gr, sh] at e5
  norm_num at e5
  have e6 := h 0 13 3 rfl
  simp only [lp, gr, sh] at e6
  norm_num at e6
  have e7 := h 0 15 1 rfl
  simp only [lp, gr, sh] at e7
  norm_num at e7
  have e8 := h 2 1 13 rfl
  simp only [lp, gr, sh] at e8
  norm_num at e8
  have e9 := h 2 3 11 rfl
  simp only [lp, gr, sh] at e9
  norm_num at e9
  have e10 := h 2 5 9 rfl
  simp only [lp, gr, sh] at e10
  norm_num at e10
  have e11 := h 2 7 7 rfl
  simp only [lp, gr, sh] at e11
  norm_num at e11
  have e12 := h 2 9 5 rfl
  simp only [lp, gr, sh] at e12
  norm_num at e12
  have e13 := h 2 11 3 rfl
  simp only [lp, gr, sh] at e13
  norm_num at e13
  have e14 := h 2 13 1 rfl
  simp only [lp, gr, sh] at e14
  norm_num at e14
  have e15 := h 4 1 11 rfl
  simp only [lp, gr, sh] at e15
  norm_num at e15
  have e16 := h 4 3 9 rfl
  simp only [lp, gr, sh] at e16
  norm_num at e16
  have e17 := h 4 5 7 rfl
  simp only [lp, gr, sh] at e17
  norm_num at e17
  have e18 := h 4 7 5 rfl
  simp only [lp, gr, sh] at e18
  norm_num at e18
  have e19 := h 4 9 3 rfl
  simp only [lp, gr, sh] at e19
  norm_num at e19
  have e20 := h 4 11 1 rfl
  simp only [lp, gr, sh] at e20
  norm_num at e20
  have e21 := h 6 1 9 rfl
  simp only [lp, gr, sh] at e21
  norm_num at e21
  have e22 := h 6 3 7 rfl
  simp only [lp, gr, sh] at e22
  norm_num at e22
  have e23 := h 6 7 3 rfl
  simp only [lp, gr, sh] at e23
  norm_num at e23
  have e24 := h 6 9 1 rfl
  simp only [lp, gr, sh] at e24
  norm_num at e24
  have e25 := h 8 1 7 rfl
  simp only [lp, gr, sh] at e25
  norm_num at e25
  have e26 := h 8 3 5 rfl
  simp only [lp, gr, sh] at e26
  norm_num at e26
  have e27 := h 8 5 3 rfl
  simp only [lp, gr, sh] at e27
  norm_num at e27
  have e28 := h 8 7 1 rfl
  simp only [lp, gr, sh] at e28
  norm_num at e28
  have e29 := h 10 1 5 rfl
  simp only [lp, gr, sh] at e29
  norm_num at e29
  have e30 := h 10 3 3 rfl
  simp only [lp, gr, sh] at e30
  norm_num at e30
  have e31 := h 10 5 1 rfl
  simp only [lp, gr, sh] at e31
  norm_num at e31
  have e32 := h 12 1 3 rfl
  simp only [lp, gr, sh] at e32
  norm_num at e32
  have e33 := h 12 3 1 rfl
  simp only [lp, gr, sh] at e33
  norm_num at e33
  have e34 := h 14 1 1 rfl
  simp only [lp, gr, sh] at e34
  norm_num at e34
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1074775992168489016611993903/624149751342341313526611865600) * e0 + (1731285347572803775218844687/13107144778189167584058849177600) * e1 + (-52357109468762169787164481/655357238909458379202942458880) * e2 + (-58388316568566908353324351/1029847089714863167318909578240) * e3 + (2341291610582368671367903/147121012816409023902701368320) * e4 + (-24233425560042523666874441/655357238909458379202942458880) * e5 + (-11223726636693111551040820273/13107144778189167584058849177600) * e6 + (-2591337650485464439663816337/624149751342341313526611865600) * e7 + (-4474050340024396583076559/201648381202910270523982295040) * e8 + (-2576953599287792329199041/201648381202910270523982295040) * e9 + (-679420676701023310283613/92422174718000540656825218560) * e10 + (-878370877801499/89627823204715837440) * e11 + (-1447553912529335907935641/92422174718000540656825218560) * e12 + (-1431163191806529786595947/67216127067636756841327431680) * e13 + (-2146099604552041209145733/67216127067636756841327431680) * e14 + (374005383770882966983451/504120953007275676309955737600) * e15 + (-4534523025836284808355913/924221747180005406568252185600) * e16 + (-12826231507860664168351589/3327198289848019463645707868160) * e17 + (-2022580245064253974682465/665439657969603892729141573632) * e18 + (-3601240007488093575008289/924221747180005406568252185600) * e19 + (-4465521408222698818443509/504120953007275676309955737600) * e20 + (-22405500964847360115097501/5545330483080032439409513113600) * e21 + (-3981011542888054341979577/2079498931155012164778567417600) * e22 + (-3201322752363797288961007/2079498931155012164778567417600) * e23 + (-28984140963854708595660461/5545330483080032439409513113600) * e24 + (-2428703616388490280412329/528126712674288803753286963200) * e25 + (-57823004742227459231545723/33271982898480194636457078681600) * e26 + (-4233035340709363154958147/3696886988720021626273008742400) * e27 + (-6057180707394712307942107/1584380138022866411259860889600) * e28 + (-4159256209434351493890197/739377397744004325254601748480) * e29 + (-1055971226583/444582456372598400) * e30 + (-5958009652202079171006751/2218132193232012975763805245440) * e31 + (-305906454818129372194817/31507559562954729769372233600) * e32 + (-3173450889215708922187/31507559562954729769372233600) * e33 + (-59160095248651/7113319301961574400) * e34
  · linear_combination (82492738927832237823995257/44582125095881522394757990400) * e0 + (381600964897617131790528213/44582125095881522394757990400) * e1 + (45510114659219419735170793/6687318764382228359213698560) * e2 + (16490984423559214118084111/6687318764382228359213698560) * e3 + (-2578417092864492771030627/2229106254794076119737899520) * e4 + (-91982493204065808437583169/46811231350675598514495889920) * e5 + (12345330121433771595059600893/936224627013511970289917798400) * e6 + (3448506515206147085496246717/44582125095881522394757990400) * e7 + (892535961939597999020699/685878847628946498380892160) * e8 + (153345269691332756392473/685878847628946498380892160) * e9 + (5179142198220313161203/64301141965213734223208640) * e10 + (920806013071729/6401987371765416960) * e11 + (226124372559615664013479/900215987512992279124920960) * e12 + (3662160318505005816414281/14403455800207876465998735360) * e13 + (-1990458888337771294339727/4801151933402625488666245120) * e14 + (1720895020088354113528717/5144091357217098737856691200) * e15 + (22541245549035492137821/214337139884045780744028800) * e16 + (227405685020588232374897/3086454814330259242714014720) * e17 + (124633163072829773720663/4321036740062362939799620608) * e18 + (39967770194662401814227/3000719958376640930416403200) * e19 + (-5011839797759690229371981/36008639500519691164996838400) * e20 + (895401663636174299770283/5144091357217098737856691200) * e21 + (12948846528355882005999/214337139884045780744028800) * e22 + (-315914356652641990342333/13503239812694884186873814400) * e23 + (-662068232309135431511153/12002879833506563721665612800) * e24 + (3915545436230606738427991/30864548143302592427140147200) * e25 + (9537781496890074612461213/216051837003118146989981030400) * e26 + (-477263793166337590072943/24005759667013127443331225600) * e27 + (-444731202155448901198183/10288182714434197475713382400) * e28 + (2024947175107637925877321/14403455800207876465998735360) * e29 + (9351865368767/444582456372598400) * e30 + (-433455683625809075720473/4801151933402625488666245120) * e31 + (4788966497378351965852501/18004319750259845582498419200) * e32 + (-1642997490322964781287463/6001439916753281860832806400) * e33 + (-626511083735313/3556659650980787200) * e34
  · linear_combination (-2331656617794970737/36989260370200186880) * e0 + (-4416203567368963291/258924822591401308160) * e1 + (-43021857498717147/12946241129570065408) * e2 + (-687391434015503/1849463018510009344) * e3 + (-687391434015503/1849463018510009344) * e4 + (-43021857498717147/12946241129570065408) * e5 + (-4416203567368963291/258924822591401308160) * e6 + (-2331656617794970737/36989260370200186880) * e7 + (-2529778811680485/3983458809098481664) * e8 + (-4042431699415873/11950376427295444992) * e9 + (-126601482722383/497932351137310208) * e10 + (-586202204592067/2560794948706166784) * e11 + (-126601482722383/497932351137310208) * e12 + (-4042431699415873/11950376427295444992) * e13 + (-2529778811680485/3983458809098481664) * e14 + (-4931850056846549/29875941068238612480) * e15 + (-448805179145779/4979323511373102080) * e16 + (-1339864705350223/17925564640943167488) * e17 + (-1339864705350223/17925564640943167488) * e18 + (-448805179145779/4979323511373102080) * e19 + (-4931850056846549/29875941068238612480) * e20 + (-906578896233037/9958647022746204160) * e21 + (-33979299220273/1244830877843275520) * e22 + (-33979299220273/1244830877843275520) * e23 + (-906578896233037/9958647022746204160) * e24 + (-1569500470101971/25607949487061667840) * e25 + (-445569442436039/25607949487061667840) * e26 + (-445569442436039/25607949487061667840) * e27 + (-1569500470101971/25607949487061667840) * e28 + (-34531343355803/1707196632470777856) * e29 + (-1427259508851/44458245637259840) * e30 + (-34531343355803/1707196632470777856) * e31 + (5394814076093/88916491274519680) * e32 + (5394814076093/88916491274519680) * e33 + (754449143756411/1422663860392314880) * e34
  · linear_combination (3448506515206147085496246717/44582125095881522394757990400) * e0 + (12345330121433771595059600893/936224627013511970289917798400) * e1 + (-91982493204065808437583169/46811231350675598514495889920) * e2 + (-2578417092864492771030627/2229106254794076119737899520) * e3 + (16490984423559214118084111/6687318764382228359213698560) * e4 + (45510114659219419735170793/6687318764382228359213698560) * e5 + (381600964897617131790528213/44582125095881522394757990400) * e6 + (82492738927832237823995257/44582125095881522394757990400) * e7 + (-1990458888337771294339727/4801151933402625488666245120) * e8 + (3662160318505005816414281/14403455800207876465998735360) * e9 + (226124372559615664013479/900215987512992279124920960) * e10 + (920806013071729/6401987371765416960) * e11 + (5179142198220313161203/64301141965213734223208640) * e12 + (153345269691332756392473/685878847628946498380892160) * e13 + (892535961939597999020699/685878847628946498380892160) * e14 + (-5011839797759690229371981/36008639500519691164996838400) * e15 + (39967770194662401814227/3000719958376640930416403200) * e16 + (124633163072829773720663/4321036740062362939799620608) * e17 + (227405685020588232374897/3086454814330259242714014720) * e18 + (22541245549035492137821/214337139884045780744028800) * e19 + (1720895020088354113528717/5144091357217098737856691200) * e20 + (-662068232309135431511153/12002879833506563721665612800) * e21 + (-315914356652641990342333/13503239812694884186873814400) * e22 + (12948846528355882005999/214337139884045780744028800) * e23 + (895401663636174299770283/5144091357217098737856691200) * e24 + (-444731202155448901198183/10288182714434197475713382400) * e25 + (-477263793166337590072943/24005759667013127443331225600) * e26 + (9537781496890074612461213/216051837003118146989981030400) * e27 + (3915545436230606738427991/30864548143302592427140147200) * e28 + (-433455683625809075720473/4801151933402625488666245120) * e29 + (9351865368767/444582456372598400) * e30 + (2024947175107637925877321/14403455800207876465998735360) * e31 + (-1642997490322964781287463/6001439916753281860832806400) * e32 + (4788966497378351965852501/18004319750259845582498419200) * e33 + (-626511083735313/3556659650980787200) * e34
  · linear_combination (-2591337650485464439663816337/624149751342341313526611865600) * e0 + (-11223726636693111551040820273/13107144778189167584058849177600) * e1 + (-24233425560042523666874441/655357238909458379202942458880) * e2 + (2341291610582368671367903/147121012816409023902701368320) * e3 + (-58388316568566908353324351/1029847089714863167318909578240) * e4 + (-52357109468762169787164481/655357238909458379202942458880) * e5 + (1731285347572803775218844687/13107144778189167584058849177600) * e6 + (1074775992168489016611993903/624149751342341313526611865600) * e7 + (-2146099604552041209145733/67216127067636756841327431680) * e8 + (-1431163191806529786595947/67216127067636756841327431680) * e9 + (-1447553912529335907935641/92422174718000540656825218560) * e10 + (-878370877801499/89627823204715837440) * e11 + (-679420676701023310283613/92422174718000540656825218560) * e12 + (-2576953599287792329199041/201648381202910270523982295040) * e13 + (-4474050340024396583076559/201648381202910270523982295040) * e14 + (-4465521408222698818443509/504120953007275676309955737600) * e15 + (-3601240007488093575008289/924221747180005406568252185600) * e16 + (-2022580245064253974682465/665439657969603892729141573632) * e17 + (-12826231507860664168351589/3327198289848019463645707868160) * e18 + (-4534523025836284808355913/924221747180005406568252185600) * e19 + (374005383770882966983451/504120953007275676309955737600) * e20 + (-28984140963854708595660461/5545330483080032439409513113600) * e21 + (-3201322752363797288961007/2079498931155012164778567417600) * e22 + (-3981011542888054341979577/2079498931155012164778567417600) * e23 + (-22405500964847360115097501/5545330483080032439409513113600) * e24 + (-6057180707394712307942107/1584380138022866411259860889600) * e25 + (-4233035340709363154958147/3696886988720021626273008742400) * e26 + (-57823004742227459231545723/33271982898480194636457078681600) * e27 + (-2428703616388490280412329/528126712674288803753286963200) * e28 + (-5958009652202079171006751/2218132193232012975763805245440) * e29 + (-1055971226583/444582456372598400) * e30 + (-4159256209434351493890197/739377397744004325254601748480) * e31 + (-3173450889215708922187/31507559562954729769372233600) * e32 + (-305906454818129372194817/31507559562954729769372233600) * e33 + (-59160095248651/7113319301961574400) * e34
  · linear_combination (-10321972016186932564747208576989/65223649015274667263530939955200) * e0 + (-10768044961274204835472686184763/195670947045824001790592819865600) * e1 + (-55964890201358107418810348817/3261182450763733363176546997760) * e2 + (-38702833700081621826379065137/9783547352291200089529640993280) * e3 + (-4744799922185910591467107873/9783547352291200089529640993280) * e4 + (4048576224273231035346921143/3261182450763733363176546997760) * e5 + (21048440584624428180461212681/2541181130465246776501205452800) * e6 + (2481329898421333071755685339571/65223649015274667263530939955200) * e7 + (-6253552860735802718680429189/3010322262243446181393735690240) * e8 + (-1073148218116602086097907259/3010322262243446181393735690240) * e9 + (-13043261083967465599266773/125430094260143590891405653760) * e10 + (-29380768927005649/1338015360698972144640) * e11 + (13261002448503979329465079/125430094260143590891405653760) * e12 + (775099414631779960846230229/3010322262243446181393735690240) * e13 + (1966916532554346214723367097/1003440754081148727131245230080) * e14 + (-3267069844187187306259566959/7525805655608615453484339225600) * e15 + (-90391108296851701508438813/1254300942601435908914056537600) * e16 + (-6902728434220953178606471/237657020703429961688979133440) * e17 + (1634694976128169185681061/301032226224344618139373569024) * e18 + (91486903684681935902384251/1254300942601435908914056537600) * e19 + (92154955523241157586773753/132031678168572200938321740800) * e20 + (-999404662876815805065917621/7525805655608615453484339225600) * e21 + (-146652565218720572528738917/2822177120853230795056627209600) * e22 + (273211874354013029442396703/2822177120853230795056627209600) * e23 + (2343140596412189695965319019/7525805655608615453484339225600) * e24 + (-434266023499823278720233281/6450690561950241817272290764800) * e25 + (-633300093233213874549618283/45154833933651692720906035353600) * e26 + (3592834845867857182367541317/45154833933651692720906035353600) * e27 + (14309281744775210855255141/65158490524749917346184755200) * e28 + (86039916135551654611486289/3010322262243446181393735690240) * e29 + (2034898426728939/46458866690936532800) * e30 + (790717186511612910971609729/3010322262243446181393735690240) * e31 + (18082977937724396173388761/85520518813734266516867491200) * e32 + (440801442291484091077813681/940725706951076931685542403200) * e33 + (1070887851094418233/743341867054984524800) * e34
  · linear_combination (449092070240168317413577643577/3261182450763733363176546997760) * e0 + (297464143006343200423314254279/9783547352291200089529640993280) * e1 + (-108350141354473087855153239/46588320725196190902522099968) * e2 + (-16123990686540490015318473091/3587300695840106699494201697536) * e3 + (23697714872822411322380600683/10761902087520320098482605092608) * e4 + (618543928292294521020010283/139764962175588572707566299904) * e5 + (-27345586021653843093406962353/815295612690933340794136749440) * e6 + (-167501667817835314449469875487/815295612690933340794136749440) * e7 + (12753718202242751457102831/50172037704057436356562261504) * e8 + (-3760203621172429667661763/12543009426014359089140565376) * e9 + (62819992828701617836094773/827838622116947699883277314816) * e10 + (-11430733481782667/133801536069897214464) * e11 + (-464030439710548229717253445/827838622116947699883277314816) * e12 + (-118373638540584668611102625/150516113112172309069686784512) * e13 + (-23530227188462874537361113/6271504713007179544570282688) * e14 + (172064802409251167413045523/250860188520287181782811307520) * e15 + (55523627026290163848792191/551892414744631799922184876544) * e16 + (-20164747864503169782856849/2483515866350843099649831944448) * e17 + (-3278215642512990642018989/310439483293855387456228993056) * e18 + (-468320911031712778355236607/2759462073723158999610924382720) * e19 + (-390443668218556202316147577/250860188520287181782811307520) * e20 + (515056452340807314333592437/2759462073723158999610924382720) * e21 + (308093516066773468846651117/3104394832938553874562289930560) * e22 + (-9318077204998184863074979/43116594901924359368920693480) * e23 + (-5635141293826488383189222849/8278386221169476998832773148160) * e24 + (28093080827158434091550129/295656650756052749958313326720) * e25 + (3020440072514046381053359/326778403467216197322346308480) * e26 + (-4020659714296434663102613691/24835158663508430996498319444480) * e27 + (-1671869437703672451841353857/3547879809072632999499759920640) * e28 + (-22174904308353655524629687/103479827764618462485409664352) * e29 + (-1896419454255431/18583546676374613120) * e30 + (-745869438880657803923345947/1655677244233895399766554629632) * e31 + (-250503600053412909526098301/250860188520287181782811307520) * e32 + (-378072215623674655521452473/752580565560861545348433922560) * e33 + (-231791279546386913/74334186705498452480) * e34
  · linear_combination (-167501667817835314449469875487/815295612690933340794136749440) * e0 + (-27345586021653843093406962353/815295612690933340794136749440) * e1 + (618543928292294521020010283/139764962175588572707566299904) * e2 + (23697714872822411322380600683/10761902087520320098482605092608) * e3 + (-16123990686540490015318473091/3587300695840106699494201697536) * e4 + (-108350141354473087855153239/46588320725196190902522099968) * e5 + (297464143006343200423314254279/9783547352291200089529640993280) * e6 + (449092070240168317413577643577/3261182450763733363176546997760) * e7 + (-23530227188462874537361113/6271504713007179544570282688) * e8 + (-118373638540584668611102625/150516113112172309069686784512) * e9 + (-464030439710548229717253445/827838622116947699883277314816) * e10 + (-11430733481782667/133801536069897214464) * e11 + (62819992828701617836094773/827838622116947699883277314816) * e12 + (-3760203621172429667661763/12543009426014359089140565376) * e13 + (12753718202242751457102831/50172037704057436356562261504) * e14 + (-390443668218556202316147577/250860188520287181782811307520) * e15 + (-468320911031712778355236607/2759462073723158999610924382720) * e16 + (-3278215642512990642018989/310439483293855387456228993056) * e17 + (-20164747864503169782856849/2483515866350843099649831944448) * e18 + (55523627026290163848792191/551892414744631799922184876544) * e19 + (172064802409251167413045523/250860188520287181782811307520) * e20 + (-5635141293826488383189222849/8278386221169476998832773148160) * e21 + (-9318077204998184863074979/43116594901924359368920693480) * e22 + (308093516066773468846651117/3104394832938553874562289930560) * e23 + (515056452340807314333592437/2759462073723158999610924382720) * e24 + (-1671869437703672451841353857/3547879809072632999499759920640) * e25 + (-4020659714296434663102613691/24835158663508430996498319444480) * e26 + (3020440072514046381053359/326778403467216197322346308480) * e27 + (28093080827158434091550129/295656650756052749958313326720) * e28 + (-745869438880657803923345947/1655677244233895399766554629632) * e29 + (-1896419454255431/18583546676374613120) * e30 + (-22174904308353655524629687/103479827764618462485409664352) * e31 + (-378072215623674655521452473/752580565560861545348433922560) * e32 + (-250503600053412909526098301/250860188520287181782811307520) * e33 + (-231791279546386913/74334186705498452480) * e34
  · linear_combination (2481329898421333071755685339571/65223649015274667263530939955200) * e0 + (21048440584624428180461212681/2541181130465246776501205452800) * e1 + (4048576224273231035346921143/3261182450763733363176546997760) * e2 + (-4744799922185910591467107873/9783547352291200089529640993280) * e3 + (-38702833700081621826379065137/9783547352291200089529640993280) * e4 + (-55964890201358107418810348817/3261182450763733363176546997760) * e5 + (-10768044961274204835472686184763/195670947045824001790592819865600) * e6 + (-10321972016186932564747208576989/65223649015274667263530939955200) * e7 + (1966916532554346214723367097/1003440754081148727131245230080) * e8 + (775099414631779960846230229/3010322262243446181393735690240) * e9 + (13261002448503979329465079/125430094260143590891405653760) * e10 + (-29380768927005649/1338015360698972144640) * e11 + (-13043261083967465599266773/125430094260143590891405653760) * e12 + (-1073148218116602086097907259/3010322262243446181393735690240) * e13 + (-6253552860735802718680429189/3010322262243446181393735690240) * e14 + (92154955523241157586773753/132031678168572200938321740800) * e15 + (91486903684681935902384251/1254300942601435908914056537600) * e16 + (1634694976128169185681061/301032226224344618139373569024) * e17 + (-6902728434220953178606471/237657020703429961688979133440) * e18 + (-90391108296851701508438813/1254300942601435908914056537600) * e19 + (-3267069844187187306259566959/7525805655608615453484339225600) * e20 + (2343140596412189695965319019/7525805655608615453484339225600) * e21 + (273211874354013029442396703/2822177120853230795056627209600) * e22 + (-146652565218720572528738917/2822177120853230795056627209600) * e23 + (-999404662876815805065917621/7525805655608615453484339225600) * e24 + (14309281744775210855255141/65158490524749917346184755200) * e25 + (3592834845867857182367541317/45154833933651692720906035353600) * e26 + (-633300093233213874549618283/45154833933651692720906035353600) * e27 + (-434266023499823278720233281/6450690561950241817272290764800) * e28 + (790717186511612910971609729/3010322262243446181393735690240) * e29 + (2034898426728939/46458866690936532800) * e30 + (86039916135551654611486289/3010322262243446181393735690240) * e31 + (440801442291484091077813681/940725706951076931685542403200) * e32 + (18082977937724396173388761/85520518813734266516867491200) * e33 + (1070887851094418233/743341867054984524800) * e34
  · linear_combination (9220407994527835968622686113953/26089459606109866905412375982080) * e0 + (9013697681501985350051256238711/78268378818329600716237127946240) * e1 + (43688847724800326552544019289/1304472980305493345270618799104) * e2 + (342891640426514263349895694219/43047608350081280393930420370432) * e3 + (78801066064935412149375516091/43047608350081280393930420370432) * e4 + (-2461124643509450813971912933/3913418940916480035811856397312) * e5 + (-63394107897249977194579371859/7115307165302690974203375267840) * e6 + (-1041016875781349859586750740887/26089459606109866905412375982080) * e7 + (1742399523861172623972831395/401376301632459490852498092032) * e8 + (515831256484361050929959701/401376301632459490852498092032) * e9 + (952905328463656200048585535/1655677244233895399766554629632) * e10 + (16888467713262947/48655104025417168896) * e11 + (241281062823789054331544683/1655677244233895399766554629632) * e12 + (8291602529903966101727861/109466264081579861141590388736) * e13 + (-1083137861295277804498567685/401376301632459490852498092032) * e14 + (2849548259380572460521541303/3010322262243446181393735690240) * e15 + (1410912739843927195195031473/5518924147446317999221848765440) * e16 + (1019969681137011810409925377/6622708976935581599066218518528) * e17 + (2056190694253124504636100571/19868126930806744797198655555584) * e18 + (110110083559544112544326373/5518924147446317999221848765440) * e19 + (-3302740742554134795807034777/3010322262243446181393735690240) * e20 + (16465278348871702751033387527/33113544884677907995331092592640) * e21 + (1614640865759259208688423149/12417579331754215498249159722240) * e22 + (-1287358192839336323235006251/12417579331754215498249159722240) * e23 + (-12914299611481585952004840473/33113544884677907995331092592640) * e24 + (8019763497813492591664324847/28383038472581063995998079365120) * e25 + (12436789439458514581114564261/198681269308067447971986555555840) * e26 + (-17645076163607665207331428739/198681269308067447971986555555840) * e27 + (-6605173882035572311200962953/28383038472581063995998079365120) * e28 + (-1016119181282489746561795903/13245417953871163198132437037056) * e29 + (312016321686107/18583546676374613120) * e30 + (-4298831512370296824948535303/13245417953871163198132437037056) * e31 + (-621656061953764702625172169/752580565560861545348433922560) * e32 + (-466771571030387087785351519/752580565560861545348433922560) * e33 + (-1098413737396607001/297336746821993809920) * e34
  · linear_combination (-25761189679160317/5868488424118298880) * e0 + (-82396498853714535967/2341526881223201253120) * e1 + (-189006854624267539/10643304005560005696) * e2 + (-49072049314755935/16725192008737151808) * e3 + (-49072049314755935/16725192008737151808) * e4 + (-189006854624267539/10643304005560005696) * e5 + (-82396498853714535967/2341526881223201253120) * e6 + (-25761189679160317/5868488424118298880) * e7 + (117886094633705151/52033930693848916736) * e8 + (28048718780507477/14191072007413340928) * e9 + (46385576063721679/39025448020386687552) * e10 + (27932181183125377/33450384017474303616) * e11 + (46385576063721679/39025448020386687552) * e12 + (28048718780507477/14191072007413340928) * e13 + (117886094633705151/52033930693848916736) * e14 + (58263883505720957/106433040055600056960) * e15 + (7666153504513423/16260603341827786480) * e16 + (186846117976988137/702458064366960375936) * e17 + (186846117976988137/702458064366960375936) * e18 + (7666153504513423/16260603341827786480) * e19 + (58263883505720957/106433040055600056960) * e20 + (79200902570923253/106433040055600056960) * e21 + (17448040625007617/54879536278668779370) * e22 + (17448040625007617/54879536278668779370) * e23 + (79200902570923253/106433040055600056960) * e24 + (240804041436946021/334503840174743036160) * e25 + (295567330917014507/1003511520524229108480) * e26 + (295567330917014507/1003511520524229108480) * e27 + (240804041436946021/334503840174743036160) * e28 + (30485395330736539/66900768034948607232) * e29 + (2270995104780803/4645886669093653280) * e30 + (30485395330736539/66900768034948607232) * e31 + (-478797439781981/7602360003971432640) * e32 + (-478797439781981/7602360003971432640) * e33 + (-59286929627159481/18583546676374613120) * e34
  · linear_combination (-1041016875781349859586750740887/26089459606109866905412375982080) * e0 + (-63394107897249977194579371859/7115307165302690974203375267840) * e1 + (-2461124643509450813971912933/3913418940916480035811856397312) * e2 + (78801066064935412149375516091/43047608350081280393930420370432) * e3 + (342891640426514263349895694219/43047608350081280393930420370432) * e4 + (43688847724800326552544019289/1304472980305493345270618799104) * e5 + (9013697681501985350051256238711/78268378818329600716237127946240) * e6 + (9220407994527835968622686113953/26089459606109866905412375982080) * e7 + (-1083137861295277804498567685/401376301632459490852498092032) * e8 + (8291602529903966101727861/109466264081579861141590388736) * e9 + (241281062823789054331544683/1655677244233895399766554629632) * e10 + (16888467713262947/48655104025417168896) * e11 + (952905328463656200048585535/1655677244233895399766554629632) * e12 + (515831256484361050929959701/401376301632459490852498092032) * e13 + (1742399523861172623972831395/401376301632459490852498092032) * e14 + (-3302740742554134795807034777/3010322262243446181393735690240) * e15 + (110110083559544112544326373/5518924147446317999221848765440) * e16 + (2056190694253124504636100571/19868126930806744797198655555584) * e17 + (1019969681137011810409925377/6622708976935581599066218518528) * e18 + (1410912739843927195195031473/5518924147446317999221848765440) * e19 + (2849548259380572460521541303/3010322262243446181393735690240) * e20 + (-12914299611481585952004840473/33113544884677907995331092592640) * e21 + (-1287358192839336323235006251/12417579331754215498249159722240) * e22 + (1614640865759259208688423149/12417579331754215498249159722240) * e23 + (16465278348871702751033387527/33113544884677907995331092592640) * e24 + (-6605173882035572311200962953/28383038472581063995998079365120) * e25 + (-17645076163607665207331428739/198681269308067447971986555555840) * e26 + (12436789439458514581114564261/198681269308067447971986555555840) * e27 + (8019763497813492591664324847/28383038472581063995998079365120) * e28 + (-4298831512370296824948535303/13245417953871163198132437037056) * e29 + (312016321686107/18583546676374613120) * e30 + (-1016119181282489746561795903/13245417953871163198132437037056) * e31 + (-466771571030387087785351519/752580565560861545348433922560) * e32 + (-621656061953764702625172169/752580565560861545348433922560) * e33 + (-1098413737396607001/297336746821993809920) * e34
  · linear_combination (-14448076068173200010638418712721/65223649015274667263530939955200) * e0 + (-2740584507386042222824947161389/65223649015274667263530939955200) * e1 + (18973568762808063301792410631/9783547352291200089529640993280) * e2 + (254281180651966702703031858611/107619020875203200984826050926080) * e3 + (-427350766013913850963411126501/107619020875203200984826050926080) * e4 + (-164035071867549344643943318147/29350642056873600268588922979840) * e5 + (122029171456489510243778912461/5929422637752242478502812723200) * e6 + (709917197799757911857007538929/5929422637752242478502812723200) * e7 + (506717002435727477313819197/1003440754081148727131245230080) * e8 + (-510810984243721135878693127/602064452448689236278747138048) * e9 + (-176859663241910019755967389/258699569411546156213524160880) * e10 + (-478819898391022759/1338015360698972144640) * e11 + (-893634983237464408718692973/6208789665877107749124579861120) * e12 + (-4381536985350539173523301829/9030966786730338544181207070720) * e13 + (-1368430585161399797041941119/1003440754081148727131245230080) * e14 + (499149402987861158448086433/2508601885202871817828113075200) * e15 + (-174683068944213304566292759/1724663796076974374756827739200) * e16 + (-260939629130474584971446333/3311354488467790799533109259264) * e17 + (-8428743887824861610391443759/49670317327016861992996638888960) * e18 + (-4968270635708715804433828163/20695965552923692497081932870400) * e19 + (-449656150466643087912300887/2508601885202871817828113075200) * e20 + (-1814673406398387799865091049/82783862211694769988327731481600) * e21 + (-44131913122023640664416891/10347982776461846248540966435200) * e22 + (-4210786227918538143031673623/31043948329385538745622899305600) * e23 + (-7760792538689674062002070083/27594620737231589996109243827200) * e24 + (-84300380008889921452977371/7884177353494739998888355379200) * e25 + (-5842002212286180282940484177/496703173270168619929966388889600) * e26 + (-2864309804155673733812110783/26142272277377295785787704678400) * e27 + (-21083444250026992192456108039/70957596181452659989995198412800) * e28 + (3930612771830329773117227857/11037848294892635998443697530880) * e29 + (-13137440735759453/92917733381873065600) * e30 + (-11005184693520680972037443929/33113544884677907995331092592640) * e31 + (506220619185776236514672131/342082075254937066067469964800) * e32 + (-891263524909204407833154603/1254300942601435908914056537600) * e33 + (1891444624662672407/743341867054984524800) * e34
  · linear_combination (709917197799757911857007538929/5929422637752242478502812723200) * e0 + (122029171456489510243778912461/5929422637752242478502812723200) * e1 + (-164035071867549344643943318147/29350642056873600268588922979840) * e2 + (-427350766013913850963411126501/107619020875203200984826050926080) * e3 + (254281180651966702703031858611/107619020875203200984826050926080) * e4 + (18973568762808063301792410631/9783547352291200089529640993280) * e5 + (-2740584507386042222824947161389/65223649015274667263530939955200) * e6 + (-14448076068173200010638418712721/65223649015274667263530939955200) * e7 + (-1368430585161399797041941119/1003440754081148727131245230080) * e8 + (-4381536985350539173523301829/9030966786730338544181207070720) * e9 + (-893634983237464408718692973/6208789665877107749124579861120) * e10 + (-478819898391022759/1338015360698972144640) * e11 + (-176859663241910019755967389/258699569411546156213524160880) * e12 + (-510810984243721135878693127/602064452448689236278747138048) * e13 + (506717002435727477313819197/1003440754081148727131245230080) * e14 + (-449656150466643087912300887/2508601885202871817828113075200) * e15 + (-4968270635708715804433828163/20695965552923692497081932870400) * e16 + (-8428743887824861610391443759/49670317327016861992996638888960) * e17 + (-260939629130474584971446333/3311354488467790799533109259264) * e18 + (-174683068944213304566292759/1724663796076974374756827739200) * e19 + (499149402987861158448086433/2508601885202871817828113075200) * e20 + (-7760792538689674062002070083/27594620737231589996109243827200) * e21 + (-4210786227918538143031673623/31043948329385538745622899305600) * e22 + (-44131913122023640664416891/10347982776461846248540966435200) * e23 + (-1814673406398387799865091049/82783862211694769988327731481600) * e24 + (-21083444250026992192456108039/70957596181452659989995198412800) * e25 + (-2864309804155673733812110783/26142272277377295785787704678400) * e26 + (-5842002212286180282940484177/496703173270168619929966388889600) * e27 + (-84300380008889921452977371/7884177353494739998888355379200) * e28 + (-11005184693520680972037443929/33113544884677907995331092592640) * e29 + (-13137440735759453/92917733381873065600) * e30 + (3930612771830329773117227857/11037848294892635998443697530880) * e31 + (-891263524909204407833154603/1254300942601435908914056537600) * e32 + (506220619185776236514672131/342082075254937066067469964800) * e33 + (1891444624662672407/743341867054984524800) * e34
  · linear_combination (54940952860758354021/14240865242527071948800) * e0 + (17408650986534356681/24597858146183124275200) * e1 + (1083414223060493147/13528821980400718351360) * e2 + (17486200361054531/386537770868591952896) * e3 + (17486200361054531/386537770868591952896) * e4 + (1083414223060493147/13528821980400718351360) * e5 + (17408650986534356681/24597858146183124275200) * e6 + (54940952860758354021/14240865242527071948800) * e7 + (16741173431326907/594673493643987619840) * e8 + (245354805346689267/4162714455507913338880) * e9 + (58079610240451897/1561017920815467502080) * e10 + (607243145807965069/18732215049785610024960) * e11 + (58079610240451897/1561017920815467502080) * e12 + (245354805346689267/4162714455507913338880) * e13 + (16741173431326907/594673493643987619840) * e14 + (-29866363752044577/10406786138769783347200) * e15 + (11633650775802789/743341867054984524800) * e16 + (209785161740608343/18732215049785610024960) * e17 + (209785161740608343/18732215049785610024960) * e18 + (11633650775802789/743341867054984524800) * e19 + (-29866363752044577/10406786138769783347200) * e20 + (12852479263163327/946071467160889395200) * e21 + (8475088067979023/1300848267346222918400) * e22 + (8475088067979023/1300848267346222918400) * e23 + (12852479263163327/946071467160889395200) * e24 + (2750370516477782557/187322150497856100249600) * e25 + (1100179680575337193/187322150497856100249600) * e26 + (1100179680575337193/187322150497856100249600) * e27 + (2750370516477782557/187322150497856100249600) * e28 + (8205858887736341/12488143366523740016640) * e29 + (558663364363259/40651508354569466200) * e30 + (8205858887736341/12488143366523740016640) * e31 + (-16388896635572651/650424133673111459200) * e32 + (-16388896635572651/650424133673111459200) * e33 + (-141024123883079581/2838214401482668185600) * e34
  · linear_combination (3445702638755686802992214987/28113641816928735889452991360) * e0 + (703652616296449868608375093/21085231362696551917089743520) * e1 + (208729354146266953562754805/67472740360628966134687179264) * e2 + (-40368072956570300138270603/67472740360628966134687179264) * e3 + (257454460265398184627984213/67472740360628966134687179264) * e4 + (548675647334196755669177729/67472740360628966134687179264) * e5 + (-654895567941875101975969279/61338854873299060122442890240) * e6 + (-24381178202226174105468327067/224909134535429887115623930880) * e7 + (-4565298101794631002545097/1853646713204092476227669760) * e8 + (-983855939208665808229453/2471528950938789968303559680) * e9 + (-34147218563407006294675/247152895093878996830355968) * e10 + (-279300980499907/1025299126972392448) * e11 + (-855026024664585721008759/1730070265657152977812491776) * e12 + (-324431948491915132256405/648776349621432366679684416) * e13 + (2643543849332029386743659/3460140531314305955624983552) * e14 + (-1634164929668425129848351/2471528950938789968303559680) * e15 + (-494076012755357473019731/2471528950938789968303559680) * e16 + (-4127583758969813919149/29268105997959354887805312) * e17 + (-819070669556194367894999/15570632390914376800312425984) * e18 + (-84269481425898191221339/3460140531314305955624983552) * e19 + (675525239788734030503699/2731689893142873122861829120) * e20 + (-2527942030773711085951013/7414586852816369904910679040) * e21 + (-323400561888436771261951/2780470069806138714341504640) * e22 + (38714310394490813891869/884695022211044136381387840) * e23 + (5155661500019776177501469/51902107969714589334374753280) * e24 + (-5489809054934981386323863/22243760558449109714732037120) * e25 + (-640898993701357637910409/7414586852816369904910679040) * e26 + (102877218808609890160711/2780470069806138714341504640) * e27 + (73702233429469066242983/926823356602046238113834880) * e28 + (-418688564522534898570619/1482917370563273980982135808) * e29 + (-53704262536569/1281623908715490560) * e30 + (21112471948165411319943/123576447546939498415177984) * e31 + (-372440193485743584220981/674053350256033627719152640) * e32 + (3917389991268980934292919/7414586852816369904910679040) * e33 + (1277221885598223/5126495634861962240) * e34
  · linear_combination (-23239040453371409934436707/1183732287028578353240125952) * e0 + (-2539689283115089118766542399/67472740360628966134687179264) * e1 + (-115565003593731226523417755/5622728363385747177890598272) * e2 + (-301991637124467572948353231/61850011997243218956796580992) * e3 + (148088163976890749101175393/185550035991729656870389742976) * e4 + (6509933153067918717998215/16868185090157241533671794816) * e5 + (-19340669648857245704521787/3212987636220426958794627584) * e6 + (-6788415504086634849106187/1183732287028578353240125952) * e7 + (233300528839375990498119/247152895093878996830355968) * e8 + (927305056401701918451263/741458685281636990491067904) * e9 + (1061472696451358124003337/1019505692262250861925218368) * e10 + (1951198357104877/2306923035687883008) * e11 + (6057779618438321846118443/7136539845835756033476528576) * e12 + (2168288645014661317456563/1730070265657152977812491776) * e13 + (6779086635307064011311681/1730070265657152977812491776) * e14 + (70053005240920132412543/370729342640818495245533952) * e15 + (838726510938019047935297/3398352307540836206417394560) * e16 + (318256715542876558653831/1359340923016334482566957824) * e17 + (8610169287217892658593603/28546159383343024133906114304) * e18 + (1958303115234869516533759/4757693230557170688984352384) * e19 + (2916316316019191995244513/2595105398485729466718737664) * e20 + (188943927731851277084361/1359340923016334482566957824) * e21 + (153038730796931503685803/6117034153573505171551310208) * e22 + (2601519733093759718180851/14273079691671512066953057152) * e23 + (16258955588420083867803781/28546159383343024133906114304) * e24 + (2009734300905731637429121/24468136614294020686205240832) * e25 + (38748841022240456751691/3004858882457160435148012032) * e26 + (7196465166577449516385201/57092318766686048267812228608) * e27 + (3212635330646691151176907/8156045538098006895401746944) * e28 + (-1834724753288655017374815/19030772922228682755937409536) * e29 + (16190445313259/128162390871549056) * e30 + (15615632719795234622552515/57092318766686048267812228608) * e31 + (-125045564278133433009805/216258783207144122226561472) * e32 + (117942763080872059861481/648776349621432366679684416) * e33 + (-477626211283147/256324781743098112) * e34
  · linear_combination (-242373855070935651927979651031/562272836338574717789059827200) * e0 + (-30849975249151688333485622219/562272836338574717789059827200) * e1 + (1019973120678168355288571053/42170462725393103834179487040) * e2 + (2550403847307001683680490307/231937544989662071087987178720) * e3 + (-1776136723918038484628947603/154625029993108047391991452480) * e4 + (-324133856339579693917483469/14056820908464367944726495680) * e5 + (56858708186709005918971779013/1686818509015724153367179481600) * e6 + (149348732381126089818184350339/562272836338574717789059827200) * e7 + (4776947736831132839927949/1235764475469394984151779840) * e8 + (-6025506577144348115462137/3707293426408184952455339520) * e9 + (-17079898949636195328452497/10195056922622508619252183680) * e10 + (-2689996338078749/2883653794609853760) * e11 + (-32765573516937224908978637/71365398458357560334765285760) * e12 + (-12490000996040491627222479/8650351328285764889062458880) * e13 + (-81349178094523337738126127/8650351328285764889062458880) * e14 + (501477589378120283231833/386176398584185932547431200) * e15 + (-980211760846991323369991/33983523075408362064173945600) * e16 + (-2084948238539777137878463/12234068307147010343102620416) * e17 + (-217063559477403517247151911/428192390750145362008591714560) * e18 + (-177160946231747803426599959/237884661527858534449217619200) * e19 + (-13400366121401145096839113/5406469580178603055664036800) * e20 + (27342352538001994143926009/50975284613112543096260918400) * e21 + (10880929623209637294057113/50975284613112543096260918400) * e22 + (-478127684951077924177811147/1070480976875363405021479286400) * e23 + (-151000297288263825311021639/118942330763929267224608809600) * e24 + (249637490498776445705435261/611703415357350517155131020800) * e25 + (107499736221863189103835649/611703415357350517155131020800) * e26 + (-10353177764494710228199879/32194916597755290376585843200) * e27 + (-188444394715814078575066283/203901138452450172385043673600) * e28 + (29944813947427741122359413/40780227690490034477008734720) * e29 + (-411070890148807/3204059771788726400) * e30 + (-41630152162721870370656617/40780227690490034477008734720) * e31 + (19158246934515285778378721/9268233566020462381138348800) * e32 + (-5967104380297882206837363/3089411188673487460379449600) * e33 + (4212618951439031/3204059771788726400) * e34
  · linear_combination (15836393805131782811373547309/562272836338574717789059827200) * e0 + (5780477012147308987766874251/1073429960282733552142750579200) * e1 + (57565429199776424539807273/2361545912622013814714051274240) * e2 + (-7775406767883306802423039/48194814543306404381919413760) * e3 + (105924039785139798918832463/337363701803144830673435896320) * e4 + (430371421622320841689799813/2361545912622013814714051274240) * e5 + (-45204349504755215493351273163/23615459126220138147140512742400) * e6 + (-5255101443512950205453041507/1124545672677149435578119654400) * e7 + (11521125657527649126701891/60552459298000354223437212160) * e8 + (64953253275500348757289429/363314755788002125340623272960) * e9 + (24244482601636392591749633/181657377894001062670311636480) * e10 + (30247654869768337/322969224996303621120) * e11 + (14848323756145997367600299/181657377894001062670311636480) * e12 + (27486473385906398754637741/181657377894001062670311636480) * e13 + (115254516903440844040434679/363314755788002125340623272960) * e14 + (3804059706633499781016683/95609146260000559300164019200) * e15 + (20258746388278815647816459/605524592980003542234372121600) * e16 + (1602155533932485401872049/54497213368200318801093490944) * e17 + (355381572550531885109863/9560914626000055930016401920) * e18 + (30081233102864139475851993/605524592980003542234372121600) * e19 + (1177906031433668392866839/605524592980003542234372121600) * e20 + (56005385950463443297561553/1816573778940010626703116364800) * e21 + (395313949834047423329321/42575947943906499063354289800) * e22 + (13508977806421222324004471/681215167102503985013668636800) * e23 + (71772648940596693481393073/1816573778940010626703116364800) * e24 + (6137698399133315280754493/259510539848572946671873766400) * e25 + (34865753068373148525519277/5449721336820031880109349094400) * e26 + (14311991146036692854994967/908286889470005313351558182400) * e27 + (5671858731328938086795669/129755269924286473335936883200) * e28 + (4276438953468480837911749/363314755788002125340623272960) * e29 + (122834798695871/6408119543577452800) * e30 + (7963287484920343129616467/181657377894001062670311636480) * e31 + (-33412412863783132399597849/1816573778940010626703116364800) * e32 + (9431891411997255052839931/165143070812728238791192396800) * e33 + (-938848964198147/25632478174309811200) * e34
  · linear_combination (-2280463571021432545761194521/5622728363385747177890598272) * e0 + (-142401013690006157809091155/2811364181692873588945299136) * e1 + (2338793164241613269439549665/67472740360628966134687179264) * e2 + (12290438372586025605873961507/742200143966918627481558971904) * e3 + (-4991536936231099936747465119/247400047988972875827186323968) * e4 + (-3181603011674314701692554075/67472740360628966134687179264) * e5 + (637370570923680631649866097/12267770974659812024488578048) * e6 + (24837459425375337569975079237/44981826907085977423124786176) * e7 + (8684085319229338923710823/865035132828576488906245888) * e8 + (17804559182136391466309639/10380421593942917866874950656) * e9 + (11524503346531609775661223/57092318766686048267812228608) * e10 + (41021347517233/44151637046658048) * e11 + (111795537638336294117460061/57092318766686048267812228608) * e12 + (165195994051374685609691/117959336294805884850851712) * e13 + (-31095572974414508438975097/3460140531314305955624983552) * e14 + (22554214445347633617655045/10380421593942917866874950656) * e15 + (176840549858347830149191213/190307729222286827559374095360) * e16 + (27230172146161394625216541/42819239075014536200859171456) * e17 + (9877098243449034284319607/171276956300058144803436685824) * e18 + (-10624062790741764792279837/38061545844457365511874819072) * e19 + (-9724598347433286527069693/3460140531314305955624983552) * e20 + (165431261325146904058268735/114184637533372096535624457216) * e21 + (386301212993542077359059/594711653819646336123044048) * e22 + (-22131295882759442327292931/42819239075014536200859171456) * e23 + (-51612057651432688679455211/38061545844457365511874819072) * e24 + (1060239042671620373073307/858531109273474410042289152) * e25 + (7422768019080471676360349/16312091076196013790803493888) * e26 + (-2623552510385092889216017/6117034153573505171551310208) * e27 + (-112860123517842125789579/107316388659184301255286144) * e28 + (9056054124411314339090625/5437363692065337930267831296) * e29 + (330588084059/13490777986478848) * e30 + (-5959325221605155448239705/4078022769049003447700873472) * e31 + (5456777729356975226746153/1482917370563273980982135808) * e32 + (-1733525407370444848404867/494305790187757993660711936) * e33 + (-3618576285163/53963111945915392) * e34
  · linear_combination (86030900960592456089589742981/48194814543306404381919413760) * e0 + (309105138181720696952157740869/1012091105409434492020307688960) * e1 + (-466932101273073673334800639/9200828230994859018366433536) * e2 + (-454690256521285001394128987/14458444362991921314575824128) * e3 + (67148059006906128754472747/1314404032999265574052347648) * e4 + (1050511190364244221121664921/9200828230994859018366433536) * e5 + (-13402953575382248337721529159/253022776352358623005076922240) * e6 + (-10488071959886795310716526731/12048703635826601095479853440) * e7 + (-24709916300282377206303841/1730070265657152977812491776) * e8 + (458833948856022465200591/117959336294805884850851712) * e9 + (3973738504242352426497569/865035132828576488906245888) * e10 + (9388351737172525/4613846071375766016) * e11 + (12748523226802098056635/865035132828576488906245888) * e12 + (1561694679509517550916813/471837345179223539403406848) * e13 + (5488703373597264633007975/216258783207144122226561472) * e14 + (-1665249847473726488667829/372503167246755425844794880) * e15 + (-3477148349233763163652871/8650351328285764889062458880) * e16 + (4463136211230657238668959/23355948586371565200468638976) * e17 + (37750823142963423516571/27937737543506656938359616) * e18 + (17053020810479205483538787/8650351328285764889062458880) * e19 + (41306251995487792500514709/7077560177688353091051102720) * e20 + (-173298251966506538829168089/77853161954571884001562129920) * e21 + (-27333715187138435115728123/29194935732964456500585798720) * e22 + (20192821803166122461912411/14597467866482228250292899360) * e23 + (270362751581306990318882311/77853161954571884001562129920) * e24 + (-1670198216146191710974907/926823356602046238113834880) * e25 + (-43843345018023402662403599/58389871465928913001171597440) * e26 + (236276094992272491126003589/233559485863715652004686389760) * e27 + (2800878622214813136191831/1011080025384050441578728960) * e28 + (-5058170712268144709131499/1946329048864297100039053248) * e29 + (129615353710453/640811954357745280) * e30 + (57434987530668397830052373/15570632390914376800312425984) * e31 + (-46111687155181289663466223/7077560177688353091051102720) * e32 + (57059512413911598087448247/7077560177688353091051102720) * e33 + (5029975620656959/2563247817430981120) * e34
  · linear_combination (-67123443030069251181096923771/562272836338574717789059827200) * e0 + (-5566223567890978060249251467/153347137183247650306107225600) * e1 + (-4076668819158222746271962791/337363701803144830673435896320) * e2 + (-14443075991518008168749180093/3711000719834593137407794859520) * e3 + (-931829987076298639276453717/3711000719834593137407794859520) * e4 + (117978059817361602547988749/337363701803144830673435896320) * e5 + (-73997410923876526212038370079/3373637018031448306734358963200) * e6 + (-146221838087442725335736203697/1124545672677149435578119654400) * e7 + (-29410964800312749960316887/8650351328285764889062458880) * e8 + (-6404565922196936363880613/4718373451792235394034068480) * e9 + (-234776707935744344030246101/285461593833430241339061143040) * e10 + (-168757109322751/220758185233290240) * e11 + (-36884706284199505909332449/40780227690490034477008734720) * e12 + (-1049401273943571284908187/741458685281636990491067904) * e13 + (5227230404326400189690303/2471528950938789968303559680) * e14 + (-205871861449317010056803159/259510539848572946671873766400) * e15 + (-363645210095097068463098663/951538646111434137796870476800) * e16 + (-25442483268147345431929207/85638478150029072401718342912) * e17 + (-29793829650087697345660481/122340683071470103431026204160) * e18 + (-41447782698296874599314843/135934092301633448256695782400) * e19 + (14752805262829868280163801/12357644754693949841517798400) * e20 + (-1426609573243302453216440861/2854615938334302413390611430400) * e21 + (-186691478219279774510587357/1070480976875363405021479286400) * e22 + (-1137630071123202893262817/19115731729917203661097844400) * e23 + (36533041743971268455857157/407802276904900344770087347200) * e24 + (-25262845472373345603185917/64389833195510580753171686400) * e25 + (-361988608321415956059567583/2854615938334302413390611430400) * e26 + (-211379450593650374175542687/4281923907501453620085917145600) * e27 + (-1447239943601502877663237/10731638865918430125528614400) * e28 + (-224530495456642543652512213/570923187666860482678122286080) * e29 + (-53914689980871/337269449661971200) * e30 + (-3474855793821132454171343/95153864611143413779687047680) * e31 + (-157042775184565846429766617/259510539848572946671873766400) * e32 + (95088057676495661817745753/259510539848572946671873766400) * e33 + (679786506455297/1349077798647884800) * e34
  · linear_combination (-98178154224479878112559601183/281136418169287358894529913600) * e0 + (-23971190452022171355710937997/281136418169287358894529913600) * e1 + (-3622056438266074886904087991/337363701803144830673435896320) * e2 + (-1405442944878412353694697237/3711000719834593137407794859520) * e3 + (-16717022015570355591717883573/3711000719834593137407794859520) * e4 + (-5761638161879799104306211193/1012091105409434492020307688960) * e5 + (1018393743115591472584304903/43813467766642185801744921600) * e6 + (14117321546463357315572222223/102231424788831766870738150400) * e7 + (-30409047678269628659095/15447055943367437301897248) * e8 + (-2183770228988262239321617/2471528950938789968303559680) * e9 + (-1718034128626880892749473/2718681846032668965133915648) * e10 + (-10106397959163751/46138460713757660160) * e11 + (65989473666436318708727911/856384781500290724017183429120) * e12 + (-776130197107275986215043/38926580977285942000781064960) * e13 + (-19537632271161607779869589/17300702656571529778124917760) * e14 + (-5257588640609299679793379/12357644754693949841517798400) * e15 + (-2781989021816961218684133/135934092301633448256695782400) * e16 + (-1224649923323167447625191/15292585383933762928878275520) * e17 + (-102925094713395700720515077/856384781500290724017183429120) * e18 + (5646909009930308600869117/2854615938334302413390611430400) * e19 + (3749804793840568800954087/86503513282857648890624588800) * e20 + (-22185781778087640089994203/407802276904900344770087347200) * e21 + (182519635245279379873181/6371910576639067887032614800) * e22 + (64617784431813977934079333/1070480976875363405021479286400) * e23 + (142449374657906580249968193/951538646111434137796870476800) * e24 + (1729702716967520241306049/407802276904900344770087347200) * e25 + (24002793814685344456395101/407802276904900344770087347200) * e26 + (1616117672290509301387853/16097458298877645188292921600) * e27 + (14832873608692264887997981/101950569226225086192521836800) * e28 + (-10468199767927283393510563/27186818460326689651339156480) * e29 + (1025276646542221/6408119543577452800) * e30 + (-1661197486345574680485839/5097528461311254309626091840) * e31 + (-4533767543707496004102041/3370266751280168138595763200) * e32 + (-17522656959656344564059247/12357644754693949841517798400) * e33 + (-185801482284198797/25632478174309811200) * e34
  · linear_combination (-14121989736785814872196354781/51115712394415883435369075200) * e0 + (-3773471444190301977771637607/153347137183247650306107225600) * e1 + (30528610298204713410113920117/1012091105409434492020307688960) * e2 + (9948438332960836665284504425/742200143966918627481558971904) * e3 + (-3309248199565662472031210149/247400047988972875827186323968) * e4 + (-516375042997724093611463801/16064938181102134793973137920) * e5 + (6317215792681981253755495049/177559843054286752986018892800) * e6 + (421797494163120742793426573733/1124545672677149435578119654400) * e7 + (71969473202974618585727289/8650351328285764889062458880) * e8 + (156391917953516332427163017/155706323909143768003124259840) * e9 + (25874580518609932165261703/856384781500290724017183429120) * e10 + (26705001417029999/46138460713757660160) * e11 + (121828829212110279535479397/95153864611143413779687047680) * e12 + (5404457871142235583445807/5190210796971458933437475328) * e13 + (-146754322992472302043183837/17300702656571529778124917760) * e14 + (186479932977907087372335117/86503513282857648890624588800) * e15 + (1811785093582518595278115997/2854615938334302413390611430400) * e16 + (162185859562952815298624653/428192390750145362008591714560) * e17 + (4544768904021456075045457/285461593833430241339061143040) * e18 + (-62943734725774496336622331/951538646111434137796870476800) * e19 + (-226334413516569623810970463/86503513282857648890624588800) * e20 + (3540203471941472877914939869/2854615938334302413390611430400) * e21 + (56223005297278226779944457/118942330763929267224608809600) * e22 + (-16185489932411968367819237/66905061054710212813842455400) * e23 + (-777032265289810836935602657/951538646111434137796870476800) * e24 + (1239024320124832437072963667/1223406830714701034310262041600) * e25 + (442035458572294546553117783/1223406830714701034310262041600) * e26 + (-10395728975100902292662829/67967046150816724128347891200) * e27 + (-75325129831464071860525363/203901138452450172385043673600) * e28 + (108218460314484555670410671/81560455380980068954017469440) * e29 + (1357104750050661/6408119543577452800) * e30 + (-32854939170248281949416507/40780227690490034477008734720) * e31 + (109250442746127557901103079/37072934264081849524553395200) * e32 + (-2921928910944798228175367/1123422250426722712865254400) * e33 + (-10193201691800627/25632478174309811200) * e34
  · linear_combination (43552670551602516596143941377/281136418169287358894529913600) * e0 + (547692983824623287277696523/25557856197207941717684537600) * e1 + (-270970085838051121749986153/28113641816928735889452991360) * e2 + (-411872337863019082826114197/84340925450786207668358974080) * e3 + (7858701236320857823944651/1479665358785722941550157440) * e4 + (322191189152529418560061257/28113641816928735889452991360) * e5 + (-704949653997274710552591253/38336784295811912576526806400) * e6 + (-22096043047392969674652249759/140568209084643679447264956800) * e7 + (-1563446292720825326670803/617882237734697492075889920) * e8 + (-74556132750390530615449/648776349621432366679684416) * e9 + (362005088420294076772451/2162587832071441222265614720) * e10 + (-8137737049602373/80742306249075905280) * e11 + (-507236547606436629343253/1297552699242864733359368832) * e12 + (-964733771723280930020473/4325175664142882444531229440) * e13 + (1181444108008756351197775/432517566414288244453122944) * e14 + (-13997735141293554288047807/21625878320714412222656147200) * e15 + (-570531862272053966410147/3089411188673487460379449600) * e16 + (-657691749719301777853981/6487763496214323666796844160) * e17 + (174273171208443609148129/4865822622160742750097633120) * e18 + (142202484871081367904391/1965988938246764747514195200) * e19 + (15967523142233368575267793/21625878320714412222656147200) * e20 + (-24857553203141867761366309/64877634962143236667968441600) * e21 + (-1659108010059943104343483/10812939160357206111328073600) * e22 + (9708535220913332852284493/97316452443214855001952662400) * e23 + (6204523150045506996950057/21625878320714412222656147200) * e24 + (-31528388043082066093510417/97316452443214855001952662400) * e25 + (-11560413101102252201691533/97316452443214855001952662400) * e26 + (12213238789240533578385179/194632904886429710003905324800) * e27 + (4201581019647113133834519/21625878320714412222656147200) * e28 + (-153117943024687215145919/341461236642859140357728640) * e29 + (-1395865633438379/22428418402521084800) * e30 + (5651888313322135018049603/12975526992428647333593688320) * e31 + (-68577228467315291393476993/64877634962143236667968441600) * e32 + (26168284652838595369445479/21625878320714412222656147200) * e33 + (6322721981614447/12233682765011500800) * e34
  · linear_combination (-5255101443512950205453041507/1124545672677149435578119654400) * e0 + (-45204349504755215493351273163/23615459126220138147140512742400) * e1 + (430371421622320841689799813/2361545912622013814714051274240) * e2 + (105924039785139798918832463/337363701803144830673435896320) * e3 + (-7775406767883306802423039/48194814543306404381919413760) * e4 + (57565429199776424539807273/2361545912622013814714051274240) * e5 + (5780477012147308987766874251/1073429960282733552142750579200) * e6 + (15836393805131782811373547309/562272836338574717789059827200) * e7 + (115254516903440844040434679/363314755788002125340623272960) * e8 + (27486473385906398754637741/181657377894001062670311636480) * e9 + (14848323756145997367600299/181657377894001062670311636480) * e10 + (30247654869768337/322969224996303621120) * e11 + (24244482601636392591749633/181657377894001062670311636480) * e12 + (64953253275500348757289429/363314755788002125340623272960) * e13 + (11521125657527649126701891/60552459298000354223437212160) * e14 + (1177906031433668392866839/605524592980003542234372121600) * e15 + (30081233102864139475851993/605524592980003542234372121600) * e16 + (355381572550531885109863/9560914626000055930016401920) * e17 + (1602155533932485401872049/54497213368200318801093490944) * e18 + (20258746388278815647816459/605524592980003542234372121600) * e19 + (3804059706633499781016683/95609146260000559300164019200) * e20 + (71772648940596693481393073/1816573778940010626703116364800) * e21 + (13508977806421222324004471/681215167102503985013668636800) * e22 + (395313949834047423329321/42575947943906499063354289800) * e23 + (56005385950463443297561553/1816573778940010626703116364800) * e24 + (5671858731328938086795669/129755269924286473335936883200) * e25 + (14311991146036692854994967/908286889470005313351558182400) * e26 + (34865753068373148525519277/5449721336820031880109349094400) * e27 + (6137698399133315280754493/259510539848572946671873766400) * e28 + (7963287484920343129616467/181657377894001062670311636480) * e29 + (122834798695871/6408119543577452800) * e30 + (4276438953468480837911749/363314755788002125340623272960) * e31 + (9431891411997255052839931/165143070812728238791192396800) * e32 + (-33412412863783132399597849/1816573778940010626703116364800) * e33 + (-938848964198147/25632478174309811200) * e34
  · linear_combination (149348732381126089818184350339/562272836338574717789059827200) * e0 + (56858708186709005918971779013/1686818509015724153367179481600) * e1 + (-324133856339579693917483469/14056820908464367944726495680) * e2 + (-1776136723918038484628947603/154625029993108047391991452480) * e3 + (2550403847307001683680490307/231937544989662071087987178720) * e4 + (1019973120678168355288571053/42170462725393103834179487040) * e5 + (-30849975249151688333485622219/562272836338574717789059827200) * e6 + (-242373855070935651927979651031/562272836338574717789059827200) * e7 + (-81349178094523337738126127/8650351328285764889062458880) * e8 + (-12490000996040491627222479/8650351328285764889062458880) * e9 + (-32765573516937224908978637/71365398458357560334765285760) * e10 + (-2689996338078749/2883653794609853760) * e11 + (-17079898949636195328452497/10195056922622508619252183680) * e12 + (-6025506577144348115462137/3707293426408184952455339520) * e13 + (4776947736831132839927949/1235764475469394984151779840) * e14 + (-13400366121401145096839113/5406469580178603055664036800) * e15 + (-177160946231747803426599959/237884661527858534449217619200) * e16 + (-217063559477403517247151911/428192390750145362008591714560) * e17 + (-2084948238539777137878463/12234068307147010343102620416) * e18 + (-980211760846991323369991/33983523075408362064173945600) * e19 + (501477589378120283231833/386176398584185932547431200) * e20 + (-151000297288263825311021639/118942330763929267224608809600) * e21 + (-478127684951077924177811147/1070480976875363405021479286400) * e22 + (10880929623209637294057113/50975284613112543096260918400) * e23 + (27342352538001994143926009/50975284613112543096260918400) * e24 + (-188444394715814078575066283/203901138452450172385043673600) * e25 + (-10353177764494710228199879/32194916597755290376585843200) * e26 + (107499736221863189103835649/611703415357350517155131020800) * e27 + (249637490498776445705435261/611703415357350517155131020800) * e28 + (-41630152162721870370656617/40780227690490034477008734720) * e29 + (-411070890148807/3204059771788726400) * e30 + (29944813947427741122359413/40780227690490034477008734720) * e31 + (-5967104380297882206837363/3089411188673487460379449600) * e32 + (19158246934515285778378721/9268233566020462381138348800) * e33 + (4212618951439031/3204059771788726400) * e34
  · linear_combination (-6788415504086634849106187/1183732287028578353240125952) * e0 + (-19340669648857245704521787/3212987636220426958794627584) * e1 + (6509933153067918717998215/16868185090157241533671794816) * e2 + (148088163976890749101175393/185550035991729656870389742976) * e3 + (-301991637124467572948353231/61850011997243218956796580992) * e4 + (-115565003593731226523417755/5622728363385747177890598272) * e5 + (-2539689283115089118766542399/67472740360628966134687179264) * e6 + (-23239040453371409934436707/1183732287028578353240125952) * e7 + (6779086635307064011311681/1730070265657152977812491776) * e8 + (2168288645014661317456563/1730070265657152977812491776) * e9 + (6057779618438321846118443/7136539845835756033476528576) * e10 + (1951198357104877/2306923035687883008) * e11 + (1061472696451358124003337/1019505692262250861925218368) * e12 + (927305056401701918451263/741458685281636990491067904) * e13 + (233300528839375990498119/247152895093878996830355968) * e14 + (2916316316019191995244513/2595105398485729466718737664) * e15 + (1958303115234869516533759/4757693230557170688984352384) * e16 + (8610169287217892658593603/28546159383343024133906114304) * e17 + (318256715542876558653831/1359340923016334482566957824) * e18 + (838726510938019047935297/3398352307540836206417394560) * e19 + (70053005240920132412543/370729342640818495245533952) * e20 + (16258955588420083867803781/28546159383343024133906114304) * e21 + (2601519733093759718180851/14273079691671512066953057152) * e22 + (153038730796931503685803/6117034153573505171551310208) * e23 + (188943927731851277084361/1359340923016334482566957824) * e24 + (3212635330646691151176907/8156045538098006895401746944) * e25 + (7196465166577449516385201/57092318766686048267812228608) * e26 + (38748841022240456751691/3004858882457160435148012032) * e27 + (2009734300905731637429121/24468136614294020686205240832) * e28 + (15615632719795234622552515/57092318766686048267812228608) * e29 + (16190445313259/128162390871549056) * e30 + (-1834724753288655017374815/19030772922228682755937409536) * e31 + (117942763080872059861481/648776349621432366679684416) * e32 + (-125045564278133433009805/216258783207144122226561472) * e33 + (-477626211283147/256324781743098112) * e34
  · linear_combination (-24381178202226174105468327067/224909134535429887115623930880) * e0 + (-654895567941875101975969279/61338854873299060122442890240) * e1 + (548675647334196755669177729/67472740360628966134687179264) * e2 + (257454460265398184627984213/67472740360628966134687179264) * e3 + (-40368072956570300138270603/67472740360628966134687179264) * e4 + (208729354146266953562754805/67472740360628966134687179264) * e5 + (703652616296449868608375093/21085231362696551917089743520) * e6 + (3445702638755686802992214987/28113641816928735889452991360) * e7 + (2643543849332029386743659/3460140531314305955624983552) * e8 + (-324431948491915132256405/648776349621432366679684416) * e9 + (-855026024664585721008759/1730070265657152977812491776) * e10 + (-279300980499907/1025299126972392448) * e11 + (-34147218563407006294675/247152895093878996830355968) * e12 + (-983855939208665808229453/2471528950938789968303559680) * e13 + (-4565298101794631002545097/1853646713204092476227669760) * e14 + (675525239788734030503699/2731689893142873122861829120) * e15 + (-84269481425898191221339/3460140531314305955624983552) * e16 + (-819070669556194367894999/15570632390914376800312425984) * e17 + (-4127583758969813919149/29268105997959354887805312) * e18 + (-494076012755357473019731/2471528950938789968303559680) * e19 + (-1634164929668425129848351/2471528950938789968303559680) * e20 + (5155661500019776177501469/51902107969714589334374753280) * e21 + (38714310394490813891869/884695022211044136381387840) * e22 + (-323400561888436771261951/2780470069806138714341504640) * e23 + (-2527942030773711085951013/7414586852816369904910679040) * e24 + (73702233429469066242983/926823356602046238113834880) * e25 + (102877218808609890160711/2780470069806138714341504640) * e26 + (-640898993701357637910409/7414586852816369904910679040) * e27 + (-5489809054934981386323863/22243760558449109714732037120) * e28 + (21112471948165411319943/123576447546939498415177984) * e29 + (-53704262536569/1281623908715490560) * e30 + (-418688564522534898570619/1482917370563273980982135808) * e31 + (3917389991268980934292919/7414586852816369904910679040) * e32 + (-372440193485743584220981/674053350256033627719152640) * e33 + (1277221885598223/5126495634861962240) * e34
  · linear_combination (-146221838087442725335736203697/1124545672677149435578119654400) * e0 + (-73997410923876526212038370079/3373637018031448306734358963200) * e1 + (117978059817361602547988749/337363701803144830673435896320) * e2 + (-931829987076298639276453717/3711000719834593137407794859520) * e3 + (-14443075991518008168749180093/3711000719834593137407794859520) * e4 + (-4076668819158222746271962791/337363701803144830673435896320) * e5 + (-5566223567890978060249251467/153347137183247650306107225600) * e6 + (-67123443030069251181096923771/562272836338574717789059827200) * e7 + (5227230404326400189690303/2471528950938789968303559680) * e8 + (-1049401273943571284908187/741458685281636990491067904) * e9 + (-36884706284199505909332449/40780227690490034477008734720) * e10 + (-168757109322751/220758185233290240) * e11 + (-234776707935744344030246101/285461593833430241339061143040) * e12 + (-6404565922196936363880613/4718373451792235394034068480) * e13 + (-29410964800312749960316887/8650351328285764889062458880) * e14 + (14752805262829868280163801/12357644754693949841517798400) * e15 + (-41447782698296874599314843/135934092301633448256695782400) * e16 + (-29793829650087697345660481/122340683071470103431026204160) * e17 + (-25442483268147345431929207/85638478150029072401718342912) * e18 + (-363645210095097068463098663/951538646111434137796870476800) * e19 + (-205871861449317010056803159/259510539848572946671873766400) * e20 + (36533041743971268455857157/407802276904900344770087347200) * e21 + (-1137630071123202893262817/19115731729917203661097844400) * e22 + (-186691478219279774510587357/1070480976875363405021479286400) * e23 + (-1426609573243302453216440861/2854615938334302413390611430400) * e24 + (-1447239943601502877663237/10731638865918430125528614400) * e25 + (-211379450593650374175542687/4281923907501453620085917145600) * e26 + (-361988608321415956059567583/2854615938334302413390611430400) * e27 + (-25262845472373345603185917/64389833195510580753171686400) * e28 + (-3474855793821132454171343/95153864611143413779687047680) * e29 + (-53914689980871/337269449661971200) * e30 + (-224530495456642543652512213/570923187666860482678122286080) * e31 + (95088057676495661817745753/259510539848572946671873766400) * e32 + (-157042775184565846429766617/259510539848572946671873766400) * e33 + (679786506455297/1349077798647884800) * e34
  · linear_combination (-10488071959886795310716526731/12048703635826601095479853440) * e0 + (-13402953575382248337721529159/253022776352358623005076922240) * e1 + (1050511190364244221121664921/9200828230994859018366433536) * e2 + (67148059006906128754472747/1314404032999265574052347648) * e3 + (-454690256521285001394128987/14458444362991921314575824128) * e4 + (-466932101273073673334800639/9200828230994859018366433536) * e5 + (309105138181720696952157740869/1012091105409434492020307688960) * e6 + (86030900960592456089589742981/48194814543306404381919413760) * e7 + (5488703373597264633007975/216258783207144122226561472) * e8 + (1561694679509517550916813/471837345179223539403406848) * e9 + (12748523226802098056635/865035132828576488906245888) * e10 + (9388351737172525/4613846071375766016) * e11 + (3973738504242352426497569/865035132828576488906245888) * e12 + (458833948856022465200591/117959336294805884850851712) * e13 + (-24709916300282377206303841/1730070265657152977812491776) * e14 + (41306251995487792500514709/7077560177688353091051102720) * e15 + (17053020810479205483538787/8650351328285764889062458880) * e16 + (37750823142963423516571/27937737543506656938359616) * e17 + (4463136211230657238668959/23355948586371565200468638976) * e18 + (-3477148349233763163652871/8650351328285764889062458880) * e19 + (-1665249847473726488667829/372503167246755425844794880) * e20 + (270362751581306990318882311/77853161954571884001562129920) * e21 + (20192821803166122461912411/14597467866482228250292899360) * e22 + (-27333715187138435115728123/29194935732964456500585798720) * e23 + (-173298251966506538829168089/77853161954571884001562129920) * e24 + (2800878622214813136191831/1011080025384050441578728960) * e25 + (236276094992272491126003589/233559485863715652004686389760) * e26 + (-43843345018023402662403599/58389871465928913001171597440) * e27 + (-1670198216146191710974907/926823356602046238113834880) * e28 + (57434987530668397830052373/15570632390914376800312425984) * e29 + (129615353710453/640811954357745280) * e30 + (-5058170712268144709131499/1946329048864297100039053248) * e31 + (57059512413911598087448247/7077560177688353091051102720) * e32 + (-46111687155181289663466223/7077560177688353091051102720) * e33 + (5029975620656959/2563247817430981120) * e34
  · linear_combination (24837459425375337569975079237/44981826907085977423124786176) * e0 + (637370570923680631649866097/12267770974659812024488578048) * e1 + (-3181603011674314701692554075/67472740360628966134687179264) * e2 + (-4991536936231099936747465119/247400047988972875827186323968) * e3 + (12290438372586025605873961507/742200143966918627481558971904) * e4 + (2338793164241613269439549665/67472740360628966134687179264) * e5 + (-142401013690006157809091155/2811364181692873588945299136) * e6 + (-2280463571021432545761194521/5622728363385747177890598272) * e7 + (-31095572974414508438975097/3460140531314305955624983552) * e8 + (165195994051374685609691/117959336294805884850851712) * e9 + (111795537638336294117460061/57092318766686048267812228608) * e10 + (41021347517233/44151637046658048) * e11 + (11524503346531609775661223/57092318766686048267812228608) * e12 + (17804559182136391466309639/10380421593942917866874950656) * e13 + (8684085319229338923710823/865035132828576488906245888) * e14 + (-9724598347433286527069693/3460140531314305955624983552) * e15 + (-10624062790741764792279837/38061545844457365511874819072) * e16 + (9877098243449034284319607/171276956300058144803436685824) * e17 + (27230172146161394625216541/42819239075014536200859171456) * e18 + (176840549858347830149191213/190307729222286827559374095360) * e19 + (22554214445347633617655045/10380421593942917866874950656) * e20 + (-51612057651432688679455211/38061545844457365511874819072) * e21 + (-22131295882759442327292931/42819239075014536200859171456) * e22 + (386301212993542077359059/594711653819646336123044048) * e23 + (165431261325146904058268735/114184637533372096535624457216) * e24 + (-112860123517842125789579/107316388659184301255286144) * e25 + (-2623552510385092889216017/6117034153573505171551310208) * e26 + (7422768019080471676360349/16312091076196013790803493888) * e27 + (1060239042671620373073307/858531109273474410042289152) * e28 + (-5959325221605155448239705/4078022769049003447700873472) * e29 + (330588084059/13490777986478848) * e30 + (9056054124411314339090625/5437363692065337930267831296) * e31 + (-1733525407370444848404867/494305790187757993660711936) * e32 + (5456777729356975226746153/1482917370563273980982135808) * e33 + (-3618576285163/53963111945915392) * e34
  · linear_combination (421797494163120742793426573733/1124545672677149435578119654400) * e0 + (6317215792681981253755495049/177559843054286752986018892800) * e1 + (-516375042997724093611463801/16064938181102134793973137920) * e2 + (-3309248199565662472031210149/247400047988972875827186323968) * e3 + (9948438332960836665284504425/742200143966918627481558971904) * e4 + (30528610298204713410113920117/1012091105409434492020307688960) * e5 + (-3773471444190301977771637607/153347137183247650306107225600) * e6 + (-14121989736785814872196354781/51115712394415883435369075200) * e7 + (-146754322992472302043183837/17300702656571529778124917760) * e8 + (5404457871142235583445807/5190210796971458933437475328) * e9 + (121828829212110279535479397/95153864611143413779687047680) * e10 + (26705001417029999/46138460713757660160) * e11 + (25874580518609932165261703/856384781500290724017183429120) * e12 + (156391917953516332427163017/155706323909143768003124259840) * e13 + (71969473202974618585727289/8650351328285764889062458880) * e14 + (-226334413516569623810970463/86503513282857648890624588800) * e15 + (-62943734725774496336622331/951538646111434137796870476800) * e16 + (4544768904021456075045457/285461593833430241339061143040) * e17 + (162185859562952815298624653/428192390750145362008591714560) * e18 + (1811785093582518595278115997/2854615938334302413390611430400) * e19 + (186479932977907087372335117/86503513282857648890624588800) * e20 + (-777032265289810836935602657/951538646111434137796870476800) * e21 + (-16185489932411968367819237/66905061054710212813842455400) * e22 + (56223005297278226779944457/118942330763929267224608809600) * e23 + (3540203471941472877914939869/2854615938334302413390611430400) * e24 + (-75325129831464071860525363/203901138452450172385043673600) * e25 + (-10395728975100902292662829/67967046150816724128347891200) * e26 + (442035458572294546553117783/1223406830714701034310262041600) * e27 + (1239024320124832437072963667/1223406830714701034310262041600) * e28 + (-32854939170248281949416507/40780227690490034477008734720) * e29 + (1357104750050661/6408119543577452800) * e30 + (108218460314484555670410671/81560455380980068954017469440) * e31 + (-2921928910944798228175367/1123422250426722712865254400) * e32 + (109250442746127557901103079/37072934264081849524553395200) * e33 + (-10193201691800627/25632478174309811200) * e34
  · linear_combination (14117321546463357315572222223/102231424788831766870738150400) * e0 + (1018393743115591472584304903/43813467766642185801744921600) * e1 + (-5761638161879799104306211193/1012091105409434492020307688960) * e2 + (-16717022015570355591717883573/3711000719834593137407794859520) * e3 + (-1405442944878412353694697237/3711000719834593137407794859520) * e4 + (-3622056438266074886904087991/337363701803144830673435896320) * e5 + (-23971190452022171355710937997/281136418169287358894529913600) * e6 + (-98178154224479878112559601183/281136418169287358894529913600) * e7 + (-19537632271161607779869589/17300702656571529778124917760) * e8 + (-776130197107275986215043/38926580977285942000781064960) * e9 + (65989473666436318708727911/856384781500290724017183429120) * e10 + (-10106397959163751/46138460713757660160) * e11 + (-1718034128626880892749473/2718681846032668965133915648) * e12 + (-2183770228988262239321617/2471528950938789968303559680) * e13 + (-30409047678269628659095/15447055943367437301897248) * e14 + (3749804793840568800954087/86503513282857648890624588800) * e15 + (5646909009930308600869117/2854615938334302413390611430400) * e16 + (-102925094713395700720515077/856384781500290724017183429120) * e17 + (-1224649923323167447625191/15292585383933762928878275520) * e18 + (-2781989021816961218684133/135934092301633448256695782400) * e19 + (-5257588640609299679793379/12357644754693949841517798400) * e20 + (142449374657906580249968193/951538646111434137796870476800) * e21 + (64617784431813977934079333/1070480976875363405021479286400) * e22 + (182519635245279379873181/6371910576639067887032614800) * e23 + (-22185781778087640089994203/407802276904900344770087347200) * e24 + (14832873608692264887997981/101950569226225086192521836800) * e25 + (1616117672290509301387853/16097458298877645188292921600) * e26 + (24002793814685344456395101/407802276904900344770087347200) * e27 + (1729702716967520241306049/407802276904900344770087347200) * e28 + (-1661197486345574680485839/5097528461311254309626091840) * e29 + (1025276646542221/6408119543577452800) * e30 + (-10468199767927283393510563/27186818460326689651339156480) * e31 + (-17522656959656344564059247/12357644754693949841517798400) * e32 + (-4533767543707496004102041/3370266751280168138595763200) * e33 + (-185801482284198797/25632478174309811200) * e34
  · linear_combination (-22096043047392969674652249759/140568209084643679447264956800) * e0 + (-704949653997274710552591253/38336784295811912576526806400) * e1 + (322191189152529418560061257/28113641816928735889452991360) * e2 + (7858701236320857823944651/1479665358785722941550157440) * e3 + (-411872337863019082826114197/84340925450786207668358974080) * e4 + (-270970085838051121749986153/28113641816928735889452991360) * e5 + (547692983824623287277696523/25557856197207941717684537600) * e6 + (43552670551602516596143941377/281136418169287358894529913600) * e7 + (1181444108008756351197775/432517566414288244453122944) * e8 + (-964733771723280930020473/4325175664142882444531229440) * e9 + (-507236547606436629343253/1297552699242864733359368832) * e10 + (-8137737049602373/80742306249075905280) * e11 + (362005088420294076772451/2162587832071441222265614720) * e12 + (-74556132750390530615449/648776349621432366679684416) * e13 + (-1563446292720825326670803/617882237734697492075889920) * e14 + (15967523142233368575267793/21625878320714412222656147200) * e15 + (142202484871081367904391/1965988938246764747514195200) * e16 + (174273171208443609148129/4865822622160742750097633120) * e17 + (-657691749719301777853981/6487763496214323666796844160) * e18 + (-570531862272053966410147/3089411188673487460379449600) * e19 + (-13997735141293554288047807/21625878320714412222656147200) * e20 + (6204523150045506996950057/21625878320714412222656147200) * e21 + (9708535220913332852284493/97316452443214855001952662400) * e22 + (-1659108010059943104343483/10812939160357206111328073600) * e23 + (-24857553203141867761366309/64877634962143236667968441600) * e24 + (4201581019647113133834519/21625878320714412222656147200) * e25 + (12213238789240533578385179/194632904886429710003905324800) * e26 + (-11560413101102252201691533/97316452443214855001952662400) * e27 + (-31528388043082066093510417/97316452443214855001952662400) * e28 + (5651888313322135018049603/12975526992428647333593688320) * e29 + (-1395865633438379/22428418402521084800) * e30 + (-153117943024687215145919/341461236642859140357728640) * e31 + (26168284652838595369445479/21625878320714412222656147200) * e32 + (-68577228467315291393476993/64877634962143236667968441600) * e33 + (6322721981614447/12233682765011500800) * e34

end Mo488270

namespace Mo488270.Geo

open scoped Topology BigOperators ContDiff Matrix

noncomputable section

variable {n : ℕ}

/-- entrywise derivative of a matrix function -/
def dm (i : Fin n) (M : Coefficients n) (z : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => coordDeriv i (fun w => M w a b) z

/-- entrywise smoothness at a point -/
def SM (M : Coefficients n) (z : E n) : Prop := ∀ a b, ContDiffAt ℝ ∞ (fun w => M w a b) z

theorem SM.da {M : Coefficients n} {z : E n} (h : SM M z) (a b) : DifferentiableAt ℝ (fun w => M w a b) z :=
  (h a b).differentiableAt (by simp)

theorem SM.ev {M : Coefficients n} {z : E n} (h : SM M z) : ∀ᶠ w in 𝓝 z, ∀ a b, DifferentiableAt ℝ (fun w => M w a b) w := by
  refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
  filter_upwards [((h a b).of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)] with w hw
  exact hw.differentiableAt (by simp)

theorem cd_smooth {f : E n → ℝ} {z : E n} (h : ContDiffAt ℝ ∞ f z) (i : Fin n) : ContDiffAt ℝ ∞ (coordDeriv i f) z :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem SM.dm {M : Coefficients n} {z : E n} (h : SM M z) (i : Fin n) : SM (dm i M) z := fun a b => cd_smooth (h a b) i

theorem SM.add {M N : Coefficients n} {z : E n} (h : SM M z) (h' : SM N z) : SM (fun w => M w + N w) z :=
  fun a b => (h a b).add (h' a b)

theorem SM.mul {M N : Coefficients n} {z : E n} (h : SM M z) (h' : SM N z) : SM (fun w => M w * N w) z := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun c _ => (h a c).mul (h' c b)

theorem cd_mul {f g : E n → ℝ} {z : E n} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    coordDeriv i (fun w => f w * g w) z = coordDeriv i f z * g z + f z * coordDeriv i g z := by
  have h : HasFDerivAt (fun w => f w * g w) _ z := hf.hasFDerivAt.mul hg.hasFDerivAt
  simp only [coordDeriv]; rw [h.fderiv]; simp; ring

theorem cd_add {f g : E n → ℝ} {z : E n} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin n) :
    coordDeriv i (fun w => f w + g w) z = coordDeriv i f z + coordDeriv i g z := by
  have h : HasFDerivAt (fun w => f w + g w) _ z := hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [coordDeriv]; rw [h.fderiv]; simp

theorem cd_sum {ι : Type*} {s : Finset ι} {f : ι → E n → ℝ} {z : E n} (hf : ∀ c, DifferentiableAt ℝ (f c) z) (i : Fin n) :
    coordDeriv i (fun w => ∑ c ∈ s, f c w) z = ∑ c ∈ s, coordDeriv i (f c) z := by
  have h : HasFDerivAt (fun w => ∑ c ∈ s, f c w) (∑ c ∈ s, fderiv ℝ (f c) z) z :=
    HasFDerivAt.fun_sum fun c _ => (hf c).hasFDerivAt
  simp only [coordDeriv]; rw [h.fderiv]; simp

theorem cd_congr {f g : E n → ℝ} {z : E n} (h : f =ᶠ[𝓝 z] g) (i : Fin n) : coordDeriv i f z = coordDeriv i g z := by
  simp only [coordDeriv]; rw [h.fderiv_eq]

theorem dm_congr {M N : Coefficients n} {z : E n} (h : M =ᶠ[𝓝 z] N) (i : Fin n) : dm i M z = dm i N z := by
  ext a b
  exact cd_congr (h.mono fun w hw => by simp only [hw]) i

theorem dm_add {M N : Coefficients n} {z : E n} (h : SM M z) (h' : SM N z) (i : Fin n) :
    dm i (fun w => M w + N w) z = dm i M z + dm i N z := by
  ext a b
  exact cd_add (h.da a b) (h'.da a b) i

theorem dm_mul {M N : Coefficients n} {z : E n} (h : SM M z) (h' : SM N z) (i : Fin n) :
    dm i (fun w => M w * N w) z = dm i M z * N z + M z * dm i N z := by
  ext a b
  simp only [dm, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [cd_sum (f := fun c w => M w a c * N w c b) (fun c => (h.da a c).fun_mul (h'.da c b)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => cd_mul (h.da a c) (h'.da c b) i

theorem cd_comm {f : E n → ℝ} {z : E n} (h : ContDiffAt ℝ ∞ f z) (i j : Fin n) :
    coordDeriv i (coordDeriv j f) z = coordDeriv j (coordDeriv i f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e : ∀ i j : Fin n, coordDeriv i (coordDeriv j f) z =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    have : HasFDerivAt (coordDeriv j f) _ z := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) z)
    rw [coordDeriv, this.fderiv]; simp
  rw [e, e]
  exact (h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- chain rule -/
theorem cd_comp {S : E n → ℝ} {y : E n → E n} {z : E n} (hS : DifferentiableAt ℝ S (y z)) (hy : DifferentiableAt ℝ y z)
    (i : Fin n) : coordDeriv i (fun w => S (y w)) z = ∑ e, coordDeriv i (fun w => y w e) z * coordDeriv e S (y z) := by
  have h : HasFDerivAt (fun w => S (y w)) _ z := hS.hasFDerivAt.comp z hy.hasFDerivAt
  have h2 : ∀ e, coordDeriv i (fun w => y w e) z = (fderiv ℝ y z (EuclideanSpace.single i 1)) e := by
    intro e
    have := (EuclideanSpace.proj e : E n →L[ℝ] ℝ).hasFDerivAt.comp z hy.hasFDerivAt
    rw [coordDeriv]
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) this.fderiv
  rw [coordDeriv, h.fderiv]
  simp only [h2]
  simp only [coordDeriv, ContinuousLinearMap.comp_apply]
  generalize fderiv ℝ y z (EuclideanSpace.single i 1) = v
  conv_lhs => rw [show v = ∑ e, v e • EuclideanSpace.single e (1 : ℝ) by ext k; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum]

/-- the matrix of Christoffel symbols in direction `i` -/
def Ga (G : Coefficients n) (i : Fin n) (z : E n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => christoffel G z a i b

/-- connection matrices of the metric `S • 1` -/
def B (S : E n → ℝ) (e : Fin n) (v : E n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun c d =>
  (1 / (2 * S v)) * (coordDeriv e S v * (if c = d then 1 else 0) + (if c = e then 1 else 0) * coordDeriv d S v -
    coordDeriv c S v * (if d = e then 1 else 0))

/-- Jacobian matrix -/
def Ja (y : E n → E n) (w : E n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun c i => coordDeriv i (fun w => y w c) w

/-- its pulled back form -/
def A (S : E n → ℝ) (y : E n → E n) (i : Fin n) (w : E n) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ e, Ja y w e i • B S e (y w)

theorem Ga_eq {G : Coefficients n} {y : E n → E n} {S : E n → ℝ} {z : E n}
    (hG : ∀ᶠ w in 𝓝 z, G w = S (y w) • ((Ja y w)ᵀ * Ja y w))
    (hy : ContDiffAt ℝ ∞ y z) (hS : DifferentiableAt ℝ S (y z)) (hS0 : S (y z) ≠ 0)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K * Ja y z = 1) (j : Fin n) :
    Ga G j z = K * (dm j (Ja y) z + A S y j z * Ja y z) := by
  have hyc : ∀ c, ContDiffAt ℝ ∞ (fun w => y w c) z := fun c => by
    exact (EuclideanSpace.proj c : E n →L[ℝ] ℝ).contDiff.contDiffAt.comp z hy
  have hyd : DifferentiableAt ℝ y z := hy.differentiableAt (by simp)
  have hK' := mul_eq_one_comm.1 hK
  have hKJ : ∀ c d, ∑ b, Ja y z c b * K b d = if c = d then 1 else 0 := by
    intro c d
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hK' c) d
  have h1 := christoffel_frame (G := G) (J := fun c i => coordDeriv i (fun w => y w c)) (s := fun w => S (y w)) (z := z)
    (by filter_upwards [hG] with w hw i j; simp [hw, Matrix.mul_apply, Ja])
    (hS.comp z hyd) (fun c i => (cd_smooth (hyc c) i).differentiableAt (by simp)) hS0
    (fun c i j => cd_comm (hyc c) i j) K hK
  have ht : ∀ c, ∑ b, K b c * coordDeriv b (fun w => S (y w)) z = coordDeriv c S (y z) := by
    intro c
    simp_rw [cd_comp hS hyd, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ e, ∑ b, K b c * (coordDeriv b (fun w => y w e) z * coordDeriv e S (y z)) = (if e = c then 1 else 0) * coordDeriv e S (y z) := by
      intro e
      rw [← hKJ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by simp only [Ja, Matrix.of_apply]; ring
    simp [this]
  ext a b
  rw [Ga, Matrix.of_apply, h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [Matrix.add_apply]
  congr 1
  rw [ht, Matrix.mul_apply, cd_comp hS hyd, cd_comp hS hyd]
  simp only [A, Matrix.sum_apply, Matrix.smul_apply, B, Matrix.of_apply, smul_eq_mul]
  have e1 : ∀ d, ∑ e, Ja y z e j * (1 / (2 * S (y z)) * (coordDeriv e S (y z) * (if c = d then 1 else 0) +
      (if c = e then 1 else 0) * coordDeriv d S (y z) - coordDeriv c S (y z) * (if d = e then 1 else 0))) =
      1 / (2 * S (y z)) * ((∑ e, Ja y z e j * coordDeriv e S (y z)) * (if c = d then 1 else 0) + Ja y z c j * coordDeriv d S (y z)
        - coordDeriv c S (y z) * Ja y z d j) := by
    intro d
    have : ∀ e, Ja y z e j * (1 / (2 * S (y z)) * (coordDeriv e S (y z) * (if c = d then 1 else 0) +
      (if c = e then 1 else 0) * coordDeriv d S (y z) - coordDeriv c S (y z) * (if d = e then 1 else 0))) =
      1 / (2 * S (y z)) * (Ja y z e j * coordDeriv e S (y z) * (if c = d then 1 else 0) + (if c = e then Ja y z e j else 0) * coordDeriv d S (y z)
        - coordDeriv c S (y z) * (if d = e then Ja y z e j else 0)) := by
      intro e; split_ifs <;> ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp
  simp only [e1]
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Ja, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have c1 : ∑ d, coordDeriv d S (y z) * coordDeriv b (fun w => y w d) z =
      ∑ d, coordDeriv b (fun w => y w d) z * coordDeriv d S (y z) := Finset.sum_congr rfl fun d _ => mul_comm _ _
  rw [c1]
  ring

theorem noncomm {R : Type*} [Ring R] {K J Ji Jj Jij Ai Aj Aij Aji : R} (h : J * K = 1) :
    (-(K * Ji * K) * (Jj + Aj * J) + K * (Jij + (Aij * J + Aj * Ji))) - (-(K * Jj * K) * (Ji + Ai * J) + K * (Jij + (Aji * J + Ai * Jj)))
      + (K * (Ji + Ai * J) * (K * (Jj + Aj * J)) - K * (Jj + Aj * J) * (K * (Ji + Ai * J))) =
    K * (Aij - Aji + (Ai * Aj - Aj * Ai)) * J := by
  have h' : ∀ x, J * (K * x) = x := fun x => by rw [← mul_assoc, h, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc, h']
  abel

end

end Mo488270.Geo

namespace Mo488270.Geo

open scoped Topology BigOperators ContDiff Matrix

noncomputable section

variable {n : ℕ}

def curvature {n : ℕ} (G : Coefficients n) (z : E n) (a i j b : Fin n) : ℝ :=
  coordDeriv i (fun y => christoffel G y a j b) z -
    coordDeriv j (fun y => christoffel G y a i b) z +
    ∑ d, (christoffel G z a i d * christoffel G z d j b -
      christoffel G z a j d * christoffel G z d i b)

def scalarCurvature {n : ℕ} (G : Coefficients n) (z : E n) : ℝ :=
  ∑ j : Fin n, ∑ b : Fin n, ((G z)⁻¹) j b * (∑ i : Fin n, curvature G z i i j b)

theorem curvature_eq (G : Coefficients n) (z : E n) (a i j b : Fin n) :
    curvature G z a i j b = (dm i (Ga G j) z - dm j (Ga G i) z + (Ga G i z * Ga G j z - Ga G j z * Ga G i z)) a b := by
  simp only [curvature, Finset.sum_sub_distrib]
  rfl

theorem det_smooth {M : Coefficients n} {z : E n} (h : SM M z) : ContDiffAt ℝ ∞ (fun w => (M w).det) z := by
  simp only [Matrix.det_apply]
  exact ContDiffAt.sum fun σ _ => (contDiffAt_prod fun i _ => h _ _).const_smul _

theorem SM.inv {M : Coefficients n} {z : E n} (h : SM M z) (h0 : (M z).det ≠ 0) : SM (fun w => (M w)⁻¹) z := by
  intro a b
  have h1 : SM (fun w => (M w).updateRow b (Pi.single a 1)) z := by
    intro i j
    by_cases hi : i = b
    · subst hi; simpa using contDiffAt_const
    · simpa [Matrix.updateRow_ne hi] using h i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  exact ((det_smooth h).inv h0).mul (det_smooth h1)

theorem SM.B {S : E n → ℝ} {v : E n} (hS : ContDiffAt ℝ ∞ S v) (h0 : S v ≠ 0) (e : Fin n) : SM (B S e) v := by
  intro c d
  have := (contDiffAt_const (c := (1 : ℝ))).div ((contDiffAt_const (c := (2 : ℝ))).mul hS) (mul_ne_zero two_ne_zero h0)
  exact this.mul ((((cd_smooth hS e).mul contDiffAt_const).add (contDiffAt_const.mul (cd_smooth hS d))).sub
    ((cd_smooth hS c).mul contDiffAt_const))

theorem comp_smooth {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) (c : Fin n) : ContDiffAt ℝ ∞ (fun w => y w c) z := by
  exact (EuclideanSpace.proj c : E n →L[ℝ] ℝ).contDiff.contDiffAt.comp z hy

theorem SM.Ja {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) : SM (Ja y) z :=
  fun c i => cd_smooth (comp_smooth hy c) i

theorem SM.A {S : E n → ℝ} {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) (hS : ContDiffAt ℝ ∞ S (y z)) (h0 : S (y z) ≠ 0)
    (i : Fin n) : SM (A S y i) z := by
  intro c d
  simp only [Geo.A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiffAt.sum fun e _ => (SM.Ja hy e i).mul ((SM.B hS h0 e c d).comp z hy)

theorem dm_A {S : E n → ℝ} {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) (hS : ContDiffAt ℝ ∞ S (y z)) (h0 : S (y z) ≠ 0)
    (i j : Fin n) : dm i (A S y j) z = ∑ e, (dm i (Ja y) z e j • B S e (y z) + Ja y z e j • ∑ f, Ja y z f i • dm f (B S e) (y z)) := by
  have hd : DifferentiableAt ℝ y z := hy.differentiableAt (by simp)
  ext c d
  simp only [dm, Geo.A, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.of_apply]
  have hB : ∀ e, DifferentiableAt ℝ (fun w => B S e (y w) c d) z := fun e => ((SM.B hS h0 e).da c d).comp z hd
  rw [cd_sum (f := fun e w => Ja y w e j * B S e (y w) c d) (fun e => ((SM.Ja hy).da e j).fun_mul (hB e))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cd_mul ((SM.Ja hy).da e j) (hB e), cd_comp (S := fun v => B S e v c d) ((SM.B hS h0 e).da c d) hd]
  rfl

/-- curvature of the metric `S • 1` as a matrix valued 2-form -/
def W (S : E n → ℝ) (f e : Fin n) (v : E n) : Matrix (Fin n) (Fin n) ℝ :=
  dm f (B S e) v - dm e (B S f) v + (B S f v * B S e v - B S e v * B S f v)

theorem dm_Ja_symm {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) (i j e : Fin n) :
    dm i (Ja y) z e j = dm j (Ja y) z e i := cd_comm (comp_smooth hy e) i j

theorem dm_dm_Ja {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) (i j : Fin n) :
    dm i (dm j (Ja y)) z = dm j (dm i (Ja y)) z := by
  ext e k
  exact cd_comm (cd_smooth (comp_smooth hy e) k) i j

theorem A_form {S : E n → ℝ} {y : E n → E n} {z : E n} (hy : ContDiffAt ℝ ∞ y z) (hS : ContDiffAt ℝ ∞ S (y z)) (h0 : S (y z) ≠ 0)
    (i j : Fin n) : dm i (A S y j) z - dm j (A S y i) z + (A S y i z * A S y j z - A S y j z * A S y i z) =
      ∑ f, ∑ e, (Ja y z f i * Ja y z e j) • W S f e (y z) := by
  have h1 : ∀ i j, A S y i z * A S y j z = ∑ f, ∑ e, (Ja y z f i * Ja y z e j) • (B S f (y z) * B S e (y z)) := by
    intro i j
    simp only [Geo.A, Finset.sum_mul_sum, smul_mul_smul_comm]
  have h2 : ∀ i j, dm i (A S y j) z = ∑ e, dm i (Ja y) z e j • B S e (y z) + ∑ f, ∑ e, (Ja y z f i * Ja y z e j) • dm f (B S e) (y z) := by
    intro i j
    rw [dm_A hy hS h0, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [smul_smul, mul_comm]
  have h3 : ∀ X : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∑ f, ∑ e, (Ja y z f j * Ja y z e i) • X f e =
      ∑ f, ∑ e, (Ja y z f i * Ja y z e j) • X e f := by
    intro X
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by rw [mul_comm]
  rw [h1, h1, h2 i j, h2 j i, h3, h3 (fun f e => B S f (y z) * B S e (y z))]
  simp only [dm_Ja_symm hy j i, W, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- curvature is natural: gauge form -/
theorem curvature_frame {G : Coefficients n} {y : E n → E n} {S : E n → ℝ} {z : E n}
    (hG : ∀ᶠ w in 𝓝 z, G w = S (y w) • ((Ja y w)ᵀ * Ja y w))
    (hy : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ y w) (hS : ∀ᶠ v in 𝓝 (y z), ContDiffAt ℝ ∞ S v) (hS0 : S (y z) ≠ 0)
    (hJ : (Ja y z).det ≠ 0) (a i j b : Fin n) :
    curvature G z a i j b = ((Ja y z)⁻¹ * (∑ f, ∑ e, (Ja y z f i * Ja y z e j) • W S f e (y z)) * Ja y z) a b := by
  have hyz := hy.self_of_nhds
  have hSz := hS.self_of_nhds
  have sJ : SM (Ja y) z := SM.Ja hyz
  have sK : SM (fun w => (Ja y w)⁻¹) z := sJ.inv hJ
  have hne : ∀ᶠ w in 𝓝 z, (Ja y w).det ≠ 0 := (det_smooth sJ).continuousAt.eventually_ne hJ
  have hSy : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ S (y w) := hyz.continuousAt.eventually hS
  have hSn : ∀ᶠ w in 𝓝 z, S (y w) ≠ 0 := (hSz.continuousAt.comp hyz.continuousAt).eventually_ne hS0
  have hGa : ∀ j, Ga G j =ᶠ[𝓝 z] fun w => (Ja y w)⁻¹ * (dm j (Ja y) w + A S y j w * Ja y w) := by
    intro j
    filter_upwards [hG.eventually_nhds, hy, hSy, hSn, hne] with w h1 h2 h3 h4 h5
    exact Ga_eq h1 h2 (h3.differentiableAt (by simp)) h4 (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h5)) j
  have hKJ : (Ja y z)⁻¹ * Ja y z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hJ)
  have hJK : Ja y z * (Ja y z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ)
  have dK : ∀ i, dm i (fun w => (Ja y w)⁻¹) z = -((Ja y z)⁻¹ * dm i (Ja y) z * (Ja y z)⁻¹) := by
    intro i
    have h1 := dm_mul sK sJ i
    have h2 : dm i (fun w => (Ja y w)⁻¹ * Ja y w) z = 0 := by
      have : (fun w => (Ja y w)⁻¹ * Ja y w) =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [hne] with w hw using Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hw)
      rw [dm_congr this]
      ext a b
      simp [dm, coordDeriv]
    rw [h2] at h1
    have h3 := congrArg (· * (Ja y z)⁻¹) h1
    simp only [zero_mul, add_mul, mul_assoc, hJK, mul_one] at h3
    rw [mul_assoc]
    exact eq_neg_of_add_eq_zero_left h3.symm
  have dG : ∀ i j, dm i (Ga G j) z = -((Ja y z)⁻¹ * dm i (Ja y) z * (Ja y z)⁻¹) * (dm j (Ja y) z + A S y j z * Ja y z) +
      (Ja y z)⁻¹ * (dm i (dm j (Ja y)) z + (dm i (A S y j) z * Ja y z + A S y j z * dm i (Ja y) z)) := by
    intro i j
    have sA := SM.A hyz hSz hS0 j
    rw [dm_congr (hGa j), dm_mul sK ((sJ.dm j).add (sA.mul sJ)), dK, dm_add (sJ.dm j) (sA.mul sJ), dm_mul sA sJ]
  rw [curvature_eq, dG, dG, (hGa i).self_of_nhds, (hGa j).self_of_nhds, dm_dm_Ja hyz j i, noncomm hJK, A_form hyz hSz hS0]

end

end Mo488270.Geo

namespace Mo488270.Geo

open scoped Topology BigOperators ContDiff Matrix

noncomputable section

theorem trace_step (K J : Matrix (Fin 3) (Fin 3) ℝ) (hJK : J * K = 1) (X : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ j, ∑ b, (K * Kᵀ) j b * ∑ i, (K * (∑ f, ∑ e, (J f i * J e j) • X f e) * J) i b = ∑ c, ∑ e, X c e c e := by
  have h : ∀ f c, ∑ i, J f i * K i c = if f = c then 1 else 0 := by
    intro f c; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJK f) c
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin 3) (Fin 3) ℝ, ∀ e d, V e d = ∑ c, X c e c d := ⟨Matrix.of fun e d => ∑ c, X c e c d, fun _ _ => rfl⟩
  have h1 : ∀ j b, ∑ i, (K * (∑ f, ∑ e, (J f i * J e j) • X f e) * J) i b = (Jᵀ * V * J) j b := by
    intro j b
    have e1 : ∀ i, (K * (∑ f, ∑ e, (J f i * J e j) • X f e) * J) i b =
        ∑ f, ∑ c, (J f i * K i c) * ∑ e, ∑ d, J e j * X f e c d * J d b := by
      intro i
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ f, ∑ i, ∑ c, (J f i * K i c) * ∑ e, ∑ d, J e j * X f e c d * J d b = ∑ e, ∑ d, J e j * X f e f d * J d b := by
      intro f
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h]
      simp
    rw [Finset.sum_congr rfl fun f _ => e2 f]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [hV, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm (f := fun d e => ∑ c, J e j * X c e c d * J d b)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
  simp only [h1]
  have h2 : ∑ j, ∑ b, (K * Kᵀ) j b * (Jᵀ * V * J) j b = Matrix.trace ((K * Kᵀ)ᵀ * (Jᵀ * V * J)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := (K * Kᵀ)ᵀ), Matrix.transpose_apply (K * Kᵀ)]
    rw [Finset.sum_comm]
  have h3 : (K * Kᵀ)ᵀ * (Jᵀ * V * J) = K * (V * J) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc K * Kᵀ * (Jᵀ * V * J) = K * ((Kᵀ * Jᵀ) * (V * J)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.transpose_mul, hJK, Matrix.transpose_one, Matrix.one_mul]
  rw [h2, h3, Matrix.trace_mul_comm, Matrix.mul_assoc, hJK, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag, hV]
  rw [Finset.sum_comm]

theorem cd_B {n : ℕ} {S : E n → ℝ} {v : E n} (hS : ContDiffAt ℝ ∞ S v) (h0 : S v ≠ 0) (f e c d : Fin n) :
    dm f (B S e) v c d = -coordDeriv f S v / (2 * S v ^ 2) * (coordDeriv e S v * (if c = d then 1 else 0) +
      (if c = e then 1 else 0) * coordDeriv d S v - coordDeriv c S v * (if d = e then 1 else 0)) +
      (1 / (2 * S v)) * (coordDeriv f (coordDeriv e S) v * (if c = d then 1 else 0) +
      (if c = e then 1 else 0) * coordDeriv f (coordDeriv d S) v - coordDeriv f (coordDeriv c S) v * (if d = e then 1 else 0)) := by
  have h1 : ∀ i, HasFDerivAt (coordDeriv i S) (fderiv ℝ (coordDeriv i S) v) v :=
    fun i => ((cd_smooth hS i).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt S (fderiv ℝ S v) v := (hS.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun w => (2 * S w)⁻¹) _ v := (hasDerivAt_inv (mul_ne_zero two_ne_zero h0)).comp_hasFDerivAt v (hs.const_mul 2)
  have h3 := h2.mul ((((h1 e).mul_const (if c = d then (1 : ℝ) else 0)).add ((h1 d).const_mul (if c = e then (1 : ℝ) else 0))).sub
    ((h1 c).mul_const (if d = e then (1 : ℝ) else 0)))
  have e1 : (fun w => B S e w c d) = fun w => (2 * S w)⁻¹ * (coordDeriv e S w * (if c = d then 1 else 0) +
      (if c = e then 1 else 0) * coordDeriv d S w - coordDeriv c S w * (if d = e then 1 else 0)) := by
    funext w; simp [B]
  rw [dm, Matrix.of_apply, e1, coordDeriv]
  refine (congrArg (fun L => L (EuclideanSpace.single f 1)) h3.fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, ← coordDeriv.eq_1]
  field_simp
  ring

/-- scalar curvature of a conformally flat metric in three dimensions, in arbitrary coordinates -/
theorem scalar_frame {G : Coefficients 3} {y : E 3 → E 3} {S : E 3 → ℝ} {z : E 3}
    (hG : ∀ᶠ w in 𝓝 z, G w = S (y w) • ((Ja y w)ᵀ * Ja y w))
    (hy : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ y w) (hS : ∀ᶠ v in 𝓝 (y z), ContDiffAt ℝ ∞ S v) (hS0 : S (y z) ≠ 0)
    (hJ : (Ja y z).det ≠ 0) :
    scalarCurvature G z = -2 * (∑ c, coordDeriv c (coordDeriv c S) (y z)) / S (y z) ^ 2 +
      3 / 2 * (∑ c, coordDeriv c S (y z) ^ 2) / S (y z) ^ 3 := by
  have hJK : Ja y z * (Ja y z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ)
  have hinv : (G z)⁻¹ = (S (y z))⁻¹ • ((Ja y z)⁻¹ * ((Ja y z)⁻¹)ᵀ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hG.self_of_nhds, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hS0, one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (Ja y z)ᵀ, ← Matrix.transpose_mul, hJK, Matrix.transpose_one, Matrix.one_mul,
      mul_eq_one_comm.1 hJK]
  have h1 : scalarCurvature G z = (S (y z))⁻¹ * ∑ c, ∑ e, W S c e (y z) c e := by
    rw [← trace_step _ _ hJK (fun f e => W S f e (y z)), scalarCurvature, hinv]
    simp only [curvature_frame hG hy hS hS0 hJ, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  rw [h1]
  have hSz := hS.self_of_nhds
  simp only [W, Matrix.add_apply, Matrix.sub_apply, cd_B hSz hS0, Matrix.mul_apply, B, Matrix.of_apply]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, if_true, if_false, mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub]
  field_simp
  ring

end

end Mo488270.Geo

namespace Mo488270

open MvPowerSeries Finset
open scoped ContDiff Topology

noncomputable section

/-- monomial function -/
def mv (k : Fin 3 →₀ ℕ) (x : E3) : ℝ := ∏ i, x i ^ k i

/-- the sum of a power series -/
def ev (a : PS) (x : E3) : ℝ := ∑' k, coeff k a * mv k x

/-- absolute convergence on the ball of radius `r` -/
def Cv (r : ℝ) (a : PS) : Prop := ∀ s, 0 ≤ s → s < r → Summable fun k : Fin 3 →₀ ℕ => |coeff k a| * s ^ k.degree

theorem mv_add (k l : Fin 3 →₀ ℕ) (x : E3) : mv (k + l) x = mv k x * mv l x := by
  simp [mv, pow_add, Finset.prod_mul_distrib]

theorem mv_le (k : Fin 3 →₀ ℕ) {x : E3} {s : ℝ} (hx : ‖x‖ ≤ s) : |mv k x| ≤ s ^ k.degree := by
  rw [mv, Finset.abs_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le x i).trans hx) _

theorem Cv.summable_norm {r : ℝ} {a : PS} (h : Cv r a) {x : E3} (hx : ‖x‖ < r) : Summable fun k => ‖coeff k a * mv k x‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (h ‖x‖ (norm_nonneg _) hx)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (mv_le k le_rfl) (abs_nonneg _)

theorem Cv.add {r : ℝ} {a b : PS} (ha : Cv r a) (hb : Cv r b) : Cv r (a + b) := by
  intro s h0 h1
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) ((ha s h0 h1).add (hb s h0 h1))
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem ev_add {r : ℝ} {a b : PS} (ha : Cv r a) (hb : Cv r b) {x : E3} (hx : ‖x‖ < r) : ev (a + b) x = ev a x + ev b x := by
  rw [ev, ev, ev, ← (ha.summable_norm hx).of_norm.tsum_add (hb.summable_norm hx).of_norm]
  simp only [map_add, add_mul]

theorem sum_anti {f g : (Fin 3 →₀ ℕ) → ℝ} (hf : Summable fun k => ‖f k‖) (hg : Summable fun k => ‖g k‖) :
    Summable (fun k => ∑ p ∈ antidiagonal k, f p.1 * g p.2) ∧ (∑' k, f k) * (∑' k, g k) = ∑' k, ∑ p ∈ antidiagonal k, f p.1 * g p.2 :=
  ⟨summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hf hg),
    hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm (summable_mul_of_summable_norm hf hg)⟩

theorem Cv.mul {r : ℝ} {a b : PS} (ha : Cv r a) (hb : Cv r b) : Cv r (a * b) := by
  intro s h0 h1
  have h2 := (sum_anti (ha s h0 h1).norm (hb s h0 h1).norm).1
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h2
  have h3 : |coeff k (a * b)| ≤ ∑ p ∈ antidiagonal k, |coeff p.1 a * coeff p.2 b| := by
    rw [coeff_mul]; exact Finset.abs_sum_le_sum_abs _ _
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h4 : k.degree = p.1.degree + p.2.degree := by rw [← mem_antidiagonal.1 hp, map_add]
  rw [h4, pow_add, abs_mul]
  ring

theorem ev_mul {r : ℝ} {a b : PS} (ha : Cv r a) (hb : Cv r b) {x : E3} (hx : ‖x‖ < r) : ev (a * b) x = ev a x * ev b x := by
  have h2 := (sum_anti (ha.summable_norm hx) (hb.summable_norm hx)).2
  refine Eq.trans ?_ h2.symm
  refine tsum_congr fun k => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h4 : mv k x = mv p.1 x * mv p.2 x := by rw [← mem_antidiagonal.1 hp, mv_add]
  rw [h4]
  ring

theorem Cv.C (r c : ℝ) : Cv r (C c : PS) := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  rw [coeff_C, if_neg (by simpa using hk)]; simp

theorem ev_C (c : ℝ) (x : E3) : ev (C c : PS) x = c := by
  rw [ev, tsum_eq_single 0 fun k hk => by rw [coeff_C, if_neg hk]; simp]
  simp [mv]

theorem ev_zero (a : PS) : ev a 0 = constantCoeff a := by
  rw [ev, tsum_eq_single 0]
  · simp [mv]
  · intro k hk
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h; push Not at h; exact hk (Finsupp.ext h)
    rw [mv, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

theorem pow_gap {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ t) (n : ℕ) : ((n : ℝ) + 1) * s ^ n * (t - s) ≤ t ^ (n + 1) := by
  have : ((n : ℝ) + 1) * s ^ n * (t - s) ≤ t ^ (n + 1) - s ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 0 ≤ ((n : ℝ) + 1) * s ^ n * (t - s) := by have := sub_nonneg.2 h1; positivity
      have h3 : t ^ (n + 1 + 1) - s ^ (n + 1 + 1) = t * (t ^ (n + 1) - s ^ (n + 1)) + (t - s) * s ^ (n + 1) := by ring
      have h4 : s * (((n : ℝ) + 1) * s ^ n * (t - s)) ≤ t * (t ^ (n + 1) - s ^ (n + 1)) :=
        mul_le_mul h1 ih h2 (h0.trans h1)
      rw [h3]; push_cast
      calc ((n : ℝ) + 1 + 1) * s ^ (n + 1) * (t - s) = s * (((n : ℝ) + 1) * s ^ n * (t - s)) + (t - s) * s ^ (n + 1) := by ring
        _ ≤ _ := by linarith
  have h5 : 0 ≤ s ^ (n + 1) := by positivity
  linarith

/-- the derived series of absolute values -/
theorem Cv.deg {r : ℝ} {a : PS} (ha : Cv r a) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < r) :
    Summable fun k : Fin 3 →₀ ℕ => |coeff k a| * (k.degree * s ^ (k.degree - 1)) := by
  obtain ⟨t, h2, h3⟩ := exists_between h1
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) ((ha t (h0.trans h2.le) h3).mul_left (t - s)⁻¹)
  have h4 : 0 < t - s := sub_pos.2 h2
  rw [show (t - s)⁻¹ * (|coeff k a| * t ^ k.degree) = |coeff k a| * ((t - s)⁻¹ * t ^ k.degree) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [inv_mul_eq_div, le_div_iff₀ h4]
  rcases hk : k.degree with _ | n
  · simp
  · simpa using pow_gap h0 h2.le n

theorem mv_deriv (k : Fin 3 →₀ ℕ) (x : E3) : HasFDerivAt (mv k)
    (∑ i, (k i * mv (k - Finsupp.single i 1) x) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) x := by
  have h : ∀ i, HasFDerivAt (fun x : E3 => x i ^ k i) ((k i * x i ^ (k i - 1)) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) x := by
    intro i
    simpa using ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow (k i)
  have h2 := ((h 0).mul (h 1)).mul (h 2)
  have e : mv k = fun x : E3 => x 0 ^ k 0 * x 1 ^ k 1 * x 2 ^ k 2 := by funext x; simp [mv, Fin.prod_univ_three]
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp [mv, Fin.prod_univ_three, Fin.sum_univ_three]
  ring

theorem Cv.pderiv {r : ℝ} {a : PS} (ha : Cv r a) (i : Fin 3) : Cv r (pderiv ℝ i a) := by
  intro s h0 h1
  have h2 := (ha.deg h0 h1).comp_injective (add_left_injective (Finsupp.single i 1))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h2
  have h3 : k i ≤ k.degree := by rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (f := fun j => k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h4 : (k i : ℝ) ≤ k.degree := by exact_mod_cast h3
  simp only [Function.comp, coeff_pderiv, map_add, Finsupp.degree_single, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k i : ℝ) + 1), mul_assoc]
  gcongr

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset
open scoped ContDiff Topology

noncomputable section

theorem clm_ext {L M : E3 →L[ℝ] ℝ} (h : ∀ i, L (EuclideanSpace.single i 1) = M (EuclideanSpace.single i 1)) : L = M := by
  ext v
  have e : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]; simp only [map_sum, map_smul, h]

theorem ev_deriv {r : ℝ} {a : PS} (ha : Cv r a) {x : E3} (hx : ‖x‖ < r) : HasFDerivAt (ev a)
    (∑ i, ev (MvPowerSeries.pderiv ℝ i a) x • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) x := by
  obtain ⟨s, h1, h2⟩ := exists_between hx
  have h0 : 0 ≤ s := (norm_nonneg x).trans h1.le
  have hr : (0 : ℝ) < r := lt_of_le_of_lt h0 h2
  have hpos : 0 < s := lt_of_le_of_lt (norm_nonneg x) h1
  have hproj : ∀ i, ‖(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖ ≤ 1 := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using PiLp.norm_apply_le v i
  have hb : ∀ (k : Fin 3 →₀ ℕ) (y : E3), y ∈ Metric.ball (0 : E3) s →
      ‖coeff k a • ∑ i, (k i * mv (k - Finsupp.single i 1) y) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖ ≤
        |coeff k a| * (k.degree * s ^ (k.degree - 1)) := by
    intro k y hy
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
    rw [Finsupp.degree_eq_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases eq_or_ne (k i) 0 with hi | hi
    · simp [hi]
    · have hd : (k - Finsupp.single i 1).degree = k.degree - 1 := by
        have h5 : 1 ≤ k i := Nat.one_le_iff_ne_zero.2 hi
        have h6 : k i ≤ k.degree := by rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (f := fun j => k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact degree_step hi (by omega)
      rw [norm_smul, norm_mul, ← Finsupp.degree_eq_sum, ← hd]
      have h7 := mv_le (k - Finsupp.single i 1) (x := y) (s := s) (by simpa using (mem_ball_zero_iff.1 hy).le)
      calc ‖(k i : ℝ)‖ * ‖mv (k - Finsupp.single i 1) y‖ * ‖(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖
          ≤ ‖(k i : ℝ)‖ * s ^ (k - Finsupp.single i 1).degree * 1 := by
            gcongr
            · exact h7
            · exact hproj i
        _ = _ := by simp
  have h := hasFDerivAt_tsum_of_isPreconnected (ha.deg h0 h2) Metric.isOpen_ball (convex_ball (0 : E3) s).isPreconnected
    (f := fun k y => coeff k a * mv k y) (fun k y _ => (mv_deriv k y).const_mul (coeff k a)) hb (Metric.mem_ball_self hpos)
    (ha.summable_norm (by simpa using hr)).of_norm (mem_ball_zero_iff.2 h1)
  refine h.congr_fderiv ?_
  have hs : Summable fun k : Fin 3 →₀ ℕ => coeff k a • ∑ i, (k i * mv (k - Finsupp.single i 1) x) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) :=
    Summable.of_norm_bounded (ha.deg h0 h2) fun k => hb k x (mem_ball_zero_iff.2 h1)
  have key : ∀ i, (∑' k : Fin 3 →₀ ℕ, coeff k a * (k i * mv (k - Finsupp.single i 1) x)) = ev (MvPowerSeries.pderiv ℝ i a) x := by
    intro i
    rw [ev, ← (add_left_injective (Finsupp.single i 1)).tsum_eq]
    · refine tsum_congr fun k => ?_
      simp only [coeff_pderiv, add_tsub_cancel_right]
      simp; ring
    · intro k hk
      have hi : k i ≠ 0 := by rintro h; simp [h] at hk
      exact ⟨k - Finsupp.single i 1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))⟩
  refine clm_ext fun i => ?_
  have h8 := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at h8
  rw [h8]
  refine (tsum_congr fun k => ?_).trans ((key i).trans ?_)
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

theorem dd_ev {r : ℝ} {a : PS} (ha : Cv r a) {x : E3} (hx : ‖x‖ < r) (i : Fin 3) :
    dd i (ev a) x = ev (MvPowerSeries.pderiv ℝ i a) x := by
  rw [dd, (ev_deriv ha hx).fderiv]
  simp [Pi.single_apply]

theorem ev_smooth {r : ℝ} (n : ℕ) : ∀ {a : PS}, Cv r a → ContDiffOn ℝ n (ev a) (Metric.ball 0 r) := by
  induction n with
  | zero =>
    intro a ha
    exact contDiffOn_zero.2 fun x hx => (ev_deriv ha (mem_ball_zero_iff.1 hx)).continuousAt.continuousWithinAt
  | succ n ih =>
    intro a ha
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx => (ev_deriv ha (mem_ball_zero_iff.1 hx)).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun x => ∑ i, ev (MvPowerSeries.pderiv ℝ i a) x • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) ?_
      fun x hx => (ev_deriv ha (mem_ball_zero_iff.1 hx)).fderiv
    exact ContDiffOn.sum fun i _ => (ih (ha.pderiv i)).smul contDiffOn_const

theorem ev_contDiffAt {r : ℝ} {a : PS} (ha : Cv r a) {x : E3} (hx : ‖x‖ < r) : ContDiffAt ℝ ∞ (ev a) x :=
  (contDiffOn_infty.2 fun n => ev_smooth n ha).contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))

theorem ev_sm {r : ℝ} (hr : 0 < r) {a : PS} (ha : Cv r a) : Sm (ev a) := by
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hr] with x hx using ev_contDiffAt ha (mem_ball_zero_iff.1 hx)

/-- the Taylor series of the sum is the series -/
theorem jet_ev {r : ℝ} (hr : 0 < r) {a : PS} (ha : Cv r a) : jet (ev a) = a := by
  have key : ∀ n : ℕ, ∀ a : PS, Cv r a → ∀ k : Fin 3 →₀ ℕ, k.degree = n → coeff k (jet (ev a)) = coeff k a := by
    intro n
    induction n with
    | zero =>
      intro a ha k hk
      rw [(Finsupp.degree_eq_zero_iff k).1 hk, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        jet_zero_coeff, ev_zero]
    | succ n ih =>
      intro a ha k hk
      obtain ⟨i, hi⟩ := exists_ne hk
      refine coeff_step hi ?_
      rw [pderiv_jet (ev_sm hr ha), jet_congr (g := ev (MvPowerSeries.pderiv ℝ i a)) ?_]
      · exact ih _ (ha.pderiv i) _ (degree_step hi hk)
      · filter_upwards [Metric.ball_mem_nhds (0 : E3) hr] with x hx using dd_ev ha (mem_ball_zero_iff.1 hx) i
  ext k
  exact key _ a ha k rfl

/-- the Laplacian of the sum -/
theorem lap_ev {r : ℝ} {a : PS} (ha : Cv r a) {x : E3} (hx : ‖x‖ < r) :
    ∑ i, dd i (dd i (ev a)) x = ev (lap a) x := by
  have h1 : ∀ i, dd i (dd i (ev a)) x = ev (MvPowerSeries.pderiv ℝ i (MvPowerSeries.pderiv ℝ i a)) x := by
    intro i
    rw [← dd_ev (ha.pderiv i) hx, dd, dd]
    have : dd i (ev a) =ᶠ[𝓝 x] ev (MvPowerSeries.pderiv ℝ i a) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy using dd_ev ha (mem_ball_zero_iff.1 hy) i
    rw [this.fderiv_eq]
  have h2 := fun i => (ha.pderiv i).pderiv i
  simp only [h1, lap, Fin.sum_univ_three]
  rw [ev_add ((h2 0).add (h2 1)) (h2 2) hx, ev_add (h2 0) (h2 1) hx]

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset
open scoped ContDiff Topology

noncomputable section

/-- coefficients of the linear form `R x + y + z` -/
def ll (R : ℝ) (i : Fin 3) : ℝ := if i = 0 then R else 1

/-- the majorant functions `(1 - R x - y - z)^(-q)` -/
def gq (R q : ℝ) (x : E3) : ℝ := (1 - ∑ i, ll R i * x i) ^ (-q)

theorem gq_pos (R : ℝ) : ∀ᶠ x in 𝓝 (0 : E3), 0 < 1 - ∑ i, ll R i * x i := by
  have h : Continuous fun x : E3 => 1 - ∑ i, ll R i * x i := by fun_prop
  exact h.continuousAt.eventually_const_lt (by simp)

theorem gq_sm (R q : ℝ) : Sm (gq R q) := by
  filter_upwards [gq_pos R] with x hx
  have h : ContDiffAt ℝ ∞ (fun x : E3 => 1 - ∑ i, ll R i * x i) x := by fun_prop
  exact h.rpow_const_of_ne hx.ne'

theorem gq_dd (R q : ℝ) (i : Fin 3) : dd i (gq R q) =ᶠ[𝓝 0] fun x => (q * ll R i) * gq R (q + 1) x := by
  filter_upwards [gq_pos R] with x hx
  have h1 : HasFDerivAt (fun x : E3 => 1 - ∑ i, ll R i * x i) (-∑ i, ll R i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) x := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun (i : Fin 3) (x : E3) => ll R i * x i) (x := x)
      (A' := fun i => ll R i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ))
      fun i _ => ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (ll R i)
    exact this.const_sub 1
  have h2 := h1.rpow_const (p := -q) (Or.inl hx.ne')
  have h3 : dd i (gq R q) x = _ := congrArg (fun L => L (EuclideanSpace.single i 1)) h2.fderiv
  rw [h3, gq, show -(q + 1) = -q - 1 by ring]
  simp [Pi.single_apply]
  ring

def Gq (R q : ℝ) : PS := jet (gq R q)

theorem Gq_pderiv (R q : ℝ) (i : Fin 3) : pderiv ℝ i (Gq R q) = C (q * ll R i) * Gq R (q + 1) := by
  rw [Gq, pderiv_jet (gq_sm R q), jet_congr (gq_dd R q i), jet_mul (f := fun _ => q * ll R i) (Filter.Eventually.of_forall fun _ => contDiffAt_const) (gq_sm R (q + 1)),
    jet_const, Gq]

theorem Gq_rec (R q : ℝ) (i : Fin 3) (k : Fin 3 →₀ ℕ) :
    coeff (k + Finsupp.single i 1) (Gq R q) * (k i + 1) = q * ll R i * coeff k (Gq R (q + 1)) := by
  rw [← coeff_pderiv, Gq_pderiv, coeff_C_mul]

theorem Gq_zero (R q : ℝ) : coeff 0 (Gq R q) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, Gq, jet_zero_coeff]; simp [gq]

theorem ex_split {k : Fin 3 →₀ ℕ} {n : ℕ} (hk : k.degree = n + 1) {i : Fin 3} (hi : k i ≠ 0) :
    ∃ l : Fin 3 →₀ ℕ, l.degree = n ∧ k = l + Finsupp.single i 1 :=
  ⟨k - Finsupp.single i 1, degree_step hi hk, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩

theorem Gq_lower {R : ℝ} (hR : 1 ≤ R) (n : ℕ) : ∀ q : ℝ, 1 / 2 ≤ q → ∀ k : Fin 3 →₀ ℕ, k.degree = n →
    1 / (2 ^ n * n.factorial) ≤ coeff k (Gq R q) := by
  induction n with
  | zero => intro q _ k hk; rw [(Finsupp.degree_eq_zero_iff k).1 hk, Gq_zero]; simp
  | succ n ih =>
    intro q hq k hk
    obtain ⟨i, hi⟩ := exists_ne hk
    obtain ⟨l, hl, rfl⟩ := ex_split hk hi
    have h1 := Gq_rec R q i l
    have h2 := ih (q + 1) (by linarith) l hl
    have h3 : (l i : ℝ) + 1 ≤ n + 1 := by
      have : l i ≤ l.degree := by rw [Finsupp.degree_eq_sum]; exact Finset.single_le_sum (f := fun j => l j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hl] at this; exact_mod_cast Nat.succ_le_succ this
    have h4 : 1 ≤ ll R i := by rw [ll]; split_ifs <;> linarith
    have h5 : 1 / 2 ≤ q * ll R i := by nlinarith
    have h6 : (0 : ℝ) < 1 / (2 ^ n * n.factorial) := by positivity
    have h7 : 1 / 2 * (1 / (2 ^ n * n.factorial)) ≤ coeff (l + Finsupp.single i 1) (Gq R q) * (l i + 1) := by
      rw [h1]; exact mul_le_mul h5 h2 h6.le (by linarith)
    have h8 : 0 < coeff (l + Finsupp.single i 1) (Gq R q) := by
      by_contra h; push Not at h
      have : coeff (l + Finsupp.single i 1) (Gq R q) * (l i + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    have h9 : 1 / 2 * (1 / (2 ^ n * n.factorial)) ≤ coeff (l + Finsupp.single i 1) (Gq R q) * ((n : ℝ) + 1) :=
      h7.trans (mul_le_mul_of_nonneg_left h3 h8.le)
    rw [Nat.factorial_succ, div_le_iff₀ (by positivity)]
    have h10 := mul_le_mul_of_nonneg_right h9 (by positivity : (0 : ℝ) ≤ 2 * (2 ^ n * n.factorial))
    have h11 : 1 / 2 * (1 / (2 ^ n * (n.factorial : ℝ))) * (2 * (2 ^ n * n.factorial)) = 1 := by field_simp
    rw [h11] at h10
    push_cast
    refine h10.trans (le_of_eq ?_)
    ring

theorem Gq_nonneg {R : ℝ} (hR : 1 ≤ R) {q : ℝ} (hq : 1 / 2 ≤ q) (k : Fin 3 →₀ ℕ) : 0 ≤ coeff k (Gq R q) :=
  le_trans (by positivity) (Gq_lower hR _ q hq k rfl)

theorem Gq_upper {R : ℝ} (hR : 1 ≤ R) (n : ℕ) : ∀ q : ℝ, 1 / 2 ≤ q → ∀ k : Fin 3 →₀ ℕ, k.degree = n →
    n.factorial * coeff k (Gq R q) ≤ (3 * R) ^ n * ∏ j ∈ range n, (q + j) := by
  induction n with
  | zero => intro q _ k hk; rw [(Finsupp.degree_eq_zero_iff k).1 hk, Gq_zero]; simp
  | succ n ih =>
    intro q hq k hk
    obtain ⟨i, hi⟩ : ∃ i, n + 1 ≤ 3 * k i := by
      by_contra h; push Not at h
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hk
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    obtain ⟨l, hl, rfl⟩ := ex_split hk (i := i) (by omega)
    have h1 := Gq_rec R q i l
    have h2 := ih (q + 1) (by linarith) l hl
    have hc := Gq_nonneg hR hq (l + Finsupp.single i 1)
    have hc' := Gq_nonneg hR (q := q + 1) (by linarith) l
    have h3 : ((n : ℝ) + 1) ≤ 3 * (l i + 1) := by
      have : n + 1 ≤ 3 * (l i + 1) := by simpa using hi
      exact_mod_cast this
    have h4 : ll R i ≤ R := by rw [ll]; split_ifs <;> linarith
    have hq0 : 0 ≤ q := by linarith
    have hf : (0 : ℝ) ≤ n.factorial := by positivity
    rw [Nat.factorial_succ, prod_range_succ']
    push_cast
    calc ((n : ℝ) + 1) * n.factorial * coeff (l + Finsupp.single i 1) (Gq R q)
        ≤ (3 * (l i + 1)) * n.factorial * coeff (l + Finsupp.single i 1) (Gq R q) := by gcongr
      _ = 3 * n.factorial * (coeff (l + Finsupp.single i 1) (Gq R q) * (l i + 1)) := by ring
      _ = 3 * n.factorial * (q * ll R i * coeff l (Gq R (q + 1))) := by rw [h1]
      _ ≤ 3 * n.factorial * (q * R * coeff l (Gq R (q + 1))) := by gcongr
      _ = 3 * R * q * (n.factorial * coeff l (Gq R (q + 1))) := by ring
      _ ≤ 3 * R * q * ((3 * R) ^ n * ∏ j ∈ range n, (q + 1 + j)) := by
          have : 0 ≤ R := by linarith
          gcongr
      _ = _ := by
          have e : ∀ j : ℕ, q + 1 + (j : ℝ) = q + ((j : ℝ) + 1) := fun j => by ring
          simp only [e]; ring

theorem Gq_half {R : ℝ} (hR : 1 ≤ R) (k : Fin 3 →₀ ℕ) : coeff k (Gq R (1 / 2)) ≤ (3 * R) ^ k.degree := by
  have h := Gq_upper hR k.degree (1 / 2) le_rfl k rfl
  have h1 : ∏ j ∈ range k.degree, ((1 : ℝ) / 2 + j) ≤ (k.degree.factorial : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by linarith
  have h2 : (0 : ℝ) < k.degree.factorial := by positivity
  have h3 : (k.degree.factorial : ℝ) * coeff k (Gq R (1 / 2)) ≤ k.degree.factorial * (3 * R) ^ k.degree := by
    refine h.trans ?_
    rw [mul_comm]
    have : 0 ≤ R := by linarith
    gcongr
  exact le_of_mul_le_mul_left h3 h2

theorem Gq_five (R : ℝ) : Gq R (1 / 2) ^ 5 = Gq R (5 / 2) := by
  have h : ∀ p q : ℝ, Gq R p * Gq R q = Gq R (p + q) := by
    intro p q
    rw [Gq, Gq, ← jet_mul (gq_sm R p) (gq_sm R q), Gq]
    refine jet_congr ?_
    filter_upwards [gq_pos R] with x hx
    rw [gq, gq, gq, ← Real.rpow_add hx]; congr 1; ring
  rw [show Gq R (1 / 2) ^ 5 = Gq R (1 / 2) * Gq R (1 / 2) * Gq R (1 / 2) * Gq R (1 / 2) * Gq R (1 / 2) by ring, h, h, h, h]
  norm_num

/-- geometric bounds give convergence -/
theorem Cv.of_geom {a : PS} {A M : ℝ} (hM : 0 < M) (h : ∀ k, |coeff k a| ≤ A * M ^ k.degree) : Cv (1 / M) a := by
  intro s h0 h1
  have h2 : M * s < 1 := by rwa [lt_div_iff₀ hM, mul_comm] at h1
  have h3 : 0 ≤ M * s := by positivity
  have g := summable_geometric_of_lt_one h3 h2
  have g2 : Summable fun p : ℕ × ℕ × ℕ => (M * s) ^ p.1 * ((M * s) ^ p.2.1 * (M * s) ^ p.2.2) :=
    g.mul_of_nonneg (g.mul_of_nonneg g (fun _ => by positivity) fun _ => by positivity) (fun _ => by positivity) fun _ => by positivity
  have hi : Function.Injective fun k : Fin 3 →₀ ℕ => (k 0, k 1, k 2) := by
    intro k l hkl
    simp only [Prod.mk.injEq] at hkl
    ext i; fin_cases i <;> simp [hkl]
  have g3 := (g2.comp_injective hi).mul_left A
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) g3
  refine (mul_le_mul_of_nonneg_right (h k) (by positivity)).trans (le_of_eq ?_)
  simp only [Function.comp]
  rw [← pow_add, ← pow_add, show k 0 + (k 1 + k 2) = k.degree by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; ring, mul_pow]
  ring

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset
open scoped ContDiff Topology

noncomputable section

/-- agreement below level `n` in the first variable -/
def Ag (n : ℕ) (F G : PS) : Prop := ∀ k : Fin 3 →₀ ℕ, k 0 < n → coeff k F = coeff k G

theorem Ag.mul {n : ℕ} {F G F' G' : PS} (h : Ag n F G) (h' : Ag n F' G') : Ag n (F * F') (G * G') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : p.1 0 + p.2 0 = k 0 := by rw [← mem_antidiagonal.1 hp]; rfl
  rw [h p.1 (by omega), h' p.2 (by omega)]

theorem Ag.pow {n : ℕ} {F G : PS} (h : Ag n F G) (m : ℕ) : Ag n (F ^ m) (G ^ m) := by
  induction m with
  | zero => intro k _; simp
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Ag.pd {n : ℕ} {F G : PS} (h : Ag n F G) {i : Fin 3} (hi : i ≠ 0) : Ag n (pderiv ℝ i F) (pderiv ℝ i G) := by
  intro k hk
  rw [coeff_pderiv, coeff_pderiv, h _ (by simpa [hi] using hk)]

/-- right-hand side of the equation solved for the second derivative in the first variable -/
def rhs (F : PS) : PS := C (-(3 / 4) : ℝ) * F ^ 5 - pderiv ℝ 1 (pderiv ℝ 1 F) - pderiv ℝ 2 (pderiv ℝ 2 F)

/-- one step of the Cauchy-Kovalevskaya iteration -/
def ck (d F : PS) : PS := fun k => if k 0 < 2 then coeff k d else
  coeff (k - Finsupp.single 0 2) (rhs F) / (k 0 * (k 0 - 1))

theorem coeff_ck (d F : PS) (k : Fin 3 →₀ ℕ) : coeff k (ck d F) = if k 0 < 2 then coeff k d else
  coeff (k - Finsupp.single 0 2) (rhs F) / (k 0 * (k 0 - 1)) := rfl

theorem Ag.rhs {n : ℕ} {F G : PS} (h : Ag n F G) : Ag n (rhs F) (rhs G) := by
  intro k hk
  rw [Mo488270.rhs, Mo488270.rhs, map_sub, map_sub, map_sub, map_sub, coeff_C_mul, coeff_C_mul, h.pow 5 k hk,
    (h.pd (by decide : (1 : Fin 3) ≠ 0)).pd (by decide : (1 : Fin 3) ≠ 0) k hk,
    (h.pd (by decide : (2 : Fin 3) ≠ 0)).pd (by decide : (2 : Fin 3) ≠ 0) k hk]

theorem Ag.ck {n : ℕ} {F G : PS} (h : Ag n F G) (d : PS) : Ag (n + 1) (ck d F) (ck d G) := by
  intro k hk
  rw [coeff_ck, coeff_ck]
  split_ifs with h0
  · rfl
  · rw [h.rhs _ (by simp; omega)]

/-- the formal solution -/
def cks (d : PS) : PS := fun k => coeff k ((ck d)^[k 0 + 1] 0)

theorem ck_stable (d : PS) (n : ℕ) : ∀ m, n ≤ m → Ag n ((ck d)^[n] 0) ((ck d)^[m] 0) := by
  induction n with
  | zero => intro m _ k hk; omega
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih m (by omega)).ck d

theorem cks_ag (d : PS) (n : ℕ) : Ag n (cks d) ((ck d)^[n] 0) := fun k hk =>
  ck_stable d (k 0 + 1) n hk k (Nat.lt_succ_self _)

theorem cks_fix (d : PS) : ck d (cks d) = cks d := by
  ext k
  rw [((cks_ag d (k 0)).ck d) k (Nat.lt_succ_self _), cks_ag d (k 0 + 1) k (Nat.lt_succ_self _), Function.iterate_succ_apply']

theorem cks_data (d : PS) {k : Fin 3 →₀ ℕ} (hk : k 0 < 2) : coeff k (cks d) = coeff k d := by
  rw [← cks_fix, coeff_ck, if_pos hk]

theorem two_step (l : Fin 3 →₀ ℕ) : l + Finsupp.single 0 1 + Finsupp.single 0 1 = l + Finsupp.single (0 : Fin 3) 2 := by
  rw [add_assoc, ← Finsupp.single_add]

theorem at_two (l : Fin 3 →₀ ℕ) : (((l + Finsupp.single (0 : Fin 3) 2 : Fin 3 →₀ ℕ) 0 : ℕ) : ℝ) = l 0 + 2 := by simp

theorem at_one (l : Fin 3 →₀ ℕ) : (((l + Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 : ℕ) : ℝ) = l 0 + 1 := by simp

theorem cks_eq (d : PS) : lap (cks d) = C (-(3 / 4) : ℝ) * cks d ^ 5 := by
  have h : pderiv ℝ 0 (pderiv ℝ 0 (cks d)) = rhs (cks d) := by
    ext k
    have h1 : coeff (k + Finsupp.single 0 2) (cks d) = coeff k (rhs (cks d)) / (((k 0 : ℝ) + 2) * (k 0 + 1)) := by
      conv_lhs => rw [← cks_fix]
      rw [coeff_ck, if_neg (by simp), add_tsub_cancel_right]
      rw [at_two]
      congr 1
      ring
    rw [coeff_pderiv, coeff_pderiv, two_step, h1, at_one]
    have h2 : ((k 0 : ℝ) + 2) * (k 0 + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff h2]
    ring
  rw [lap, Fin.sum_univ_three, h, rhs]
  ring

/-- coefficientwise domination -/
def Mj (F V : PS) : Prop := ∀ k, |coeff k F| ≤ coeff k V

theorem Mj.mul {F V F' V' : PS} (h : Mj F V) (h' : Mj F' V') : Mj (F * F') (V * V') := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem Mj.pow {F V : PS} (h : Mj F V) (m : ℕ) : Mj (F ^ m) (V ^ m) := by
  induction m with
  | zero => intro k; classical simp only [pow_zero, coeff_one]; split_ifs <;> simp
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Mj.pd {F V : PS} (h : Mj F V) (i : Fin 3) : Mj (pderiv ℝ i F) (pderiv ℝ i V) := by
  intro k
  rw [coeff_pderiv, coeff_pderiv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k i : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

/-- the majorant series -/
def Vm (μ : ℝ) : PS := C μ * Gq (μ ^ 4 + 2) (1 / 2)

theorem Vm_dd (μ : ℝ) (i : Fin 3) :
    pderiv ℝ i (pderiv ℝ i (Vm μ)) = C (μ * (3 / 4) * ll (μ ^ 4 + 2) i ^ 2) * Gq (μ ^ 4 + 2) (5 / 2) := by
  have hC : ∀ (c : ℝ) (F : PS), pderiv ℝ i (C c * F) = C c * pderiv ℝ i F := by
    intro c F; ext k; rw [coeff_pderiv, coeff_C_mul, coeff_C_mul, coeff_pderiv]; ring
  simp only [Vm, hC, Gq_pderiv]
  rw [show (1 / 2 + 1 + 1 : ℝ) = 5 / 2 by norm_num, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  ring

theorem Vm_step {μ : ℝ} (hμ : 1 ≤ μ) {d F : PS} (hd : ∀ k : Fin 3 →₀ ℕ, k 0 < 2 → |coeff k d| ≤ coeff k (Vm μ))
    (h : Mj F (Vm μ)) : Mj (ck d F) (Vm μ) := by
  intro k
  rw [coeff_ck]
  split_ifs with h0
  · exact hd k h0
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3 →₀ ℕ, k = l + Finsupp.single 0 2 :=
      ⟨k - Finsupp.single 0 2, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
    rw [add_tsub_cancel_right]
    have hμ4 : 1 ≤ μ ^ 4 := one_le_pow₀ hμ
    have h1 := congrArg (coeff l) (Vm_dd μ 0)
    rw [coeff_pderiv, coeff_pderiv, two_step, coeff_C_mul] at h1
    have h2 := h.pow 5 l
    have h3 := (h.pd 1).pd 1 l
    have h4 := (h.pd 2).pd 2 l
    rw [Vm_dd, coeff_C_mul] at h3 h4
    have e5 : Vm μ ^ 5 = C (μ ^ 5) * Gq (μ ^ 4 + 2) (5 / 2) := by rw [Vm, mul_pow, Gq_five, map_pow]
    rw [e5, coeff_C_mul] at h2
    have hg := Gq_nonneg (R := μ ^ 4 + 2) (by linarith) (q := 5 / 2) (by norm_num) l
    set g := coeff l (Gq (μ ^ 4 + 2) (5 / 2)) with hgd
    have h6 : |coeff l (rhs F)| ≤ μ * (3 / 4) * ll (μ ^ 4 + 2) 0 ^ 2 * g := by
      rw [rhs, map_sub, map_sub, coeff_C_mul]
      have l0 : ll (μ ^ 4 + 2) 0 = μ ^ 4 + 2 := by simp [ll]
      have l1 : ll (μ ^ 4 + 2) 1 = 1 := by simp [ll]
      have l2 : ll (μ ^ 4 + 2) 2 = 1 := by simp [ll]
      rw [l1] at h3
      rw [l2] at h4
      rw [l0]
      have hR : μ ^ 4 + 2 ≤ (μ ^ 4 + 2) ^ 2 := by nlinarith
      have h7 : μ * (3 / 4) * (μ ^ 4 + 2) * g ≤ μ * (3 / 4) * (μ ^ 4 + 2) ^ 2 * g := by
        have : 0 ≤ μ := by linarith
        gcongr
      refine le_trans ?_ h7
      have e8 : μ * (3 / 4) * (μ ^ 4 + 2) * g = 3 / 4 * (μ ^ 5 * g) + μ * (3 / 4) * 1 ^ 2 * g + μ * (3 / 4) * 1 ^ 2 * g := by ring
      rw [e8]
      rw [abs_le] at h2 h3 h4 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    have hp : (0 : ℝ) < ((l 0 : ℝ) + 2) * (l 0 + 1) := by positivity
    have e6 : ((l 0 : ℝ) + 2) * (l 0 + 2 - 1) = ((l 0 : ℝ) + 2) * (l 0 + 1) := by ring
    rw [at_two, e6, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine h6.trans (le_of_eq ?_)
    rw [← h1, at_one]
    ring

/-- a convergent solution of the Yamabe equation with prescribed Cauchy data on the plane `x = 0` -/
theorem exists_solution (d : PS) (N : ℕ) (hd : ∀ k, N < k.degree → coeff k d = 0) :
    ∃ r > 0, ∃ U : PS, Cv r U ∧ lap U = C (-(3 / 4) : ℝ) * U ^ 5 ∧ ∀ k : Fin 3 →₀ ℕ, k 0 < 2 → coeff k U = coeff k d := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ k : Fin 3 →₀ ℕ, |coeff k d| ≤ K := by
    have hf := (Finsupp.finite_of_degree_le (σ := Fin 3) N).image fun k => |coeff k d|
    obtain ⟨K, hK⟩ := hf.bddAbove
    refine ⟨max K 0, fun k => ?_⟩
    rcases le_or_gt k.degree N with h | h
    · exact (hK ⟨k, h, rfl⟩).trans (le_max_left _ _)
    · rw [hd k h, abs_zero]; exact le_max_right _ _
  obtain ⟨μ, h1, hKμ⟩ : ∃ μ : ℝ, 1 ≤ μ ∧ K * (2 ^ N * N.factorial) ≤ μ := ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  have hμ4 : 1 ≤ μ ^ 4 := one_le_pow₀ h1
  have hR : 1 ≤ μ ^ 4 + 2 := by linarith
  have h2 : ∀ k : Fin 3 →₀ ℕ, |coeff k d| ≤ coeff k (Vm μ) := by
    intro k
    rw [Vm, coeff_C_mul]
    have h3 := Gq_nonneg hR le_rfl k
    rcases le_or_gt k.degree N with h | h
    · have h4 := Gq_lower hR _ (1 / 2) le_rfl k rfl
      have h5 : (1 : ℝ) / (2 ^ N * N.factorial) ≤ 1 / (2 ^ k.degree * k.degree.factorial) := by
        have h6 : (k.degree.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le h
        have h7 : (2 : ℝ) ^ k.degree ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) h
        gcongr
      calc |coeff k d| ≤ K := hK k
        _ = K * (2 ^ N * N.factorial) * (1 / (2 ^ N * N.factorial)) := by field_simp
        _ ≤ μ * coeff k (Gq (μ ^ 4 + 2) (1 / 2)) := mul_le_mul hKμ (h5.trans h4) (by positivity) (by linarith)
    · rw [hd k h, abs_zero]; exact mul_nonneg (by linarith) h3
  have h3 : ∀ n, Mj ((ck d)^[n] 0) (Vm μ) := by
    intro n
    induction n with
    | zero => intro k; simpa using (abs_nonneg _).trans (h2 k)
    | succ n ih => rw [Function.iterate_succ_apply']; exact Vm_step h1 (fun k _ => h2 k) ih
  refine ⟨1 / (3 * (μ ^ 4 + 2)), by positivity, cks d, Cv.of_geom (A := μ) (by positivity) fun k => ?_, cks_eq d, fun k hk => cks_data d hk⟩
  refine (h3 (k 0 + 1) k).trans ?_
  rw [Vm, coeff_C_mul]
  exact mul_le_mul_of_nonneg_left (Gq_half hR k) (by linarith)

end

end Mo488270

namespace Mo488270

theorem sh_sw01 (i j k : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    sh i j k (fun a b c => F b a c) a b c = sh j i k F b a c := by
  simp only [sh, and_left_comm]

theorem sh_sw12 (i j k : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    sh i j k (fun a b c => F a c b) a b c = sh i k j F a c b := by
  simp only [sh, and_comm (a := j ≤ b)]

/-- `P` is symmetric: exchange of the first two variables -/
theorem lp_sw01 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    lp (gr (fun a b c => F₁ b a c) (fun a b c => F₀ b a c) (fun a b c => F₂ b a c)) a b c = lp (gr F₀ F₁ F₂) b a c := by
  have h : ∀ a b c, gr (fun a b c => F₁ b a c) (fun a b c => F₀ b a c) (fun a b c => F₂ b a c) a b c = gr F₀ F₁ F₂ b a c := by
    intro a b c; simp only [gr, sh_sw01]; ring
  simp only [lp, h]; ring

theorem lp_sw12 (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    lp (gr (fun a b c => F₀ a c b) (fun a b c => F₂ a c b) (fun a b c => F₁ a c b)) a b c = lp (gr F₀ F₁ F₂) a c b := by
  have h : ∀ a b c, gr (fun a b c => F₀ a c b) (fun a b c => F₂ a c b) (fun a b c => F₁ a c b) a b c = gr F₀ F₁ F₂ a c b := by
    intro a b c; simp only [gr, sh_sw12]; ring
  simp only [lp, h]; ring

/-- all coefficients of degree `m` vanish -/
def Z3 (m : ℕ) (F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c, a + b + c = m → F₀ a b c = 0 ∧ F₁ a b c = 0 ∧ F₂ a b c = 0

section
variable {F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ} {N : ℕ}

theorem sw01 (h : ∀ a b c, a + b + c = N → lp (gr F₀ F₁ F₂) a b c = 0) : ∀ a b c, a + b + c = N →
    lp (gr (fun a b c => F₁ b a c) (fun a b c => F₀ b a c) (fun a b c => F₂ b a c)) a b c = 0 :=
  fun a b c e => (lp_sw01 F₀ F₁ F₂ a b c).trans (h b a c (by omega))

theorem sw12 (h : ∀ a b c, a + b + c = N → lp (gr F₀ F₁ F₂) a b c = 0) : ∀ a b c, a + b + c = N →
    lp (gr (fun a b c => F₀ a c b) (fun a b c => F₂ a c b) (fun a b c => F₁ a c b)) a b c = 0 :=
  fun a b c e => (lp_sw12 F₀ F₁ F₂ a b c).trans (h a c b (by omega))

theorem ker3 (h : ∀ a b c, a + b + c = 11 → lp (gr F₀ F₁ F₂) a b c = 0) : Z3 3 F₀ F₁ F₂ := by
  have k1 := ker3_111 _ _ _ h
  have k2 := ker3_001 _ _ _ h
  have k3 := ker3_001 _ _ _ (sw12 h)
  have k4 := ker3_001 _ _ _ (sw12 (sw01 h))
  beta_reduce at k3 k4
  intro a b c e
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  obtain rfl : c = 3 - a - b := by omega
  interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | simp only [Nat.reduceSub, k1, k2, k3, k4, and_self]

theorem ker4 (h : ∀ a b c, a + b + c = 12 → lp (gr F₀ F₁ F₂) a b c = 0) : Z3 4 F₀ F₁ F₂ := by
  have k1 := ker4_000 _ _ _ h
  have k2 := ker4_011 _ _ _ h
  have k3 := ker4_011 _ _ _ (sw01 h)
  have k4 := ker4_011 _ _ _ (sw01 (sw12 h))
  beta_reduce at k3 k4
  intro a b c e
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  obtain rfl : c = 4 - a - b := by omega
  interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | simp only [Nat.reduceSub, k1, k2, k3, k4, and_self]

theorem ker5 (h : ∀ a b c, a + b + c = 13 → lp (gr F₀ F₁ F₂) a b c = 0) : Z3 5 F₀ F₁ F₂ := by
  have k1 := ker5_111 _ _ _ h
  have k2 := ker5_001 _ _ _ h
  have k3 := ker5_001 _ _ _ (sw12 h)
  have k4 := ker5_001 _ _ _ (sw12 (sw01 h))
  beta_reduce at k3 k4
  intro a b c e
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5 := by omega
  obtain rfl : c = 5 - a - b := by omega
  interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | simp only [Nat.reduceSub, k1, k2, k3, k4, and_self]

theorem ker6 (h : ∀ a b c, a + b + c = 14 → lp (gr F₀ F₁ F₂) a b c = 0) : Z3 6 F₀ F₁ F₂ := by
  have k1 := ker6_000 _ _ _ h
  have k2 := ker6_011 _ _ _ h
  have k3 := ker6_011 _ _ _ (sw01 h)
  have k4 := ker6_011 _ _ _ (sw01 (sw12 h))
  beta_reduce at k3 k4
  intro a b c e
  have ha : a ≤ 6 := by omega
  have hb : b ≤ 6 := by omega
  obtain rfl : c = 6 - a - b := by omega
  interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | simp only [Nat.reduceSub, k1, k2, k3, k4, and_self]

theorem ker8 (h : ∀ a b c, a + b + c = 16 → lp (gr F₀ F₁ F₂) a b c = 0) : Z3 8 F₀ F₁ F₂ := by
  have k1 := ker8_000 _ _ _ h
  have k2 := ker8_011 _ _ _ h
  have k3 := ker8_011 _ _ _ (sw01 h)
  have k4 := ker8_011 _ _ _ (sw01 (sw12 h))
  beta_reduce at k3 k4
  intro a b c e
  have ha : a ≤ 8 := by omega
  have hb : b ≤ 8 := by omega
  obtain rfl : c = 8 - a - b := by omega
  interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | simp only [Nat.reduceSub, k1, k2, k3, k4, and_self]

theorem ker2_000 (h : ∀ a b c, a + b + c = 10 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 1 1 = 0 ∧ F₁ 1 0 1 = 0 ∧ F₂ 1 1 0 = 0 := by
  have e0 := h 0 0 10 rfl
  have e1 := h 0 2 8 rfl
  have e2 := h 0 10 0 rfl
  have e3 := h 10 0 0 rfl
  have e4 := h 2 0 8 rfl
  have e5 := h 2 2 6 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5
  norm_num at e0 e1 e2 e3 e4 e5
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- the class of the special conformal field in the first direction -/
theorem ker2_100 (h : ∀ a b c, a + b + c = 10 → lp (gr F₀ F₁ F₂) a b c = 0) :
    F₀ 0 2 0 = F₀ 0 0 2 ∧ F₀ 2 0 0 = -(12 / 11) * F₀ 0 0 2 ∧ F₁ 1 1 0 = -(23 / 11) * F₀ 0 0 2 ∧ F₂ 1 0 1 = -(23 / 11) * F₀ 0 0 2 := by
  have e0 := h 0 1 9 rfl
  have e1 := h 0 3 7 rfl
  have e2 := h 0 5 5 rfl
  have e3 := h 0 9 1 rfl
  have e4 := h 2 1 7 rfl
  have e5 := h 2 3 5 rfl
  have e6 := h 4 1 5 rfl
  have e7 := h 8 1 1 rfl
  simp only [lp, gr, sh] at e0 e1 e2 e3 e4 e5 e6 e7
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- the degrees of the monomials of `F` satisfy `A` -/
def Dg (A : ℕ → Prop) (F : PS) : Prop := ∀ k, ¬ A k.degree → coeff k F = 0

theorem Dg.mono {A B : ℕ → Prop} {F : PS} (h : Dg A F) (hAB : ∀ n, A n → B n) : Dg B F := fun k hk => h k fun h' => hk (hAB _ h')

theorem Dg.add {A : ℕ → Prop} {F G : PS} (h : Dg A F) (h' : Dg A G) : Dg A (F + G) := fun k hk => by
  rw [map_add, h k hk, h' k hk, add_zero]

theorem Dg.sub {A : ℕ → Prop} {F G : PS} (h : Dg A F) (h' : Dg A G) : Dg A (F - G) := fun k hk => by
  rw [map_sub, h k hk, h' k hk, sub_zero]

theorem Dg.C_mul {A : ℕ → Prop} {F : PS} (h : Dg A F) (c : ℝ) : Dg A (C c * F) := fun k hk => by
  rw [coeff_C_mul, h k hk, mul_zero]

theorem Dg.mul {A B D : ℕ → Prop} {F G : PS} (h : Dg A F) (h' : Dg B G) (hD : ∀ i j, A i → B j → D (i + j)) : Dg D (F * G) := by
  intro k hk
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have e : k.degree = p.1.degree + p.2.degree := by rw [← mem_antidiagonal.1 hp, map_add]
  by_cases h1 : A p.1.degree
  · by_cases h2 : B p.2.degree
    · exact absurd (e ▸ hD _ _ h1 h2) hk
    · rw [h' _ h2, mul_zero]
  · rw [h _ h1, zero_mul]

theorem Dg.X (i : Fin 3) : Dg (· = 1) (X i : PS) := by
  classical
  intro k hk
  rw [coeff_X, if_neg]
  rintro rfl
  simp at hk

theorem Dg.C (c : ℝ) : Dg (· = 0) (C c : PS) := by
  classical
  intro k hk
  rw [coeff_C, if_neg]
  rintro rfl
  simp at hk

theorem Dg.one : Dg (· = 0) (1 : PS) := by simpa using Dg.C 1

theorem Dg.pderiv {A : ℕ → Prop} {F : PS} (h : Dg A F) (i : Fin 3) : Dg (fun n => A (n + 1)) (pderiv ℝ i F) := by
  intro k hk
  rw [coeff_pderiv, h _ (by simpa using hk), zero_mul]

/-- first order Taylor data of the substitution `x + G`: degree `d`, `f` homogeneous, `f'` its derivative along `G`, the
increments `G` have degrees `g` with `S g`, and the remainder is made of products of at least two increments -/
structure Tay (S T : ℕ → Prop) (d : ℕ) (f f' F : PS) : Prop where
  h0 : Dg (· = d) f
  h1 : Dg (fun n => ∃ g, S g ∧ n + 1 = d + g) f'
  h2 : Dg (fun n => ∃ g, T g ∧ n + 2 = d + g) (F - f - f')

theorem Tay.mul {S T : ℕ → Prop} (hST : ∀ g g', S g → S g' → T (g + g')) (hT1 : ∀ g g', S g → T g' → 1 ≤ g → T (g + g' - 1))
    (hS : ∀ g, S g → 1 ≤ g) (hT2 : ∀ g g', T g → T g' → T (g + g' - 2)) (hT : ∀ g, T g → 2 ≤ g)
    {d e : ℕ} {f f' F g g' G : PS} (h : Tay S T d f f' F) (h' : Tay S T e g g' G) :
    Tay S T (d + e) (f * g) (f' * g + f * g') (F * G) := by
  refine ⟨h.h0.mul h'.h0 (by rintro i j rfl rfl; rfl), ?_, ?_⟩
  · refine Dg.add (h.h1.mul h'.h0 ?_) (h.h0.mul h'.h1 ?_)
    · rintro i j ⟨a, ha, hi⟩ rfl; exact ⟨a, ha, by omega⟩
    · rintro i j rfl ⟨a, ha, hj⟩; exact ⟨a, ha, by omega⟩
  · have e1 : F * G - f * g - (f' * g + f * g') = f' * g' + f * (G - g - g') + (F - f - f') * g +
        f' * (G - g - g') + (F - f - f') * g' + (F - f - f') * (G - g - g') := by ring
    rw [e1]
    refine Dg.add (Dg.add (Dg.add (Dg.add (Dg.add (h.h1.mul h'.h1 ?_) (h.h0.mul h'.h2 ?_)) (h.h2.mul h'.h0 ?_)) (h.h1.mul h'.h2 ?_))
      (h.h2.mul h'.h1 ?_)) (h.h2.mul h'.h2 ?_)
    · rintro i j ⟨a, ha, hi⟩ ⟨b, hb, hj⟩; exact ⟨a + b, hST _ _ ha hb, by omega⟩
    · rintro i j rfl ⟨b, hb, hj⟩; exact ⟨b, hb, by omega⟩
    · rintro i j ⟨b, hb, hj⟩ rfl; exact ⟨b, hb, by omega⟩
    · rintro i j ⟨a, ha, hi⟩ ⟨b, hb, hj⟩
      have := hS a ha; exact ⟨a + b - 1, hT1 _ _ ha hb this, by omega⟩
    · rintro i j ⟨b, hb, hj⟩ ⟨a, ha, hi⟩
      have := hS a ha; exact ⟨a + b - 1, hT1 _ _ ha hb this, by omega⟩
    · rintro i j ⟨a, ha, hi⟩ ⟨b, hb, hj⟩
      have h3 := hT a ha; have h4 := hT b hb; exact ⟨a + b - 2, hT2 _ _ ha hb, by omega⟩


end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset
open scoped ContDiff Topology

noncomputable section

/-- smooth germs of maps -/
def Smv (φ : E3 → E3) : Prop := ∀ᶠ z in 𝓝 (0 : E3), ContDiffAt ℝ ∞ φ z

theorem Smv.coord {φ : E3 → E3} (h : Smv φ) (j : Fin 3) : Sm fun z => φ z j := by
  filter_upwards [h] with z hz
  exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp z hz

theorem Smv.tendsto {φ : E3 → E3} (h : Smv φ) (h0 : φ 0 = 0) : Filter.Tendsto φ (𝓝 0) (𝓝 0) := by
  simpa [ContinuousAt, h0] using h.self_of_nhds.continuousAt

theorem Sm.comp {f : E3 → ℝ} {φ : E3 → E3} (hf : Sm f) (h : Smv φ) (h0 : φ 0 = 0) : Sm fun z => f (φ z) := by
  filter_upwards [h, (h.tendsto h0).eventually hf] with z h1 h2 using h2.comp z h1

/-- chain rule for jets -/
theorem pderiv_comp {f : E3 → ℝ} {φ : E3 → E3} (hf : Sm f) (h : Smv φ) (h0 : φ 0 = 0) (i : Fin 3) :
    pderiv ℝ i (jet fun z => f (φ z)) = ∑ j, pderiv ℝ i (jet fun z => φ z j) * jet fun z => dd j f (φ z) := by
  have e : dd i (fun z => f (φ z)) =ᶠ[𝓝 0] fun z => ∑ j, dd i (fun w => φ w j) z * dd j f (φ z) := by
    filter_upwards [h, (h.tendsto h0).eventually hf] with z h1 h2
    exact Geo.cd_comp (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp)) i
  have s := fun j => (h.coord j).d i
  have t := fun j => (hf.d j).comp h h0
  rw [pderiv_jet (hf.comp h h0), jet_congr e]
  simp only [Fin.sum_univ_three]
  rw [jet_add (((s 0).mul (t 0)).add ((s 1).mul (t 1))) ((s 2).mul (t 2)), jet_add ((s 0).mul (t 0)) ((s 1).mul (t 1)),
    jet_mul (s 0) (t 0), jet_mul (s 1) (t 1), jet_mul (s 2) (t 2), pderiv_jet (h.coord 0), pderiv_jet (h.coord 1), pderiv_jet (h.coord 2)]

theorem jet_comp_order (n : ℕ) : ∀ {f : E3 → ℝ} {φ : E3 → E3}, Sm f → Smv φ → φ 0 = 0 →
    Dg (n ≤ ·) (jet f) → Dg (n ≤ ·) (jet fun z => f (φ z)) := by
  induction n with
  | zero => intro f φ _ _ _ _ k hk; exact absurd (Nat.zero_le _) hk
  | succ n ih =>
    intro f φ hf hφ h0 h k hk
    rcases hm : k.degree with _ | m
    · rw [(Finsupp.degree_eq_zero_iff k).1 hm, coeff_zero_eq_constantCoeff_apply, jet_zero_coeff, h0, ← jet_zero_coeff f,
        ← coeff_zero_eq_constantCoeff_apply]
      exact h 0 (by simp)
    · obtain ⟨i, hi⟩ := exists_ne hm
      rw [show (0 : ℝ) = coeff k (0 : PS) by simp]
      refine coeff_step hi ?_
      rw [pderiv_comp hf hφ h0, map_zero, map_zero, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : Dg (n ≤ ·) (jet fun z => dd j f (φ z)) := by
        refine ih (hf.d j) hφ h0 ?_
        rw [← pderiv_jet hf]
        exact (h.pderiv j).mono fun a ha => by omega
      refine (Dg.mul (A := fun _ => True) (D := (n ≤ ·)) (fun k hk => absurd trivial hk) h1 fun a b _ hb => by omega) _ ?_
      rw [degree_step hi hm]; omega

/-- polynomial identities pass to jets of compositions with a power series sum -/
theorem jet_pow {f : E3 → ℝ} (hf : Sm f) (n : ℕ) : jet (fun z => f z ^ n) = jet f ^ n := by
  induction n with
  | zero => simpa using jet_const 1
  | succ n ih =>
    have hs : ∀ n : ℕ, Sm fun z => f z ^ n := fun n => by filter_upwards [hf] with z hz using hz.pow n
    simp only [pow_succ]
    rw [jet_mul (hs n) hf, ih]

/-- fact (A): the only relation between the second partial derivatives of `P` is that `P` is harmonic -/
theorem factA (m₀ m₁ m₂ a b c : ℝ) (h : C m₀ * pderiv ℝ 0 (pderiv ℝ 0 PP) + C m₁ * pderiv ℝ 1 (pderiv ℝ 1 PP) +
    C m₂ * pderiv ℝ 2 (pderiv ℝ 2 PP) + C a * pderiv ℝ 0 (pderiv ℝ 1 PP) + C b * pderiv ℝ 0 (pderiv ℝ 2 PP) +
    C c * pderiv ℝ 1 (pderiv ℝ 2 PP) = 0) : m₀ = m₁ ∧ m₁ = m₂ ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have cc : ∀ (v : ℝ) (F : PS) (i j k : ℕ), cf (C v * F) i j k = v * cf F i j k := fun v F i j k => by rw [cf, coeff_C_mul]; rfl
  have e : ∀ i j k, m₀ * (cP (i + 2) j k * (i + 2) * (i + 1)) + m₁ * (cP i (j + 2) k * (j + 2) * (j + 1)) +
      m₂ * (cP i j (k + 2) * (k + 2) * (k + 1)) + a * (cP (i + 1) (j + 1) k * (j + 1) * (i + 1)) +
      b * (cP (i + 1) j (k + 1) * (k + 1) * (i + 1)) + c * (cP i (j + 1) (k + 1) * (k + 1) * (j + 1)) = 0 := by
    intro i j k
    have h1 := congrArg (fun F => cf F i j k) h
    simp only [cf_add, cc] at h1
    simp only [(cf_pderiv _ _ _ _).1, (cf_pderiv _ _ _ _).2.1, (cf_pderiv _ _ _ _).2.2, cf_PP] at h1
    have h2 : cf (0 : PS) i j k = 0 := by simp [cf]
    rw [h2] at h1
    push_cast at h1
    linear_combination h1
  have e1 := e 1 1 7
  have e2 := e 7 1 1
  have e3 := e 0 0 9
  have e4 := e 0 9 0
  have e5 := e 9 0 0
  have e6 := e 1 7 1
  norm_num [cP] at e1 e2 e3 e4 e5 e6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- derivative along the vector `G` of power series -/
def DG (G : Fin 3 → PS) (F : PS) : PS := G 0 * pderiv ℝ 0 F + G 1 * pderiv ℝ 1 F + G 2 * pderiv ℝ 2 F

theorem DG_mul (G : Fin 3 → PS) (F H : PS) : DG G (F * H) = DG G F * H + F * DG G H := by
  simp only [DG, Derivation.leibniz, smul_eq_mul]; ring

theorem DG_add (G : Fin 3 → PS) (F H : PS) : DG G (F + H) = DG G F + DG G H := by
  simp only [DG, map_add]; ring

theorem DG_C (G : Fin 3 → PS) (c : ℝ) : DG G (C c) = 0 := by simp [DG]

theorem DG_X (G : Fin 3 → PS) (i : Fin 3) : DG G (X i) = G i := by
  fin_cases i <;> simp [DG, pderiv_X]

/-- the polynomial `P` evaluated at three power series -/
def Psub (a : Fin 3 → PS) : PS :=
  C 5 * (a 0 ^ 1 * a 1 ^ 1 * a 2 ^ 9) + C (-30) * (a 0 ^ 1 * a 1 ^ 3 * a 2 ^ 7) + C 63 * (a 0 ^ 1 * a 1 ^ 5 * a 2 ^ 5) +
  C (-30) * (a 0 ^ 1 * a 1 ^ 7 * a 2 ^ 3) + C 5 * (a 0 ^ 1 * a 1 ^ 9 * a 2 ^ 1) + C (-30) * (a 0 ^ 3 * a 1 ^ 1 * a 2 ^ 7) +
  C (-30) * (a 0 ^ 3 * a 1 ^ 7 * a 2 ^ 1) + C 63 * (a 0 ^ 5 * a 1 ^ 1 * a 2 ^ 5) + C 63 * (a 0 ^ 5 * a 1 ^ 5 * a 2 ^ 1) +
  C (-30) * (a 0 ^ 7 * a 1 ^ 1 * a 2 ^ 3) + C (-30) * (a 0 ^ 7 * a 1 ^ 3 * a 2 ^ 1) + C 5 * (a 0 ^ 9 * a 1 ^ 1 * a 2 ^ 1)

theorem mo_eq (i j k : ℕ) (v : ℝ) : mo i j k v = C v * (X 0 ^ i * X 1 ^ j * X 2 ^ k) := by
  rw [X_pow_eq, X_pow_eq, X_pow_eq, monomial_mul_monomial, monomial_mul_monomial, ← monomial_zero_eq_C_apply, monomial_mul_monomial, mo]
  congr 1
  · congr 1
    ext t; fin_cases t <;> simp
  · simp

theorem PP_eq : PP = Psub X := by simp only [PP, Psub, mo_eq]

section
variable {S T : ℕ → Prop} {G : Fin 3 → PS}

/-- admissible degree sets -/
structure Adm (S T : ℕ → Prop) : Prop where
  a : ∀ g g', S g → S g' → T (g + g')
  b : ∀ g g', S g → T g' → 1 ≤ g → T (g + g' - 1)
  c : ∀ g, S g → 1 ≤ g
  d : ∀ g g', T g → T g' → T (g + g' - 2)
  e : ∀ g, T g → 2 ≤ g

theorem tay_X (hG : ∀ i, Dg S (G i)) (i : Fin 3) : Tay S T 1 (X i) (DG G (X i)) (X i + G i) := by
  rw [DG_X]
  refine ⟨Dg.X i, (hG i).mono fun n hn => ⟨n, hn, by omega⟩, ?_⟩
  intro k _; simp

theorem tay_mul (h : Adm S T) {d e : ℕ} {f F g H : PS} (h1 : Tay S T d f (DG G f) F) (h2 : Tay S T e g (DG G g) H) :
    Tay S T (d + e) (f * g) (DG G (f * g)) (F * H) := by
  rw [DG_mul]; exact h1.mul h.a h.b h.c h.d h.e h2

theorem tay_pow (h : Adm S T) {d : ℕ} {f F : PS} (h1 : Tay S T d f (DG G f) F) (n : ℕ) :
    Tay S T (n * d) (f ^ n) (DG G (f ^ n)) (F ^ n) := by
  induction n with
  | zero =>
    have e : DG G (1 : PS) = 0 := by simpa using DG_C G 1
    refine ⟨by simpa using Dg.one, ?_, ?_⟩ <;> intro k _ <;> simp [e]
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact tay_mul h ih h1

theorem tay_C {d : ℕ} {f F : PS} (h1 : Tay S T d f (DG G f) F) (c : ℝ) : Tay S T d (C c * f) (DG G (C c * f)) (C c * F) := by
  have e : DG G (C c * f) = C c * DG G f := by rw [DG_mul, DG_C]; ring
  rw [e]
  refine ⟨h1.h0.C_mul c, h1.h1.C_mul c, ?_⟩
  rw [show C c * F - C c * f - C c * DG G f = C c * (F - f - DG G f) by ring]
  exact h1.h2.C_mul c

theorem tay_add {d : ℕ} {f F g H : PS} (h1 : Tay S T d f (DG G f) F) (h2 : Tay S T d g (DG G g) H) :
    Tay S T d (f + g) (DG G (f + g)) (F + H) := by
  rw [DG_add]
  refine ⟨h1.h0.add h2.h0, h1.h1.add h2.h1, ?_⟩
  rw [show F + H - (f + g) - (DG G f + DG G g) = (F - f - DG G f) + (H - g - DG G g) by ring]
  exact h1.h2.add h2.h2

theorem tay_mono (h : Adm S T) (hG : ∀ i, Dg S (G i)) (i j k d : ℕ) (hd : i + j + k = d) (c : ℝ) :
    Tay S T d (C c * (X 0 ^ i * X 1 ^ j * X 2 ^ k)) (DG G (C c * (X 0 ^ i * X 1 ^ j * X 2 ^ k)))
      (C c * ((X 0 + G 0) ^ i * (X 1 + G 1) ^ j * (X 2 + G 2) ^ k)) := by
  subst hd
  have h3 := tay_mul h (tay_mul h (tay_pow h (tay_X hG 0) i) (tay_pow h (tay_X hG 1) j)) (tay_pow h (tay_X hG 2) k)
  simp only [mul_one] at h3
  exact tay_C h3 c

/-- Taylor expansion of `P (x + G)` with graded remainder -/
theorem tay_P (h : Adm S T) (hG : ∀ i, Dg S (G i)) : Tay S T 11 PP (DG G PP) (Psub fun i => X i + G i) := by
  rw [PP_eq]
  have m := tay_mono h hG
  exact tay_add (tay_add (tay_add (tay_add (tay_add (tay_add (tay_add (tay_add (tay_add (tay_add (tay_add
    (m 1 1 9 11 rfl 5) (m 1 3 7 11 rfl (-30))) (m 1 5 5 11 rfl 63)) (m 1 7 3 11 rfl (-30))) (m 1 9 1 11 rfl 5))
    (m 3 1 7 11 rfl (-30))) (m 3 7 1 11 rfl (-30))) (m 5 1 5 11 rfl 63)) (m 5 5 1 11 rfl 63)) (m 7 1 3 11 rfl (-30)))
    (m 7 3 1 11 rfl (-30))) (m 9 1 1 11 rfl 5)

end

theorem adm_ge {r : ℕ} (hr : 1 ≤ r) : Adm (r ≤ ·) (2 * r ≤ ·) :=
  ⟨fun _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by omega⟩

/-- the kernel step: if the increments start in degree `r` and `P (x + G)` is harmonic in degree `m + 8`, then `G` has no part of degree `m` -/
theorem kernel_step {m r : ℕ} (hr : 1 ≤ r) (hrm : m + 1 < 2 * r) (hm : 2 ≤ m)
    (hker : ∀ F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ, (∀ a b c, a + b + c = m + 8 → lp (gr F₀ F₁ F₂) a b c = 0) → Z3 m F₀ F₁ F₂)
    {G : Fin 3 → PS} (hG : ∀ i, Dg (r ≤ ·) (G i))
    (hQ : ∀ a b c, a + b + c = m + 8 → cf (lap (Psub fun i => X i + G i)) a b c = 0) :
    ∀ i a b c, a + b + c = m → cf (G i) a b c = 0 := by
  have t := tay_P (adm_ge hr) hG
  have hdeg : ∀ a b c : ℕ, (Finsupp.equivFunOnFinite.symm ![a, b, c] : Fin 3 →₀ ℕ).degree = a + b + c := by
    intro a b c; rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; simp
  have h1 : ∀ a b c, a + b + c = m + 10 → cf (Psub fun i => X i + G i) a b c = cf (DG G PP) a b c := by
    intro a b c e
    have h2 := t.h2 (Finsupp.equivFunOnFinite.symm ![a, b, c]) (by rw [hdeg]; rintro ⟨g, hg, h3⟩; omega)
    have h0 := t.h0 (Finsupp.equivFunOnFinite.symm ![a, b, c]) (by rw [hdeg]; omega)
    rw [map_sub, map_sub, h0] at h2
    simp only [cf]; linarith
  have h2 : ∀ a b c, a + b + c = m + 8 → lp (gr (cf (G 0)) (cf (G 1)) (cf (G 2))) a b c = 0 := by
    intro a b c e
    rw [← hQ a b c e, cf_lap, h1 _ _ _ (by omega), h1 _ _ _ (by omega), h1 _ _ _ (by omega)]
    simp only [DG, cf_grad, lp]
  have h3 := hker _ _ _ h2
  intro i a b c e
  have h4 := h3 a b c e
  fin_cases i
  · exact h4.1
  · exact h4.2.1
  · exact h4.2.2

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- `r²` -/
def R2 : PS := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

/-- the functional `nu` on power series -/
def Nu (F : PS) : ℝ := nu (cf F)

theorem Nu_add (F G : PS) : Nu (F + G) = Nu F + Nu G := by
  simp only [Nu, nu, cf_add]; ring

theorem Nu_C (c : ℝ) (F : PS) : Nu (C c * F) = c * Nu F := by
  have h : ∀ i j k, cf (C c * F) i j k = c * cf F i j k := fun i j k => by rw [cf, coeff_C_mul]; rfl
  simp only [Nu, nu, h]; ring

theorem Nu_zero : Nu 0 = 0 := by simpa using Nu_C 0 0

theorem Nu_sum {ι : Type*} (s : Finset ι) (f : ι → PS) : Nu (∑ i ∈ s, f i) = ∑ i ∈ s, Nu (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nu_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nu_add, ih]

theorem Nu_lap (F : Fin 3 → PS) : Nu (lap (DG F PP)) = 0 := by
  rw [Nu, ← nu_lp_gr (cf (F 0)) (cf (F 1)) (cf (F 2))]
  congr 1
  funext a b c
  rw [cf_lap]
  simp only [DG, cf_grad, lp]

theorem lap_add (F G : PS) : lap (F + G) = lap F + lap G := by
  simp only [lap, Fin.sum_univ_three, map_add]; ring

theorem lap_C (c : ℝ) (F : PS) : lap (C c * F) = C c * lap F := by
  simp only [lap, Fin.sum_univ_three, Derivation.leibniz, smul_eq_mul, pderiv_C, map_zero, mul_zero, add_zero, map_add]
  ring

theorem X_pderiv (i : Fin 3) (H : PS) (k : Fin 3 →₀ ℕ) : coeff k (X i * pderiv ℝ i H) = k i * coeff k H := by
  classical
  rcases eq_or_ne (k i) 0 with h | h
  · rw [h, X, coeff_monomial_mul, if_neg]
    · simp
    · rw [Finsupp.single_le_iff]; omega
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3 →₀ ℕ, k = Finsupp.single i 1 + l :=
      ⟨k - Finsupp.single i 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm⟩
    rw [X, coeff_add_monomial_mul, coeff_pderiv, add_comm l]
    simp; ring

/-- Euler's identity -/
theorem euler {d : ℕ} {H : PS} (h : Dg (· = d) H) : DG X H = C (d : ℝ) * H := by
  ext k
  rw [DG, map_add, map_add, X_pderiv, X_pderiv, X_pderiv, coeff_C_mul]
  by_cases hk : k.degree = d
  · rw [← hk, Finsupp.degree_eq_sum, Fin.sum_univ_three]; push_cast; ring
  · rw [h k hk]; ring

theorem lap_R2 {d : ℕ} {H : PS} (h : Dg (· = d) H) : lap (R2 * H) = C (6 + 4 * (d : ℝ)) * H + R2 * lap H := by
  have e := euler h
  have e2 : (C (6 + 4 * (d : ℝ)) : PS) = 6 + 4 * C (d : ℝ) := by
    rw [map_add, map_mul]; congr 1
  rw [e2, add_mul, mul_assoc, ← e]
  have h2 : ∀ i, pderiv ℝ i (2 : PS) = 0 := fun i => by
    rw [show (2 : PS) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  simp only [lap, R2, DG, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, pderiv_X, map_nsmul,
    nsmul_eq_mul]
  simp [h2]
  ring

theorem Dg_R2 {d : ℕ} {H : PS} (h : Dg (· = d) H) : Dg (· = d + 2) (R2 * H) := by
  have h1 : ∀ i : Fin 3, Dg (· = 2) (X i ^ 2 : PS) := fun i => by
    rw [pow_two]; exact (Dg.X i).mul (Dg.X i) (by rintro _ _ rfl rfl; rfl)
  exact (((h1 0).add (h1 1)).add (h1 2)).mul h (by rintro _ _ rfl rfl; omega)

theorem Dg_R2_pow {d : ℕ} {H : PS} (h : Dg (· = d) H) (j : ℕ) : Dg (· = d + 2 * j) (R2 ^ j * H) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ', mul_assoc]; exact (Dg_R2 ih).mono fun n hn => by omega

theorem lap_R2_pow {d : ℕ} {H : PS} (h : Dg (· = d) H) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ lap (R2 ^ (j + 1) * H) = C c * (R2 ^ j * H) + R2 ^ (j + 1) * lap H := by
  induction j with
  | zero => exact ⟨6 + 4 * d, by positivity, by simpa using lap_R2 h⟩
  | succ j ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨c + (6 + 4 * ((d + 2 * (j + 1) : ℕ) : ℝ)), by positivity, ?_⟩
    rw [pow_succ' R2 (j + 1), mul_assoc, lap_R2 (Dg_R2_pow h (j + 1)), e]
    generalize 6 + 4 * ((d + 2 * (j + 1) : ℕ) : ℝ) = x
    rw [map_add]
    ring

theorem DG_smul (A : PS) (F : Fin 3 → PS) (H : PS) : A * DG F H = DG (fun i => A * F i) H := by simp only [DG]; ring

/-- `nu` kills all `r^(22-2k) D_{2k}` when the parts `D_{2k}` lie in the Jacobian ideal and solve the linearised equation
with a radial coefficient -/
theorem nu_radial {D : ℕ → PS} {β : ℕ → ℝ} (hJ : ∀ k ≤ 11, ∃ F, D k = DG F PP) (hhom : ∀ k ≤ 11, Dg (· = 2 * k) (D k))
    (heq : ∀ k ≤ 11, lap (D k) = ∑ j ∈ range k, C (β j) * (R2 ^ j * D (k - 1 - j))) (k : ℕ) (hk : k ≤ 11) :
    Nu (R2 ^ (11 - k) * D k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨F, hF⟩ := hJ k hk
    obtain ⟨c, hc, e⟩ := lap_R2_pow (hhom k hk) (11 - k)
    have h1 : Nu (lap (R2 ^ (11 - k + 1) * D k)) = 0 := by rw [hF, DG_smul, Nu_lap]
    rw [e, Nu_add, Nu_C, heq k hk, Finset.mul_sum, Nu_sum, Finset.sum_eq_zero, add_zero] at h1
    · exact (mul_eq_zero.1 h1).resolve_left hc.ne'
    · intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [show R2 ^ (11 - k + 1) * (C (β j) * (R2 ^ j * D (k - 1 - j))) = C (β j) * (R2 ^ (11 - k + 1 + j) * D (k - 1 - j)) by ring,
        Nu_C, show 11 - k + 1 + j = 11 - (k - 1 - j) by omega, ih _ (by omega) (by omega), mul_zero]

/-- the contradiction in degree 24 -/
theorem degree24 {D : ℕ → PS} {β : ℕ → ℝ} (hJ : ∀ k ≤ 11, ∃ F, D k = DG F PP) (hhom : ∀ k ≤ 11, Dg (· = 2 * k) (D k))
    (heq : ∀ k ≤ 11, lap (D k) = ∑ j ∈ range k, C (β j) * (R2 ^ j * D (k - 1 - j))) {E Z : PS} {F : Fin 3 → PS} {κ s : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) (hZ : lap Z = PP * PP) (hE : E = DG F PP + C (-κ) * Z)
    (h24 : lap E = ∑ j ∈ range 12, C (β j) * (R2 ^ j * D (11 - j)) + C s * (PP * PP)) : False := by
  have h1 : Nu (lap E) = -κ * Nu (PP * PP) := by rw [hE, lap_add, Nu_add, Nu_lap, lap_C, Nu_C, hZ, zero_add]
  have h2 : Nu (lap E) = s * Nu (PP * PP) := by
    rw [h24, Nu_add, Nu_C, Nu_sum, Finset.sum_eq_zero, zero_add]
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h3 := nu_radial hJ hhom heq (11 - j) (by omega)
    rw [Nu_C, show 11 - (11 - j) = j by omega] at *
    rw [h3, mul_zero]
  have h3 : Nu (PP * PP) = 7876723712457600 := nu_sq
  rw [h2, h3] at h1
  linarith

/-- `P²` lies in the Jacobian ideal -/
theorem PP_sq_mem : PP * PP = DG (fun i => C (1 / 11) * PP * X i) PP := by
  have h : Dg (· = 11) PP := (tay_P (S := (1 ≤ ·)) (T := (2 * 1 ≤ ·)) (G := fun _ => 0) (adm_ge le_rfl) (fun _ k _ => by simp)).h0
  rw [← DG_smul, euler h, mul_mul_mul_comm, ← map_mul]
  norm_num

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

theorem Dg.lap {A : ℕ → Prop} {F : PS} (h : Dg A F) : Dg (fun n => A (n + 2)) (lap F) := by
  rw [Mo488270.lap, Fin.sum_univ_three]
  exact (((h.pderiv 0).pderiv 0).add ((h.pderiv 1).pderiv 1)).add ((h.pderiv 2).pderiv 2)

theorem ix_eta (k : Fin 3 →₀ ℕ) : (Finsupp.equivFunOnFinite.symm ![k 0, k 1, k 2] : Fin 3 →₀ ℕ) = k := by
  ext j; fin_cases j <;> simp

theorem ix_deg (a b c : ℕ) : (Finsupp.equivFunOnFinite.symm ![a, b, c] : Fin 3 →₀ ℕ).degree = a + b + c := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; simp

theorem Dg.cf {A : ℕ → Prop} {F : PS} (h : Dg A F) {a b c : ℕ} (hn : ¬ A (a + b + c)) : cf F a b c = 0 :=
  h _ (by rwa [ix_deg])

/-- removing one degree -/
theorem Dg.remove {A : ℕ → Prop} {F : PS} {m : ℕ} (h : Dg A F) (h' : ∀ a b c, a + b + c = m → Mo488270.cf F a b c = 0) :
    Dg (fun n => A n ∧ n ≠ m) F := by
  intro k hk
  by_cases hA : A k.degree
  · have e : k.degree = m := by by_contra hne; exact hk ⟨hA, hne⟩
    have := h' (k 0) (k 1) (k 2) (by rw [← e, Finsupp.degree_eq_sum, Fin.sum_univ_three])
    rwa [Mo488270.cf, ix_eta] at this
  · exact h k hA

theorem Dg_PP : Dg (· = 11) PP :=
  (tay_P (S := (1 ≤ ·)) (T := (2 * 1 ≤ ·)) (G := fun _ => 0) (adm_ge le_rfl) (fun _ k _ => by simp)).h0

section
variable {G : Fin 3 → PS} {βB b4 : PS}

/-- below degree 20 the increment `P (x + G) - P` has a Laplacian of the same order of vanishing -/
theorem lap_order (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - b4 * (βB * PP)))
    (hpde : Dg (20 ≤ ·) (lap (βB * Psub fun i => X i + G i) - b4 * (βB * Psub fun i => X i + G i)))
    {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 10) (hG : ∀ i, Dg (r ≤ ·) (G i)) : Dg (10 + r ≤ ·) (lap (Psub fun i => X i + G i)) := by
  have t := tay_P (adm_ge hr) hG
  set Q := Psub fun i => X i + G i with hQ
  have hE : Dg (10 + r ≤ ·) (Q - PP) := by
    rw [show Q - PP = DG G PP + (Q - PP - DG G PP) by ring]
    exact (t.h1.mono (by rintro n ⟨g, hg, e⟩; omega)).add (t.h2.mono (by rintro n ⟨g, hg, e⟩; omega))
  have hall : ∀ F : PS, Dg (fun _ => True) F := fun F k hk => absurd trivial hk
  have e1 : lap Q = ((lap (βB * Q) - b4 * (βB * Q)) - (lap (βB * PP) - b4 * (βB * PP))) + (b4 * βB) * (Q - PP) + C (-1) * lap ((βB - 1) * (Q - PP)) := by
    have h1 : lap (βB * Q) = lap (βB * PP) + lap (Q - PP) + lap ((βB - 1) * (Q - PP)) := by
      rw [← lap_add, ← lap_add]; congr 1; ring
    have h2 : lap Q = lap PP + lap (Q - PP) := by rw [← lap_add]; congr 1; ring
    rw [lap_PP, zero_add] at h2
    rw [h1, h2, map_neg, map_one]; ring
  rw [e1]
  refine Dg.add (Dg.add ((hpde.sub hP).mono fun n hn => by omega) ((hall _).mul hE fun i j _ hj => by omega)) (Dg.C_mul ?_ _)
  exact (hβ.mul hE (D := (12 + r ≤ ·)) fun i j hi hj => by omega).lap.mono fun n hn => by omega

/-- after normalisation the increments have degree 7 or at least 9 -/
theorem chain (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - b4 * (βB * PP)))
    (hpde : Dg (20 ≤ ·) (lap (βB * Psub fun i => X i + G i) - b4 * (βB * Psub fun i => X i + G i)))
    (hG : ∀ i, Dg (3 ≤ ·) (G i)) : ∀ i, Dg (fun n => n = 7 ∨ 9 ≤ n) (G i) := by
  have up : ∀ m, 3 ≤ m → m ≤ 6 → (∀ F₀ F₁ F₂ : ℕ → ℕ → ℕ → ℝ, (∀ a b c, a + b + c = m + 8 → lp (gr F₀ F₁ F₂) a b c = 0) → Z3 m F₀ F₁ F₂) →
      (∀ i, Dg (m ≤ ·) (G i)) → ∀ i, Dg (m + 1 ≤ ·) (G i) := by
    intro m h3 h6 hk hm i
    have h := kernel_step (m := m) (r := m) (by omega) (by omega) (by omega) hk hm
      (fun a b c e => (lap_order hβ hP hpde (by omega) (by omega) hm).cf (by omega)) i
    exact ((hm i).remove h).mono fun n hn => by omega
  have h7 := up 6 (by omega) (by omega) (fun _ _ _ h => ker6 h) (up 5 (by omega) (by omega) (fun _ _ _ h => ker5 h)
    (up 4 (by omega) (by omega) (fun _ _ _ h => ker4 h) (up 3 (by omega) (by omega) (fun _ _ _ h => ker3 h) hG)))
  intro i
  have h := kernel_step (m := 8) (r := 7) (by omega) (by omega) (by omega) (fun _ _ _ h => ker8 h) h7
    (fun a b c e => (lap_order hβ hP hpde (by omega) (by omega) h7).cf (by omega)) i
  exact ((h7 i).remove h).mono fun n hn => by omega

end

/-- homogeneous part -/
def hp (n : ℕ) (F : PS) : PS := fun k => if k.degree = n then coeff k F else 0

theorem coeff_hp (n : ℕ) (F : PS) (k : Fin 3 →₀ ℕ) : coeff k (hp n F) = if k.degree = n then coeff k F else 0 := rfl

theorem Dg_hp (n : ℕ) (F : PS) : Dg (· = n) (hp n F) := fun k hk => by rw [coeff_hp, if_neg hk]

theorem hp_add (n : ℕ) (F H : PS) : hp n (F + H) = hp n F + hp n H := by
  ext k; rw [map_add, coeff_hp, coeff_hp, coeff_hp, map_add]; split_ifs <;> simp

theorem hp_zero_of {A : ℕ → Prop} {F : PS} (h : Dg A F) {n : ℕ} (hn : ¬ A n) : hp n F = 0 := by
  ext k; rw [coeff_hp]; split_ifs with e
  · exact h k (e ▸ hn)
  · simp

theorem hp_mul {n d : ℕ} {A H : PS} (h : Dg (· = d) H) : hp (n + d) (A * H) = hp n A * H := by
  ext k
  rw [coeff_hp]
  split_ifs with e
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp' => ?_
    have e2 : k.degree = p.1.degree + p.2.degree := by rw [← mem_antidiagonal.1 hp', map_add]
    by_cases h2 : p.2.degree = d
    · rw [coeff_hp, if_pos (by omega)]
    · rw [h _ h2, mul_zero, mul_zero]
  · exact ((Dg_hp n A).mul h (D := (· = n + d)) (by rintro _ _ rfl rfl; rfl) k e).symm

theorem hp_DG (n : ℕ) (G : Fin 3 → PS) : hp (n + 10) (DG G PP) = DG (fun i => hp n (G i)) PP := by
  have h : ∀ i, Dg (· = 10) (pderiv ℝ i PP) := fun i => (Dg_PP.pderiv i).mono fun n hn => by omega
  simp only [DG, hp_add, hp_mul (h _)]

/-- the even parts of `βB * P (x + G)` up to degree 24 lie in the Jacobian ideal -/
theorem even_parts {G : Fin 3 → PS} {βB : PS} (hβ : Dg Even βB) (hG : ∀ i, Dg (fun n => n = 7 ∨ 9 ≤ n) (G i)) (k : ℕ) (hk : k ≤ 12) :
    ∃ F, hp (2 * k) (βB * Psub fun i => X i + G i) = DG F PP := by
  have t := tay_P (S := fun n => n = 7 ∨ 9 ≤ n) (T := fun n => n = 14 ∨ 16 ≤ n)
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ _ => by omega, fun _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by omega⟩ hG
  set Q := Psub fun i => X i + G i
  have e : βB * Q = βB * PP + DG (fun i => βB * G i) PP + βB * (Q - PP - DG G PP) := by rw [← DG_smul]; ring
  have h1 : hp (2 * k) (βB * PP) = 0 := by
    refine hp_zero_of (hβ.mul Dg_PP (D := Odd) ?_) (by simp)
    rintro i _ hi rfl; exact hi.add_odd (by decide)
  have h2 : hp (2 * k) (βB * (Q - PP - DG G PP)) = 0 := by
    refine hp_zero_of (hβ.mul t.h2 (D := fun n => Odd n ∨ 25 ≤ n) ?_) ?_
    · rintro i j hi ⟨g, hg, hj⟩
      rcases hg with rfl | hg
      · left; obtain rfl : j = 23 := by omega
        exact hi.add_odd (by decide)
      · right; omega
    · rintro (h | h)
      · exact absurd h (by simp)
      · omega
  rw [e, hp_add, hp_add, h1, h2, zero_add, add_zero]
  rcases le_or_gt 5 k with h | h
  · obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 10 := ⟨2 * k - 10, by omega⟩
    exact ⟨_, by rw [hn, hp_DG]⟩
  · refine ⟨fun _ => 0, ?_⟩
    have h3 : Dg (10 ≤ ·) (DG (fun i => βB * G i) PP) := by
      have h4 : ∀ i, Dg (10 ≤ ·) (βB * G i * pderiv ℝ i PP) := fun i =>
        Dg.mul (A := fun _ => True) (fun k hk => absurd trivial hk) (Dg_PP.pderiv i) fun a b _ hb => by omega
      exact ((h4 0).add (h4 1)).add (h4 2)
    rw [hp_zero_of h3 (by omega)]
    simp [DG]

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- a radial polynomial -/
def rad (β : ℕ → ℝ) : PS := ∑ j ∈ range 12, C (β j) * R2 ^ j

theorem Dg_R2p (j : ℕ) : Dg (· = 2 * j) (R2 ^ j) := by
  simpa using Dg_R2_pow (d := 0) (H := 1) Dg.one j

theorem hp_C (n : ℕ) (c : ℝ) (F : PS) : hp n (C c * F) = C c * hp n F := by
  ext k; rw [coeff_hp, coeff_C_mul, coeff_C_mul, coeff_hp]; split_ifs <;> simp

theorem hp_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → PS) : hp n (∑ i ∈ s, f i) = ∑ i ∈ s, hp n (f i) := by
  ext k; rw [coeff_hp, map_sum, map_sum]; simp only [coeff_hp]; split_ifs <;> simp

theorem hp_self {n : ℕ} {F : PS} (h : Dg (· = n) F) : hp n F = F := by
  ext k; rw [coeff_hp]; split_ifs with e
  · rfl
  · exact (h k e).symm

theorem hp_pderiv (n : ℕ) (i : Fin 3) (F : PS) : hp n (pderiv ℝ i F) = pderiv ℝ i (hp (n + 1) F) := by
  ext k; rw [coeff_hp, coeff_pderiv, coeff_pderiv, coeff_hp, map_add, Finsupp.degree_single]
  by_cases h : k.degree = n <;> simp [h]

theorem hp_lap (n : ℕ) (F : PS) : hp n (lap F) = lap (hp (n + 2) F) := by
  simp only [lap, Fin.sum_univ_three, hp_add, hp_pderiv]

theorem hp_rad (β : ℕ → ℝ) (D : PS) {n : ℕ} (hn : n ≤ 11) :
    hp (2 * n) (rad β * D) = ∑ j ∈ range (n + 1), C (β j) * (R2 ^ j * hp (2 * (n - j)) D) := by
  have e : rad β * D = ∑ j ∈ range 12, C (β j) * (D * R2 ^ j) := by
    rw [rad, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ j ∈ range (n + 1), C (β j) * (R2 ^ j * hp (2 * (n - j)) D) = hp (2 * n) (C (β j) * (D * R2 ^ j)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [hp_C, show 2 * n = 2 * (n - j) + 2 * j by omega, hp_mul (Dg_R2p j), mul_comm (R2 ^ j)]
  rw [e, hp_sum, Finset.sum_congr rfl h1]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
  have hj' : n < j := by simpa using hj
  rw [hp_C, hp_zero_of (A := (2 * j ≤ ·)) (Dg.mul (A := fun _ => True) (fun k hk => absurd trivial hk) (Dg_R2p j) fun a b _ hb => by omega) (by omega), mul_zero]

theorem DG_add_left (F F' : Fin 3 → PS) (H : PS) : DG F H + DG F' H = DG (fun i => F i + F' i) H := by simp only [DG]; ring

theorem hp_ideal (n : ℕ) (F : Fin 3 → PS) : ∃ F', hp n (DG F PP) = DG F' PP := by
  rcases le_or_gt 10 n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    exact ⟨_, hp_DG m F⟩
  · refine ⟨fun _ => 0, ?_⟩
    have h4 : ∀ i, Dg (10 ≤ ·) (F i * pderiv ℝ i PP) := fun i =>
      Dg.mul (A := fun _ => True) (fun k hk => absurd trivial hk) (Dg_PP.pderiv i) fun a b _ hb => by omega
    have h3 : Dg (10 ≤ ·) (DG F PP) := ((h4 0).add (h4 1)).add (h4 2)
    rw [hp_zero_of h3 (by omega)]
    simp [DG]

/-- step 4 of the argument: no normalised map with a radial factor exists -/
theorem core4 {G : Fin 3 → PS} {βB A Z D : PS} {β : ℕ → ℝ} {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hβe : Dg Even βB) (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - rad β * (βB * PP)))
    (hG : ∀ i, Dg (3 ≤ ·) (G i)) (hZd : Dg (· = 24) Z) (hZ : lap Z = PP * PP)
    (hD : Dg (25 ≤ ·) (D - (βB * (Psub fun i => X i + G i) + A * (PP * PP) + C (-κ) * Z)))
    (heq : Dg (23 ≤ ·) (lap D - rad β * D - C s * (PP * PP))) : False := by
  have hall : ∀ F : PS, Dg (fun _ => True) F := fun F k hk => absurd trivial hk
  have hPP : Dg (· = 22) (PP * PP) := Dg_PP.mul Dg_PP (by rintro _ _ rfl rfl; rfl)
  set Q := Psub fun i => X i + G i with hQ
  set R := D - (βB * Q + A * (PP * PP) + C (-κ) * Z) with hR
  have eD : D = βB * Q + (A * (PP * PP) + C (-κ) * Z + R) := by rw [hR]; ring
  have hX : Dg (22 ≤ ·) (A * (PP * PP) + C (-κ) * Z + R) :=
    (((hall A).mul hPP fun i j _ hj => by omega).add ((hZd.C_mul _).mono fun n hn => by omega)).add (hD.mono fun n hn => by omega)
  have hpde : Dg (20 ≤ ·) (lap (βB * Q) - rad β * (βB * Q)) := by
    have e : lap (βB * Q) - rad β * (βB * Q) = (lap D - rad β * D - C s * (PP * PP)) + C s * (PP * PP) -
        lap (A * (PP * PP) + C (-κ) * Z + R) + rad β * (A * (PP * PP) + C (-κ) * Z + R) := by
      have h1 : lap D = lap (βB * Q) + lap (A * (PP * PP) + C (-κ) * Z + R) := by rw [← lap_add, ← eD]
      rw [h1]
      linear_combination (-(rad β)) * eD
    rw [e]
    exact (((heq.mono fun n hn => by omega).add ((hPP.C_mul s).mono fun n hn => by omega)).sub (hX.lap.mono fun n hn => by omega)).add
      ((hall _).mul hX fun i j _ hj => by omega)
  have hG' := chain hβ hP hpde hG
  have hparts : ∀ k ≤ 12, ∃ F, hp (2 * k) D = DG F PP + C (-κ) * hp (2 * k) Z := by
    intro k hk
    obtain ⟨F₁, h1⟩ := even_parts hβe hG' k hk
    obtain ⟨F₂, h2⟩ := hp_ideal (2 * k) (fun i => A * (C (1 / 11) * PP * X i))
    rw [← DG_smul, ← PP_sq_mem] at h2
    refine ⟨fun i => F₁ i + F₂ i, ?_⟩
    rw [eD, hp_add, hp_add, hp_add, h1, h2, hp_C, hp_zero_of hD (by omega), add_zero, ← add_assoc, DG_add_left]
  have hlap : ∀ n ≤ 11, lap (hp (2 * (n + 1)) D) = ∑ j ∈ range (n + 1), C (β j) * (R2 ^ j * hp (2 * (n - j)) D) +
      C s * hp (2 * n) (PP * PP) := by
    intro n hn
    have e : lap D = rad β * D + C s * (PP * PP) + (lap D - rad β * D - C s * (PP * PP)) := by ring
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, ← hp_lap, e, hp_add, hp_add, hp_rad β D hn, hp_C, hp_zero_of heq (by omega), add_zero]
  obtain ⟨F, hF⟩ := hparts 12 le_rfl
  refine degree24 (D := fun k => hp (2 * k) D) (β := β) (E := hp 24 D) (Z := Z) (F := F) (κ := κ) (s := s) ?_ ?_ ?_ hκ hs hZ ?_ ?_
  · intro k hk
    obtain ⟨F, h⟩ := hparts k (by omega)
    exact ⟨F, by rw [h, hp_zero_of hZd (by omega), mul_zero, add_zero]⟩
  · intro k _; exact Dg_hp _ _
  · intro k hk
    rcases k with _ | n
    · ext k
      simpa using ((Dg_hp 0 D).lap) k (by omega)
    · have h := hlap n (by omega)
      rw [hp_zero_of hPP (by omega), mul_zero, add_zero] at h
      simpa using h
  · simpa [hp_self hZd] using hF
  · have h := hlap 11 le_rfl
    rw [show 2 * 11 = 22 from rfl, hp_self hPP] at h
    simpa using h

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- a polynomial in `r²` -/
def pr (p : Polynomial ℝ) : PS := p.eval₂ (C : ℝ →+* PS) R2

theorem pr_even (p : Polynomial ℝ) : Dg Even (pr p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [pr, Polynomial.eval₂_add] using hp.add hq
  | monomial n a =>
    rw [pr, Polynomial.eval₂_monomial]
    exact ((Dg_R2p n).C_mul a).mono fun m hm => by subst hm; simp

theorem lap_sub_C (F H : PS) (c : ℝ) : lap (F - C c * H) = lap F - C c * lap H := by
  rw [show F - C c * H = F + C (-c) * H by rw [map_neg]; ring, lap_add, lap_C, map_neg]; ring

/-- the radial solution of the linearised equation through `P`, up to order `N` -/
theorem radial_step (b : Polynomial ℝ) (N : ℕ) : ∃ q p : Polynomial ℝ,
    lap ((1 + R2 * pr q) * PP) - pr b * ((1 + R2 * pr q) * PP) = R2 ^ N * pr p * PP := by
  induction N with
  | zero =>
    refine ⟨0, -b, ?_⟩
    simp [pr, lap_PP, Polynomial.eval₂_neg]
  | succ N ih =>
    obtain ⟨q, p, h⟩ := ih
    obtain ⟨c, hc, e⟩ := lap_R2_pow Dg_PP N
    rw [lap_PP, mul_zero, add_zero] at e
    set t := p.coeff 0 / c with ht
    refine ⟨q - Polynomial.C t * Polynomial.X ^ N, p.divX + Polynomial.C t * b, ?_⟩
    have hp : pr p = R2 * pr p.divX + C t * C c := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add p]
      rw [← map_mul, ht, div_mul_cancel₀ _ hc.ne']
      simp only [pr, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
      ring
    have h1 : pr (q - Polynomial.C t * Polynomial.X ^ N) = pr q - C t * R2 ^ N := by
      simp [pr, Polynomial.eval₂_sub, Polynomial.eval₂_mul]
    have h2 : pr (p.divX + Polynomial.C t * b) = pr p.divX + C t * pr b := by
      simp [pr, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [h1, h2, show (1 + R2 * (pr q - C t * R2 ^ N)) * PP = (1 + R2 * pr q) * PP - C t * (R2 ^ (N + 1) * PP) by ring,
      lap_sub_C, e]
    rw [hp] at h
    linear_combination h

/-- the radial factor needed in `core4` -/
theorem exists_radial (β : ℕ → ℝ) : ∃ βB : PS, Dg Even βB ∧ Dg (2 ≤ ·) (βB - 1) ∧
    Dg (20 ≤ ·) (lap (βB * PP) - rad β * (βB * PP)) := by
  have hall : ∀ F : PS, Dg (fun _ => True) F := fun F k hk => absurd trivial hk
  have hb : rad β = pr (∑ j ∈ range 12, Polynomial.C (β j) * Polynomial.X ^ j) := by
    simp [rad, pr, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul]
  obtain ⟨q, p, h⟩ := radial_step (∑ j ∈ range 12, Polynomial.C (β j) * Polynomial.X ^ j) 5
  have hR : Dg (· = 2) R2 := by simpa using Dg_R2p 1
  refine ⟨1 + R2 * pr q, ?_, ?_, ?_⟩
  · refine (Dg.one.mono fun n hn => by subst hn; simp).add (hR.mul (pr_even q) ?_)
    rintro _ j rfl hj; exact (by decide : Even 2).add hj
  · rw [add_sub_cancel_left]; exact hR.mul (hall _) fun i j hi _ => by omega
  · rw [hb, h]
    exact ((Dg_R2p 5).mul (hall _) (D := (10 ≤ ·)) fun i j hi _ => by omega).mul Dg_PP fun i j hi hj => by omega

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- uniqueness for the Cauchy problem on `x = 0`, up to a given total degree -/
theorem cauchy_unique {U T : PS} {N : ℕ} (c : ℝ) (hd : ∀ k : Fin 3 →₀ ℕ, k 0 < 2 → k.degree < N → coeff k U = coeff k T)
    (he : ∀ k : Fin 3 →₀ ℕ, k.degree + 2 < N → coeff k (lap U - C c * U ^ 5) = coeff k (lap T - C c * T ^ 5)) :
    ∀ n ≤ N, Dg (n ≤ ·) (U - T) := by
  intro n
  induction n with
  | zero => intro _ k hk; exact absurd (Nat.zero_le _) hk
  | succ n ih =>
    intro hn
    have hE := ih (by omega)
    have h5 : Dg (n ≤ ·) (U ^ 5 - T ^ 5) := by
      obtain ⟨W, hW⟩ := sub_dvd_pow_sub_pow U T 5
      rw [hW]
      exact hE.mul (B := fun _ => True) (fun k hk => absurd trivial hk) fun a b ha _ => by omega
    have key : ∀ m, ∀ k : Fin 3 →₀ ℕ, k 0 = m → k.degree = n → coeff k (U - T) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro k hk hkn
        by_cases h2 : k 0 < 2
        · rw [map_sub, hd k h2 (by omega), sub_self]
        · obtain ⟨l, rfl⟩ : ∃ l : Fin 3 →₀ ℕ, k = l + Finsupp.single 0 2 :=
            ⟨k - Finsupp.single 0 2, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
          have hl : l.degree + 2 = n := by rw [← hkn, map_add, Finsupp.degree_single]
          have hl0 : l 0 + 2 = m := by rw [← hk]; simp
          have two : ∀ i : Fin 3, l + Finsupp.single i 1 + Finsupp.single i 1 = l + Finsupp.single i 2 := fun i => by
            rw [add_assoc, ← Finsupp.single_add]
          have e1 : coeff l (lap (U - T)) = 0 := by
            have h6 := he l (by omega)
            have h7 := h5 l (by omega)
            rw [map_sub, map_sub, coeff_C_mul, coeff_C_mul] at h6
            rw [map_sub] at h7
            have h8 : lap (U - T) = lap U - lap T := by simp only [lap, Fin.sum_univ_three, map_sub]; ring
            rw [h8, map_sub]
            linear_combination h6 + c * h7
          have z : ∀ i : Fin 3, i ≠ 0 → coeff (l + Finsupp.single i 2) (U - T) = 0 := by
            intro i hi
            refine ihm (l 0) (by omega) _ (by simp [hi]) ?_
            rw [map_add, Finsupp.degree_single, hl]
          simp only [lap, Fin.sum_univ_three, map_add, coeff_pderiv, two] at e1
          rw [z 1 (by decide), z 2 (by decide), zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at e1
          have p1 : (((l + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 0 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have p2 : ((l 0 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          exact ((mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right p2)).resolve_right p1)
    intro k hk
    rcases Nat.lt_or_ge k.degree n with h | h
    · exact hE k (by omega)
    · exact key _ k rfl (by omega)

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

theorem Dg.all (F : PS) : Dg (fun _ => True) F := fun k hk => absurd trivial hk

theorem Dg.mul_left {n : ℕ} {F : PS} (h : Dg (n ≤ ·) F) (H : PS) : Dg (n ≤ ·) (H * F) :=
  (Dg.all H).mul h fun i j _ hj => by omega

theorem Dg.mul_ge {m n : ℕ} {F H : PS} (h : Dg (m ≤ ·) F) (h' : Dg (n ≤ ·) H) : Dg (m + n ≤ ·) (F * H) :=
  h.mul h' fun i j hi hj => by omega

theorem Dg.weak {m n : ℕ} {F : PS} (h : Dg (m ≤ ·) F) (hn : n ≤ m) : Dg (n ≤ ·) F := h.mono fun k hk => by omega

theorem Dg.of_eq {m n : ℕ} {F : PS} (h : Dg (· = m) F) (hn : n ≤ m) : Dg (n ≤ ·) F := h.mono fun k hk => by omega

theorem Dg.lap_ge {m n : ℕ} {F : PS} (h : Dg (m ≤ ·) F) (hn : n + 2 ≤ m) : Dg (n ≤ ·) (Mo488270.lap F) := h.lap.mono fun k hk => by omega

/-- the linear part of the Laplacian of `P (x + G)` -/
theorem kernel_lin {m r : ℕ} (hr : 1 ≤ r) (hrm : m + 1 < 2 * r) (hm : 2 ≤ m) {G : Fin 3 → PS} (hG : ∀ i, Dg (r ≤ ·) (G i)) :
    hp (m + 8) (lap (Psub fun i => X i + G i)) = hp (m + 8) (lap (DG G PP)) := by
  have t := tay_P (adm_ge hr) hG
  rw [show (Psub fun i => X i + G i) = PP + DG G PP + ((Psub fun i => X i + G i) - PP - DG G PP) by ring, lap_add, lap_add, hp_add, hp_add,
    hp_zero_of t.h0.lap (by omega), hp_zero_of t.h2.lap (by rintro ⟨g, hg, h3⟩; omega)]
  ring

theorem lp_gr_eq (G : Fin 3 → PS) (a b c : ℕ) : lp (gr (cf (G 0)) (cf (G 1)) (cf (G 2))) a b c = cf (lap (DG G PP)) a b c := by
  rw [cf_lap]; simp only [DG, cf_grad, lp]

theorem cf_hp {n : ℕ} (F : PS) {a b c : ℕ} (h : a + b + c = n) : cf (hp n F) a b c = cf F a b c := by
  rw [cf, coeff_hp, if_pos (by rw [ix_deg]; exact h)]; rfl

section
variable {G : Fin 3 → PS} {βB b4 E : PS}

theorem Q_order {r : ℕ} (hr : 1 ≤ r) (hG : ∀ i, Dg (r ≤ ·) (G i)) : Dg (10 + r ≤ ·) ((Psub fun i => X i + G i) - PP) := by
  have t := tay_P (adm_ge hr) hG
  rw [show (Psub fun i => X i + G i) - PP = DG G PP + ((Psub fun i => X i + G i) - PP - DG G PP) by ring]
  exact (t.h1.mono (by rintro n ⟨g, hg, e⟩; omega)).add (t.h2.mono (by rintro n ⟨g, hg, e⟩; omega))

theorem lap_order' (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - b4 * (βB * PP)))
    (hpde : Dg (20 ≤ ·) (lap (βB * Psub fun i => X i + G i) - (b4 + E) * (βB * Psub fun i => X i + G i)))
    {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 10) (hG : ∀ i, Dg (r ≤ ·) (G i)) :
    Dg (10 + r ≤ ·) (lap (Psub fun i => X i + G i) - E * (βB * Psub fun i => X i + G i)) := by
  have hE := Q_order hr hG
  set Q := Psub fun i => X i + G i with hQ
  have e1 : lap Q - E * (βB * Q) = ((lap (βB * Q) - (b4 + E) * (βB * Q)) - (lap (βB * PP) - b4 * (βB * PP))) + (b4 * βB) * (Q - PP) + C (-1) * lap ((βB - 1) * (Q - PP)) := by
    have h1 : lap (βB * Q) = lap (βB * PP) + lap (Q - PP) + lap ((βB - 1) * (Q - PP)) := by
      rw [← lap_add, ← lap_add]; congr 1; ring
    have h2 : lap Q = lap PP + lap (Q - PP) := by rw [← lap_add]; congr 1; ring
    rw [lap_PP, zero_add] at h2
    rw [h1, h2, map_neg, map_one]; ring
  rw [e1]
  exact Dg.add (Dg.add ((hpde.sub hP).weak (by omega)) (hE.mul_left _)) (Dg.C_mul ((hβ.mul_ge hE).lap_ge (by omega)) _)

/-- the first normalisation: no terms of degree 2 and 3 -/
theorem start (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - b4 * (βB * PP)))
    (hpde : Dg (20 ≤ ·) (lap (βB * Psub fun i => X i + G i) - (b4 + E) * (βB * Psub fun i => X i + G i)))
    (hE : Dg (1 ≤ ·) E) (hG : ∀ i, Dg (2 ≤ ·) (G i)) (n0 : cf (G 0) 0 0 2 = 0) (n1 : cf (G 1) 2 0 0 = 0) (n2 : cf (G 2) 2 0 0 = 0) :
    ∀ i, Dg (4 ≤ ·) (G i) := by
  have hQ : ∀ r, 1 ≤ r → r ≤ 10 → (∀ i, Dg (r ≤ ·) (G i)) → Dg (min (10 + r) 12 ≤ ·) (lap (Psub fun i => X i + G i)) := by
    intro r h1 h2 hr
    have h3 := lap_order' hβ hP hpde h1 h2 hr
    have h4 : Dg (11 ≤ ·) (Psub fun i => X i + G i) := by
      rw [show (Psub fun i => X i + G i) = PP + ((Psub fun i => X i + G i) - PP) by ring]
      exact (Dg_PP.of_eq le_rfl).add ((Q_order h1 hr).weak (by omega))
    rw [show lap (Psub fun i => X i + G i) = (lap (Psub fun i => X i + G i) - E * (βB * Psub fun i => X i + G i)) + E * (βB * Psub fun i => X i + G i) by ring]
    exact (h3.weak (by omega)).add ((hE.mul_ge (h4.mul_left βB)).weak (by omega))
  have h2 : ∀ a b c, a + b + c = 10 → lp (gr (cf (G 0)) (cf (G 1)) (cf (G 2))) a b c = 0 := by
    intro a b c e
    rw [lp_gr_eq, ← cf_hp _ e, ← kernel_lin (m := 2) (r := 2) (by omega) (by omega) (by omega) hG, cf_hp _ e]
    exact (hQ 2 (by omega) (by omega) hG).cf (by omega)
  have k0 := ker2_000 h2
  have k1 := ker2_100 h2
  have k2 := ker2_100 (sw01 h2)
  have k3 := ker2_100 (sw01 (sw12 h2))
  have h3 : ∀ i, Dg (3 ≤ ·) (G i) := by
    have : ∀ i a b c, a + b + c = 2 → cf (G i) a b c = 0 := by
      intro i a b c e
      simp only [n0, n1, n2] at k0 k1 k2 k3
      have hc : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1) := by omega
      fin_cases i <;> rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [k0.1, k0.2.1, k0.2.2, k1.1, k1.2.1, k1.2.2.1, k1.2.2.2, k2.1, k2.2.1, k2.2.2.1, k2.2.2.2, k3.1, k3.2.1, k3.2.2.1, k3.2.2.2]
    intro i
    exact ((hG i).remove (this i)).mono fun n hn => by omega
  have h4 := kernel_step (m := 3) (r := 3) (by omega) (by omega) (by omega) (fun _ _ _ h => ker3 h) h3
    (fun a b c e => (hQ 3 (by omega) (by omega) h3).cf (by omega))
  exact fun i => ((h3 i).remove (h4 i)).mono fun n hn => by omega

end

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

section
variable {G : Fin 3 → PS} {βB b4 E : PS}

/-- the linear term of the round factor vanishes -/
theorem b_step (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - b4 * (βB * PP)))
    (hpde : Dg (20 ≤ ·) (lap (βB * Psub fun i => X i + G i) - (b4 + E) * (βB * Psub fun i => X i + G i)))
    (hE : Dg (1 ≤ ·) E) (hG : ∀ i, Dg (4 ≤ ·) (G i)) {c : ℝ} (hc : c ≠ 0) {b : Fin 3 → ℝ}
    (hE2 : hp 2 E = C c * (C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2) ^ 2) : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 := by
  have h3 := lap_order' hβ hP hpde (r := 4) (by omega) (by omega) hG
  have h4 := Q_order (r := 4) (by omega) hG
  have hl := kernel_lin (m := 5) (r := 4) (by omega) (by omega) (by omega) hG
  set Q := Psub fun i => X i + G i with hQ
  have h5 : Dg (13 ≤ ·) (βB * Q - PP) := by
    rw [show βB * Q - PP = βB * (Q - PP) + (βB - 1) * PP by ring]
    exact ((h4.mul_left βB).weak (by omega)).add ((hβ.mul_ge (Dg_PP.of_eq le_rfl)).weak (by omega))
  have h6 : hp 13 (lap (DG G PP)) = hp 2 E * PP := by
    rw [← hp_mul (n := 2) Dg_PP, ← hl, show lap Q = (lap Q - E * (βB * Q)) + E * (βB * Q - PP) + E * PP by ring, hp_add, hp_add,
      hp_zero_of h3 (by omega), hp_zero_of (hE.mul_ge h5) (by omega), zero_add, zero_add]
  rw [hE2] at h6
  have hc' : (C c⁻¹ : PS) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  refine b_zero (cf (C c⁻¹ * G 0)) (cf (C c⁻¹ * G 1)) (cf (C c⁻¹ * G 2)) (b 0) (b 1) (b 2) 0 fun x y z e => ?_
  rw [lp_gr_eq (fun i => C c⁻¹ * G i), show DG (fun i => C c⁻¹ * G i) PP = C c⁻¹ * DG G PP by simp only [DG]; ring, lap_C, ← cf_hp _ e, hp_C, h6,
    show C c⁻¹ * (C c * (C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2) ^ 2 * PP) =
      mo 2 0 0 (b 0 ^ 2) * PP + mo 0 2 0 (b 1 ^ 2) * PP + mo 0 0 2 (b 2 ^ 2) * PP + mo 1 1 0 (2 * b 0 * b 1) * PP +
        mo 1 0 1 (2 * b 0 * b 2) * PP + mo 0 1 1 (2 * b 1 * b 2) * PP by
      simp only [mo_eq, map_mul, map_pow]
      rw [show (C (2 : ℝ) : PS) = 2 from map_ofNat C 2]
      linear_combination ((C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2) ^ 2 * PP) * hc']
  simp only [cf_add, cf_mo_mul, show cf PP = cP from by funext a b c; exact cf_PP a b c]
  ring

end

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- the coefficients of `-(15/4) (al + e r²)^(-2)` -/
def bet (al e : ℝ) (j : ℕ) : ℝ := -(15 / 4) * al⁻¹ ^ 2 * (j + 1) * (-(e * al⁻¹)) ^ j

/-- the linear form `b.x` -/
def Ln (b : Fin 3 → ℝ) : PS := C (b 0) * X 0 + C (b 1) * X 1 + C (b 2) * X 2

theorem Dg_Ln (b : Fin 3 → ℝ) : Dg (· = 1) (Ln b) := (((Dg.X 0).C_mul _).add ((Dg.X 1).C_mul _)).add ((Dg.X 2).C_mul _)

theorem Dg_R2' : Dg (· = 2) R2 := by simpa using Dg_R2p 1

theorem rad_bet (al e : ℝ) (hal : 0 < al) : Dg (24 ≤ ·) (rad (bet al e) * (C al + C e * R2) ^ 2 - C (-(15 / 4))) := by
  have h : (C al : PS) * C al⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hal.ne', map_one]
  have e1 : rad (bet al e) * (C al + C e * R2) ^ 2 - C (-(15 / 4)) =
      R2 ^ 12 * (C (-(15 / 4)) * (C e * C al⁻¹) ^ 12 * (-13 - 12 * (C e * C al⁻¹ * R2))) := by
    have e2 : rad (bet al e) = C (-(15 / 4)) * (C al⁻¹) ^ 2 * ∑ j ∈ range 12, ((j : PS) + 1) * (-(C e * C al⁻¹ * R2)) ^ j := by
      rw [rad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [bet, map_mul, map_pow, map_neg, map_add, map_natCast, map_one]
      rw [← neg_mul, mul_pow]; ring
    rw [e2, show (C al + C e * R2 : PS) = C al * (1 + C e * C al⁻¹ * R2) by linear_combination (-(C e * R2)) * h]
    generalize C e * C al⁻¹ = t
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    have h2 : (C al⁻¹ : PS) ^ 2 * C al ^ 2 = 1 := by linear_combination (C al * C al⁻¹ + 1) * h
    generalize (C (-(15 / 4)) : PS) = q
    linear_combination (q * (1 - 13 * t ^ 12 * R2 ^ 12 - 12 * t ^ 13 * R2 ^ 13)) * h2
  rw [e1]
  exact (Dg_R2p 12).mul (Dg.all _) fun i j hi _ => by omega

theorem E_zero {Bj : PS} {al e : ℝ} (hal : 0 < al) (hB : Bj ^ 4 * (C al + C e * R2) ^ 2 = 1) :
    Dg (24 ≤ ·) (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e)) := by
  rw [show C (-(15 / 4)) * Bj ^ 4 - rad (bet al e) = (-Bj ^ 4) * (rad (bet al e) * (C al + C e * R2) ^ 2 - C (-(15 / 4))) by
    linear_combination (rad (bet al e)) * hB]
  exact (rad_bet al e hal).mul_left _

theorem E_two {Bj : PS} {al e : ℝ} {b : Fin 3 → ℝ} (hal : 0 < al) (hB : Bj ^ 4 * (C al + Ln b + C e * R2) ^ 2 = 1) :
    Dg (3 ≤ ·) (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e) - (C (15 / 2 * al⁻¹ ^ 3) * Ln b + C (-(45 / 4) * al⁻¹ ^ 4) * Ln b ^ 2)) := by
  have h : (C al : PS) * C al⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hal.ne', map_one]
  have hL := Dg_Ln b
  have hR := Dg_R2'
  have r1 : Dg (4 ≤ ·) (rad (bet al e) - C (-(15 / 4)) * (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * C e * R2)) := by
    have e1 : rad (bet al e) - C (-(15 / 4)) * (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * C e * R2) = ∑ j ∈ range 10, C (bet al e (j + 2)) * R2 ^ (j + 2) := by
      rw [rad, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [bet, map_mul, map_pow, map_neg, map_add, map_one, Nat.cast_zero, Nat.cast_one, Nat.cast_add, map_zero, zero_add, add_assoc, one_add_one_eq_two]
      rw [show (C (2 : ℝ) : PS) = 2 from map_ofNat C 2]
      ring
    rw [e1]
    intro k hk
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => ((Dg_R2p (j + 2)).C_mul _) k (by omega)
  have r2 : Dg (3 ≤ ·) (Bj ^ 4 - (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * (Ln b + C e * R2) + 3 * C al⁻¹ ^ 4 * Ln b ^ 2)) := by
    obtain ⟨u, hu⟩ : ∃ u : PS, u = C al⁻¹ * (Ln b + C e * R2) := ⟨_, rfl⟩
    have hu1 : Dg (1 ≤ ·) u := by
      rw [hu]; exact ((hL.of_eq le_rfl).add ((hR.of_eq (by omega)).C_mul e)).C_mul _
    have e2 : Bj ^ 4 - (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * (Ln b + C e * R2) + 3 * C al⁻¹ ^ 4 * Ln b ^ 2) =
        -(Bj ^ 4 * (4 + 3 * u)) * (u * u * u) + (3 * C al⁻¹ ^ 4) * (C e * (R2 * (2 * Ln b + C e * R2))) := by
      have h3 : (C al + Ln b + C e * R2 : PS) = C al * (1 + u) := by rw [hu]; linear_combination (-(Ln b + C e * R2)) * h
      have h2 : (C al⁻¹ : PS) ^ 2 * C al ^ 2 = 1 := by linear_combination (C al * C al⁻¹ + 1) * h
      rw [h3] at hB
      have h4 : (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * (Ln b + C e * R2) + 3 * C al⁻¹ ^ 4 * Ln b ^ 2) =
        C al⁻¹ ^ 2 * (1 - 2 * u + 3 * u ^ 2) - (3 * C al⁻¹ ^ 4) * (C e * (R2 * (2 * Ln b + C e * R2))) := by rw [hu]; ring
      rw [h4]
      linear_combination (C al⁻¹ ^ 2 * (1 - 2 * u + 3 * u ^ 2)) * hB - (Bj ^ 4 * (1 + u) ^ 2 * (1 - 2 * u + 3 * u ^ 2)) * h2
    rw [e2]
    refine Dg.add (((hu1.mul_ge hu1).mul_ge hu1).mul_left _) (Dg.mul_left (Dg.C_mul ?_ e) _)
    have h5 : Dg (1 ≤ ·) (2 * Ln b + C e * R2) := (Dg.mul_left (hL.of_eq le_rfl) 2).add ((hR.of_eq (by omega)).C_mul e)
    exact (hR.of_eq le_rfl).mul_ge h5
  have e3 : C (-(15 / 4)) * Bj ^ 4 - rad (bet al e) - (C (15 / 2 * al⁻¹ ^ 3) * Ln b + C (-(45 / 4) * al⁻¹ ^ 4) * Ln b ^ 2) =
      C (-(15 / 4)) * (Bj ^ 4 - (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * (Ln b + C e * R2) + 3 * C al⁻¹ ^ 4 * Ln b ^ 2)) -
      (rad (bet al e) - C (-(15 / 4)) * (C al⁻¹ ^ 2 - 2 * C al⁻¹ ^ 3 * C e * R2)) := by
    have c1 : (C (15 / 2 * al⁻¹ ^ 3) : PS) = C (-(15 / 4)) * (-2) * C al⁻¹ ^ 3 := by
      rw [← map_pow, show (-2 : PS) = C (-2) by rw [map_neg]; congr 1, ← map_mul, ← map_mul]; congr 1; ring
    have c2 : (C (-(45 / 4) * al⁻¹ ^ 4) : PS) = C (-(15 / 4)) * 3 * C al⁻¹ ^ 4 := by
      rw [← map_pow, show (3 : PS) = C 3 from (map_ofNat C 3).symm, ← map_mul, ← map_mul]; congr 1; ring
    rw [c1, c2]; ring
  rw [e3]
  exact (r2.C_mul _).sub (r1.weak (by omega))

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset

noncomputable section

/-- the power series form of the obstruction -/
theorem alg_false {Bj D A3 Y βB : PS} {G : Fin 3 → PS} {al e κ : ℝ} {b : Fin 3 → ℝ} (hal : 0 < al) (hκ : 0 < κ)
    (hB : Bj ^ 4 * (C al + Ln b + C e * R2) ^ 2 = 1) (hB0 : Dg (1 ≤ ·) (Bj - C κ))
    (hpde : C κ * lap D = C (-(3 / 4)) * (Bj ^ 5 - (Bj - C κ * D) ^ 5))
    (hβe : Dg Even βB) (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (20 ≤ ·) (lap (βB * PP) - rad (bet al e) * (βB * PP)))
    (hD : Dg (25 ≤ ·) (D - (βB * (Psub fun i => X i + G i) + A3 * (Psub fun i => X i + G i) ^ 2 + Y)))
    (hG : ∀ i, Dg (2 ≤ ·) (G i)) (n0 : cf (G 0) 0 0 2 = 0) (n1 : cf (G 1) 2 0 0 = 0) (n2 : cf (G 2) 2 0 0 = 0)
    (hY : Dg (24 ≤ ·) Y) (hY2 : lap (hp 24 Y) = C (-(15 / 2)) * (PP * PP)) : False := by
  have hPP := Dg_PP.of_eq (n := 11) le_rfl
  have hQP := Q_order (r := 2) (by omega) hG
  have hPP2 : Dg (22 ≤ ·) (PP * PP) := hPP.mul_ge hPP
  have hPe : ∀ _ : (∀ i, Dg (4 ≤ ·) (G i)), Dg (14 ≤ ·) ((Psub fun i => X i + G i) - PP) := fun h => Q_order (r := 4) (by omega) h
  have hst := start (G := G) (βB := βB) (b4 := rad (bet al e)) (E := C (-(15 / 4)) * Bj ^ 4 - rad (bet al e)) hβ hP
  have hbs := b_step (G := G) (βB := βB) (b4 := rad (bet al e)) (E := C (-(15 / 4)) * Bj ^ 4 - rad (bet al e)) hβ hP
  have hco := fun Z A s hs κ' hκ' => core4 (G := G) (βB := βB) (A := A) (Z := Z) (D := D) (β := bet al e) (κ := κ') (s := s) hκ' hs hβe hβ hP
  set Q := Psub fun i => X i + G i with hQdef
  have hQ : Dg (11 ≤ ·) Q := by
    rw [show Q = PP + (Q - PP) by ring]; exact hPP.add (hQP.weak (by omega))
  have hDQ : Dg (22 ≤ ·) (D - βB * Q) := by
    rw [show D - βB * Q = (D - (βB * Q + A3 * Q ^ 2 + Y)) + A3 * (Q * Q) + Y by ring]
    exact ((hD.weak (by omega)).add ((hQ.mul_ge hQ).mul_left _)).add (hY.weak (by omega))
  have hDP : Dg (12 ≤ ·) (D - PP) := by
    rw [show D - PP = (D - βB * Q) + βB * (Q - PP) + (βB - 1) * PP by ring]
    exact ((hDQ.weak (by omega)).add (hQP.mul_left _)).add ((hβ.mul_ge hPP).weak (by omega))
  have hDo : Dg (11 ≤ ·) D := by
    rw [show D = PP + (D - PP) by ring]; exact hPP.add (hDP.weak (by omega))
  have hκ' : (C κ⁻¹ : PS) * C κ = 1 := by rw [← map_mul, inv_mul_cancel₀ hκ.ne', map_one]
  have heq : Dg (23 ≤ ·) (lap D - C (-(15 / 4)) * Bj ^ 4 * D - C (15 / 2 * κ ^ 4) * (PP * PP)) := by
    have c1 : (C (15 / 2 * κ ^ 4) : PS) = C (-(3 / 4)) * (-10) * C κ ^ 4 := by
      rw [show (-10 : PS) = C (-10) by rw [map_neg]; congr 1, ← map_pow, ← map_mul, ← map_mul]; congr 1; ring
    have c2 : (C (-(15 / 4)) : PS) = C (-(3 / 4)) * 5 := by
      rw [show (5 : PS) = C 5 from (map_ofNat C 5).symm, ← map_mul]; congr 1; norm_num
    have e1 : lap D - C (-(15 / 4)) * Bj ^ 4 * D - C (15 / 2 * κ ^ 4) * (PP * PP) =
        C (-(3 / 4)) * (-10) * C κ * (Bj ^ 2 + Bj * C κ + C κ ^ 2) * ((Bj - C κ) * (D * D)) +
        C (-(3 / 4)) * (-10) * C κ ^ 4 * (((D - PP) * D) + PP * (D - PP)) +
        C (-(3 / 4)) * (10 * Bj ^ 2 * C κ ^ 2 - 5 * Bj * C κ ^ 3 * D + C κ ^ 4 * D ^ 2) * (D * D * D) := by
      rw [c1, c2]
      have h : lap D = C κ⁻¹ * (C (-(3 / 4)) * (Bj ^ 5 - (Bj - C κ * D) ^ 5)) := by rw [← hpde]; linear_combination (-(lap D)) * hκ'
      rw [h]
      linear_combination (C (-(3 / 4)) * (5 * Bj ^ 4 * D - 10 * Bj ^ 3 * C κ * D ^ 2 + 10 * Bj ^ 2 * C κ ^ 2 * D ^ 3 - 5 * Bj * C κ ^ 3 * D ^ 4 + C κ ^ 4 * D ^ 5)) * hκ'
    rw [e1]
    exact ((((hB0.mul_ge (hDo.mul_ge hDo)).mul_left _).weak (by omega)).add
      (((hDP.mul_ge hDo).add ((hPP.mul_ge hDP).weak (by omega))).mul_left _)).add ((((hDo.mul_ge hDo).mul_ge hDo).mul_left _).weak (by omega))
  have hp20 : Dg (20 ≤ ·) (lap (βB * Q) - (rad (bet al e) + (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e))) * (βB * Q)) := by
    have h : lap D = lap (βB * Q) + lap (D - βB * Q) := by rw [← lap_add]; congr 1; ring
    rw [show lap (βB * Q) - (rad (bet al e) + (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e))) * (βB * Q) =
      (lap D - C (-(15 / 4)) * Bj ^ 4 * D - C (15 / 2 * κ ^ 4) * (PP * PP)) + C (15 / 2 * κ ^ 4) * (PP * PP) - lap (D - βB * Q) +
        C (-(15 / 4)) * Bj ^ 4 * (D - βB * Q) by rw [h]; ring]
    exact (((heq.weak (by omega)).add ((hPP2.mul_left _).weak (by omega))).sub (hDQ.lap_ge (by omega))).add ((hDQ.mul_left _).weak (by omega))
  have hE2 := E_two hal hB
  have hL := Dg_Ln b
  have hL2 : Dg (· = 2) (Ln b ^ 2) := by rw [sq]; exact hL.mul hL (by rintro _ _ rfl rfl; rfl)
  have hE1 : Dg (1 ≤ ·) (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e)) := by
    have h := (hE2.weak (n := 1) (by omega)).add (((hL.C_mul (15 / 2 * al⁻¹ ^ 3)).of_eq le_rfl).add ((hL2.C_mul (-(45 / 4) * al⁻¹ ^ 4)).of_eq (by omega)))
    simpa using h
  have hG4 := hst hp20 hE1 hG n0 n1 n2
  have hb := hbs hp20 hE1 hG4 (c := -(45 / 4) * al⁻¹ ^ 4) (by have := inv_pos.2 hal; positivity) (b := b) (by
    have h := hp_zero_of hE2 (n := 2) (by omega)
    have h2 : hp 2 (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e)) = hp 2 (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e) - (C (15 / 2 * al⁻¹ ^ 3) * Ln b + C (-(45 / 4) * al⁻¹ ^ 4) * Ln b ^ 2)) +
        (hp 2 (C (15 / 2 * al⁻¹ ^ 3) * Ln b) + hp 2 (C (-(45 / 4) * al⁻¹ ^ 4) * Ln b ^ 2)) := by
      rw [← hp_add, ← hp_add]; congr 1; ring
    rw [h2, h, hp_C, hp_C, hp_zero_of hL (by omega), hp_self hL2, mul_zero, zero_add, zero_add]; rfl)
  have hLn : Ln b = 0 := by simp [Ln, hb.1, hb.2.1, hb.2.2]
  have hE := E_zero hal (by rw [hLn, add_zero] at hB; exact hB)
  have c3 : (C (-(15 / 2)) : PS) * C (-(2 / 15)) = 1 := by rw [← map_mul]; norm_num
  refine hco (C (-(2 / 15)) * hp 24 Y) A3 (15 / 2 * κ ^ 4) (by positivity) (15 / 2) (by norm_num) (fun i => (hG4 i).weak (by omega)) ((Dg_hp 24 Y).C_mul _) ?_ ?_ ?_
  · rw [lap_C, hY2]; linear_combination (PP * PP) * c3
  · rw [show D - (βB * Q + A3 * (PP * PP) + C (-(15 / 2)) * (C (-(2 / 15)) * hp 24 Y)) =
      (D - (βB * Q + A3 * Q ^ 2 + Y)) + A3 * ((Q - PP) * Q + PP * (Q - PP)) + (Y - hp 24 Y) by linear_combination (-(hp 24 Y)) * c3]
    refine (hD.add (Dg.mul_left (((hPe hG4).mul_ge hQ).add ((hPP.mul_ge (hPe hG4)).weak (by omega))) _)).add ?_
    intro k hk
    rw [map_sub, coeff_hp]
    split_ifs with h
    · exact sub_self _
    · rw [hY k (by omega), sub_zero]
  · rw [show lap D - rad (bet al e) * D - C (15 / 2 * κ ^ 4) * (PP * PP) = (lap D - C (-(15 / 4)) * Bj ^ 4 * D - C (15 / 2 * κ ^ 4) * (PP * PP)) +
      (C (-(15 / 4)) * Bj ^ 4 - rad (bet al e)) * D by ring]
    exact heq.add ((hE.mul_ge hDo).weak (by omega))

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology

noncomputable section

/-- the flat Laplacian -/
def Lap (f : E3 → ℝ) (x : E3) : ℝ := ∑ i, dd i (dd i f) x

/-- the round conformal factors `(al + b.x + e r²)^(-1/2)` -/
def Bf (al e : ℝ) (b : Fin 3 → ℝ) (x : E3) : ℝ :=
  (al + (b 0 * x 0 + b 1 * x 1 + b 2 * x 2) + e * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ (-(1 / 2) : ℝ)

/-- `V` solves the Yamabe equation near `0` -/
def Ya (V : E3 → ℝ) : Prop := ∀ᶠ x in 𝓝 (0 : E3), Lap V x = -(3 / 4) * V x ^ 5

/-- a local diffeomorphism `φ` fixing `0` such that `B * w ∘ φ` solves the Yamabe equation -/
structure Pair (w : E3 → ℝ) (al e : ℝ) (b : Fin 3 → ℝ) (φ : E3 → E3) : Prop where
  hal : 0 < al
  d : 4 * al * e - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) = 1
  s : Smv φ
  z : φ 0 = 0
  y : Ya fun x => Bf al e b x * w (φ x)

/-- the polynomial `P` as a function of three numbers -/
def pf (a b c : ℝ) : ℝ :=
  a * b * c * (5 * (a ^ 8 + b ^ 8 + c ^ 8) - 30 * (a ^ 2 * c ^ 6 + a ^ 2 * b ^ 6 + a ^ 6 * b ^ 2 + a ^ 6 * c ^ 2 + b ^ 2 * c ^ 6 + b ^ 6 * c ^ 2) +
    63 * (a ^ 4 * b ^ 4 + a ^ 4 * c ^ 4 + b ^ 4 * c ^ 4))

end

end Mo488270

namespace Mo488270

open Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

/-- scalar curvature of `V⁴ |dy|²` in arbitrary coordinates -/
theorem scalar_V {G : Geo.Coefficients 3} {y : E3 → E3} {V : E3 → ℝ} {z : E3}
    (hG : ∀ᶠ w in 𝓝 z, G w = V (y w) ^ 4 • ((Geo.Ja y w)ᵀ * Geo.Ja y w))
    (hy : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ y w) (hV : ∀ᶠ v in 𝓝 (y z), ContDiffAt ℝ ∞ V v) (hV0 : V (y z) ≠ 0)
    (hJ : (Geo.Ja y z).det ≠ 0) :
    Geo.scalarCurvature G z = -8 * Lap V (y z) / V (y z) ^ 5 := by
  have h1 : ∀ i v, ContDiffAt ℝ ∞ V v → Geo.coordDeriv i (fun v => V v ^ 4) v = 4 * V v ^ 3 * Geo.coordDeriv i V v := by
    intro i v hv
    have h := (hv.differentiableAt (by simp)).hasFDerivAt.pow 4
    rw [Geo.coordDeriv, h.fderiv]; simp [Geo.coordDeriv]
  have hz := hV.self_of_nhds
  have h2 : ∀ i, Geo.coordDeriv i (Geo.coordDeriv i fun v => V v ^ 4) (y z) =
      12 * V (y z) ^ 2 * Geo.coordDeriv i V (y z) ^ 2 + 4 * V (y z) ^ 3 * Geo.coordDeriv i (Geo.coordDeriv i V) (y z) := by
    intro i
    rw [Geo.cd_congr (hV.mono fun v hv => h1 i v hv)]
    have h3 := (((hz.differentiableAt (by simp)).hasFDerivAt.pow 3).const_mul 4).mul
      ((Geo.cd_smooth hz i).differentiableAt (by simp)).hasFDerivAt
    have h4 := congrArg (fun L => L (EuclideanSpace.single i 1)) h3.fderiv
    refine h4.trans ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ← Geo.coordDeriv.eq_1]
    push_cast
    ring
  rw [Geo.scalar_frame (S := fun v => V v ^ 4) hG hy (hV.mono fun v hv => hv.pow 4) (pow_ne_zero 4 hV0) hJ]
  have e : Lap V (y z) = ∑ c, Geo.coordDeriv c (Geo.coordDeriv c V) (y z) := rfl
  rw [e]
  simp only [h2, h1 _ _ hz, Fin.sum_univ_three]
  field_simp
  ring

/-- conformal invariance of the Yamabe equation -/
theorem moebius_pull {V : E3 → ℝ} {m : E3 → E3} {lam : E3 → ℝ} (hV : Sm V) (hV0 : 0 < V 0) (hy : Ya V) (hm : Smv m) (h0 : m 0 = 0)
    (hl : Sm lam) (hl0 : 0 < lam 0)
    (hJ : ∀ᶠ x in 𝓝 (0 : E3), (Geo.Ja m x)ᵀ * Geo.Ja m x = lam x ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    Ya fun x => Real.sqrt (lam x) * V (m x) := by
  have t := hm.tendsto h0
  have p1 : ∀ᶠ x in 𝓝 (0 : E3), 0 < V x := hV.self_of_nhds.continuousAt.eventually (lt_mem_nhds hV0)
  have p2 : ∀ᶠ x in 𝓝 (0 : E3), 0 < lam x := hl.self_of_nhds.continuousAt.eventually (lt_mem_nhds hl0)
  filter_upwards [hm.eventually_nhds, (t.eventually hV).eventually_nhds, t.eventually hV.eventually_nhds, t.eventually hy,
    t.eventually p1, hJ.eventually_nhds, p2.eventually_nhds, hl.eventually_nhds] with x h1 h2 h2' h3 h4 h5 h6 h7
  have hl6 := h6.self_of_nhds
  have hdet : (Geo.Ja m x).det ≠ 0 := by
    intro h
    have h8 := congrArg Matrix.det h5.self_of_nhds
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h8
    exact absurd h8.symm (by positivity)
  have hid : ∀ w : E3, Geo.Ja (fun x : E3 => x) w = 1 := by
    intro w
    ext c i
    have h : HasFDerivAt (fun w : E3 => w c) (EuclideanSpace.proj c : E3 →L[ℝ] ℝ) w := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt
    simp only [Geo.Ja, Matrix.of_apply, Geo.coordDeriv]
    rw [h.fderiv]; simp [Matrix.one_apply, eq_comm]
  have e1 := scalar_V (G := fun w => V (m w) ^ 4 • ((Geo.Ja m w)ᵀ * Geo.Ja m w)) (y := m) (V := V) (z := x)
    (Eventually.of_forall fun _ => rfl) h1 h2' h4.ne' hdet
  have e2 := scalar_V (G := fun w => V (m w) ^ 4 • ((Geo.Ja m w)ᵀ * Geo.Ja m w)) (y := fun x => x)
    (V := fun x => Real.sqrt (lam x) * V (m x)) (z := x) (by
      filter_upwards [h5, h6] with w hw hw'
      rw [hw, hid, Matrix.transpose_one, Matrix.one_mul, smul_smul, mul_pow, show Real.sqrt (lam w) ^ 4 = (Real.sqrt (lam w) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hw'.le, mul_comm]) (Eventually.of_forall fun _ => contDiffAt_id) (by
      filter_upwards [h7, h6, h2, h1] with w a b c d
      exact (a.sqrt b.ne').mul (ContDiffAt.comp w c d)) (mul_pos (Real.sqrt_pos.2 hl6) h4).ne' (by rw [hid]; simp)
  rw [e1, h3] at e2
  have h9 : 0 < Real.sqrt (lam x) * V (m x) := mul_pos (Real.sqrt_pos.2 hl6) h4
  have e3 : -8 * (-(3 / 4) * V (m x) ^ 5) / V (m x) ^ 5 = 6 := by field_simp; norm_num
  rw [e3, eq_div_iff (by positivity)] at e2
  linarith

end

end Mo488270

namespace Mo488270

open Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

/-- the quadratic function under the root in `Bf` -/
def Tf (al e : ℝ) (b : Fin 3 → ℝ) (x : E3) : ℝ :=
  al + (b 0 * x 0 + b 1 * x 1 + b 2 * x 2) + e * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

theorem sm_coord (c : Fin 3) (x : E3) : ContDiffAt ℝ ∞ (fun x : E3 => x c) x :=
  (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).contDiff.contDiffAt

theorem Tf_smooth (al e : ℝ) (b : Fin 3 → ℝ) (x : E3) : ContDiffAt ℝ ∞ (Tf al e b) x := by
  have h := fun c => sm_coord c x
  exact (contDiffAt_const.add (((contDiffAt_const.mul (h 0)).add (contDiffAt_const.mul (h 1))).add (contDiffAt_const.mul (h 2)))).add
    (contDiffAt_const.mul ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)))

theorem Tf_pos {al : ℝ} (h : 0 < al) (e : ℝ) (b : Fin 3 → ℝ) : ∀ᶠ x in 𝓝 (0 : E3), 0 < Tf al e b x :=
  (Tf_smooth al e b 0).continuousAt.eventually (lt_mem_nhds (by simpa [Tf] using h))

theorem Ya.congr {V V' : E3 → ℝ} (h : Ya V) (e : V =ᶠ[𝓝 0] V') : Ya V' := by
  filter_upwards [h, e.eventually_nhds] with x h1 h2
  have h3 : Lap V' x = Lap V x := by
    refine Finset.sum_congr rfl fun i _ => Geo.cd_congr ?_ i
    filter_upwards [h2.eventually_nhds] with y h4 using (Geo.cd_congr h4 i).symm
  rw [h3, h1, h2.self_of_nhds]

/-- change of the coordinate `y` by a conformal map -/
theorem pair_pull {w : E3 → ℝ} {al e al' e' : ℝ} {b b' : Fin 3 → ℝ} {φ m : E3 → E3} {lam : E3 → ℝ} (hw : Sm w) (hw0 : 0 < w 0)
    (p : Pair w al e b φ) (hm : Smv m) (h0 : m 0 = 0) (hl : Sm lam) (hl0 : 0 < lam 0)
    (hJ : ∀ᶠ x in 𝓝 (0 : E3), (Geo.Ja m x)ᵀ * Geo.Ja m x = lam x ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hal : 0 < al') (hd : 4 * al' * e' - (b' 0 ^ 2 + b' 1 ^ 2 + b' 2 ^ 2) = 1)
    (hB : ∀ᶠ x in 𝓝 (0 : E3), Tf al e b (m x) = lam x * Tf al' e' b' x) : Pair w al' e' b' (fun x => φ (m x)) := by
  have t := hm.tendsto h0
  have sB : Sm (Bf al e b) := (Tf_pos p.hal e b).mono fun x hx => (Tf_smooth al e b x).rpow_const_of_ne hx.ne'
  have B0 : 0 < Bf al e b 0 := Real.rpow_pos_of_pos (by simpa using p.hal) _
  refine ⟨hal, hd, ?_, by rw [h0, p.z], ?_⟩
  · filter_upwards [hm, t.eventually p.s] with x h1 h2 using h2.comp x h1
  · refine (moebius_pull (sB.mul (hw.comp p.s p.z)) (mul_pos B0 (by rw [p.z]; exact hw0)) p.y hm h0 hl hl0 hJ).congr ?_
    filter_upwards [hB, Tf_pos hal e' b', hl.self_of_nhds.continuousAt.eventually (lt_mem_nhds hl0)] with x h1 h2 h3
    have h4 : Bf al e b (m x) = Tf al e b (m x) ^ (-(1 / 2) : ℝ) := rfl
    have h5 : Bf al' e' b' x = Tf al' e' b' x ^ (-(1 / 2) : ℝ) := rfl
    rw [h4, h5, h1, Real.mul_rpow h3.le h2.le, Real.sqrt_eq_rpow, ← mul_assoc, ← mul_assoc, ← Real.rpow_add h3]
    norm_num

theorem Ja_comp {φ m : E3 → E3} (hφ : Smv φ) (hm : Smv m) (h0 : m 0 = 0) :
    Geo.Ja (fun x => φ (m x)) 0 = Geo.Ja φ 0 * Geo.Ja m 0 := by
  ext c i
  have h := Geo.cd_comp (S := fun v => φ v c) (y := m) (z := 0) (by rw [h0]; exact (hφ.coord c).self_of_nhds.differentiableAt (by simp))
    (hm.self_of_nhds.differentiableAt (by simp)) i
  simp only [Geo.Ja, Matrix.of_apply, Matrix.mul_apply]
  rw [h, h0]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

/-- derivative of an affine-quadratic function -/
theorem cd_quad (c d : ℝ) (b : Fin 3 → ℝ) (j : Fin 3) (x : E3) : Geo.coordDeriv j (Tf c d b) x = b j + 2 * d * x j := by
  have h := fun c : Fin 3 => (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h1 := ((hasFDerivAt_const c x).add ((((h 0).const_mul (b 0)).add ((h 1).const_mul (b 1))).add ((h 2).const_mul (b 2)))).add
    (((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).const_mul d)
  have h2 := congrArg (fun L => L (EuclideanSpace.single j 1)) h1.fderiv
  refine h2.trans ?_
  fin_cases j <;> simp <;> ring

/-- the linear step -/
theorem pair_linear {w : E3 → ℝ} {al e : ℝ} {b : Fin 3 → ℝ} {φ : E3 → E3} (hw : Sm w) (hw0 : 0 < w 0)
    (p : Pair w al e b φ) {μ : ℝ} (hμ : 0 < μ) (hA : Geo.Ja φ 0 * (Geo.Ja φ 0)ᵀ = μ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ al' e' b' φ', Pair w al' e' b' φ' ∧ Geo.Ja φ' 0 = 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = (μ ^ 2)⁻¹ • (Geo.Ja φ 0)ᵀ := ⟨_, rfl⟩
  have h1 : Geo.Ja φ 0 * N = 1 := by
    rw [hN, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have h2 : N * Nᵀ = ((μ⁻¹) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h3 : (Geo.Ja φ 0)ᵀ * Geo.Ja φ 0 = μ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      have h4 := mul_eq_one_comm.1 h1
      rw [hN, Matrix.smul_mul] at h4
      rw [← h4, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hN, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, h3, smul_smul, smul_smul]
    congr 1; field_simp
  have h2' : Nᵀ * N = ((μ⁻¹) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h5 : N * (μ ^ 2 • Nᵀ) = 1 := by
      rw [Matrix.mul_smul, h2, smul_smul, show μ ^ 2 * μ⁻¹ ^ 2 = 1 by field_simp, one_smul]
    have h6 := mul_eq_one_comm.1 h5
    rw [Matrix.smul_mul] at h6
    rw [← h6, smul_smul, show μ⁻¹ ^ 2 * μ ^ 2 = 1 by field_simp, one_smul]
  have r : ∀ i j, N i 0 * N j 0 + N i 1 * N j 1 + N i 2 * N j 2 = if i = j then (μ⁻¹) ^ 2 else 0 := by
    intro i j
    have := congrFun (congrFun h2 i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have r' : ∀ i j, N 0 i * N 0 j + N 1 i * N 1 j + N 2 i * N 2 j = if i = j then (μ⁻¹) ^ 2 else 0 := by
    intro i j
    have := congrFun (congrFun h2' i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  set m : E3 → E3 := fun x => WithLp.toLp 2 fun i => Tf 0 0 (N i) x with hm
  have hms : Smv m := Eventually.of_forall fun x => contDiffAt_euclidean.2 fun i => Tf_smooth 0 0 (N i) x
  have hm0 : m 0 = 0 := by ext i; simp [hm, Tf]
  have hJa : ∀ x, Geo.Ja m x = N := by
    intro x; ext i j
    refine (cd_quad 0 0 (N i) j x).trans ?_
    ring
  refine ⟨μ * al, μ⁻¹ * e, fun j => μ * (b 0 * N 0 j + b 1 * N 1 j + b 2 * N 2 j), fun x => φ (m x),
    pair_pull (lam := fun _ => μ⁻¹) hw hw0 p hms hm0 (Eventually.of_forall fun _ => contDiffAt_const) (by positivity)
      (Eventually.of_forall fun x => by rw [hJa, h2']) (mul_pos hμ p.hal) ?_ (Eventually.of_forall fun x => ?_), ?_⟩
  · have e0 := r 0 0; have e1 := r 1 1; have e2 := r 2 2; have e3 := r 0 1; have e4 := r 0 2; have e5 := r 1 2
    simp only [if_true, Fin.isValue, Fin.reduceEq, if_false] at e0 e1 e2 e3 e4 e5
    have hz : μ ^ 2 * μ⁻¹ ^ 2 = 1 := by field_simp
    have hz' : μ * μ⁻¹ = 1 := by field_simp
    have hd := p.d
    linear_combination hd + 4 * al * e * hz' - μ ^ 2 * (b 0 ^ 2 * e0 + b 1 ^ 2 * e1 + b 2 ^ 2 * e2 + 2 * b 0 * b 1 * e3 + 2 * b 0 * b 2 * e4 + 2 * b 1 * b 2 * e5) - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * hz
  · have e0 := r' 0 0; have e1 := r' 1 1; have e2 := r' 2 2; have e3 := r' 0 1; have e4 := r' 0 2; have e5 := r' 1 2
    simp only [if_true, Fin.isValue, Fin.reduceEq, if_false] at e0 e1 e2 e3 e4 e5
    have hz' : μ⁻¹ * μ = 1 := by field_simp
    simp only [Tf, hm]
    linear_combination e * (x 0 ^ 2 * e0 + x 1 ^ 2 * e1 + x 2 ^ 2 * e2 + 2 * x 0 * x 1 * e3 + 2 * x 0 * x 2 * e4 + 2 * x 1 * x 2 * e5) -
      (al + (b 0 * N 0 0 + b 1 * N 1 0 + b 2 * N 2 0) * x 0 + (b 0 * N 0 1 + b 1 * N 1 1 + b 2 * N 2 1) * x 1 + (b 0 * N 0 2 + b 1 * N 1 2 + b 2 * N 2 2) * x 2) * hz'
  · rw [Ja_comp p.s hms hm0, hJa, h1]

end

end Mo488270

namespace Mo488270

open Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

/-- denominator of the special conformal map -/
def qk (a : Fin 3 → ℝ) : E3 → ℝ := Tf 1 (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) (fun j => 2 * a j)

/-- numerators of the special conformal map -/
def nk (a : Fin 3 → ℝ) (i : Fin 3) : E3 → ℝ := Tf 0 (a i) (Pi.single i 1)

/-- the special conformal map -/
def kk (a : Fin 3 → ℝ) (x : E3) : E3 := WithLp.toLp 2 fun i => nk a i x / qk a x

theorem kk_smooth (a : Fin 3 → ℝ) {x : E3} (h : qk a x ≠ 0) : ContDiffAt ℝ ∞ (kk a) x :=
  contDiffAt_euclidean.2 fun _ => (Tf_smooth _ _ _ x).div (Tf_smooth _ _ _ x) h

theorem kk_cd (a : Fin 3 → ℝ) {x : E3} (h : 0 < qk a x) (i j : Fin 3) : Geo.coordDeriv j (fun x => kk a x i) x =
    ((if i = j then 1 else 0) + 2 * a i * x j - (2 * a j + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x j) * kk a x i) / qk a x := by
  have hq : ContDiffAt ℝ ∞ (qk a) x := Tf_smooth _ _ _ x
  have hk : ContDiffAt ℝ ∞ (fun x => kk a x i) x := contDiffAt_euclidean.1 (kk_smooth a h.ne') i
  have e : (fun x => qk a x * kk a x i) =ᶠ[𝓝 x] nk a i := by
    filter_upwards [hq.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact mul_div_cancel₀ _ hy.ne'
  have h1 := Geo.cd_congr e j
  rw [Geo.cd_mul (hq.differentiableAt (by simp)) (hk.differentiableAt (by simp)), qk, nk, cd_quad, cd_quad] at h1
  rw [eq_div_iff h.ne']
  have h2 : (Pi.single i 1 : Fin 3 → ℝ) j = if i = j then 1 else 0 := by simp [Pi.single_apply, eq_comm]
  rw [h2] at h1
  rw [qk]
  linear_combination h1

theorem qk_pos (a : Fin 3 → ℝ) : ∀ᶠ x in 𝓝 (0 : E3), 0 < qk a x := Tf_pos one_pos _ _

theorem kk_zero (a : Fin 3 → ℝ) : kk a 0 = 0 := by ext i; simp [kk, nk, Tf]

theorem kk_conf (a : Fin 3 → ℝ) {x : E3} (h : 0 < qk a x) :
    (Geo.Ja (kk a) x)ᵀ * Geo.Ja (kk a) x = (qk a x)⁻¹ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h' := h.ne'
  have hq : qk a x = 1 + (2 * a 0 * x 0 + 2 * a 1 * x 1 + 2 * a 2 * x 2) + (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := rfl
  have hk : ∀ i, kk a x i * qk a x = x i + a i * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    intro i
    have : kk a x i = nk a i x / qk a x := rfl
    rw [this, div_mul_cancel₀ _ h']
    fin_cases i <;> simp [nk, Tf]
  have k0 := hk 0
  have k1 := hk 1
  have k2 := hk 2
  have e : ∀ i j, (∑ c, ((if c = i then 1 else 0) + 2 * a c * x i - (2 * a i + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x i) * kk a x c) *
      ((if c = j then 1 else 0) + 2 * a c * x j - (2 * a j + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x j) * kk a x c)) = if i = j then (1 : ℝ) else 0 := by
    have kq : ∀ i, kk a x i = (x i + a i * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / qk a x := fun i => by rw [← hk i, mul_div_cancel_right₀ _ h']
    have hs : kk a x 0 ^ 2 + kk a x 1 ^ 2 + kk a x 2 ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / qk a x := by
      rw [kq, kq, kq, eq_div_iff h']; field_simp; rw [hq]; ring
    have ha : 2 * (a 0 * kk a x 0 + a 1 * kk a x 1 + a 2 * kk a x 2) =
        (2 * a 0 * x 0 + 2 * a 1 * x 1 + 2 * a 2 * x 2 + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / qk a x := by
      rw [kq, kq, kq]; field_simp; ring
    have hL : ∀ i j, (2 * a i + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x i) * (2 * a j + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x j) *
          (kk a x 0 ^ 2 + kk a x 1 ^ 2 + kk a x 2 ^ 2) -
        (2 * a i + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x i) * (kk a x j + x j * (2 * (a 0 * kk a x 0 + a 1 * kk a x 1 + a 2 * kk a x 2))) -
        (2 * a j + 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * x j) * (kk a x i + x i * (2 * (a 0 * kk a x 0 + a 1 * kk a x 1 + a 2 * kk a x 2))) +
        2 * a i * x j + 2 * a j * x i + 4 * x i * x j * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = 0 := by
      intro i j
      rw [hs, ha, kq i, kq j]
      field_simp
      rw [hq]
      ring
    intro i j
    have := hL i j
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> linear_combination this
  ext i j
  have h3 := e i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Geo.Ja, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, kk_cd a h, smul_eq_mul]
  rw [← h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  field_simp

theorem kk_Ja_zero (a : Fin 3 → ℝ) : Geo.Ja (kk a) 0 = 1 := by
  ext i j
  have h := kk_cd a (qk_pos a).self_of_nhds i j
  rw [kk_zero] at h
  refine h.trans ?_
  simp [qk, Tf, Matrix.one_apply]

theorem kk_second (a : Fin 3 → ℝ) (i j c : Fin 3) : Geo.coordDeriv j (Geo.coordDeriv j fun x => kk a x i) 0 =
    2 * a i - (if i = j then 4 * a j else 0) := by
  have hq : ContDiffAt ℝ ∞ (qk a) 0 := Tf_smooth _ _ _ 0
  have hk : ContDiffAt ℝ ∞ (fun x => kk a x i) 0 := contDiffAt_euclidean.1 (kk_smooth a (qk_pos a).self_of_nhds.ne') i
  have e : (fun x => qk a x * Geo.coordDeriv j (fun x => kk a x i) x + Tf (2 * a j) 0 (Pi.single j (2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2))) x * kk a x i)
      =ᶠ[𝓝 0] Tf (if i = j then 1 else 0) 0 (Pi.single j (2 * a i)) := by
    filter_upwards [qk_pos a] with x hx
    rw [kk_cd a hx, mul_div_cancel₀ _ hx.ne']
    have : ∀ u v : ℝ, Tf u 0 (Pi.single j v) x = u + v * x j := by
      intro u v; fin_cases j <;> simp [Tf]
    rw [this, this]; ring
  have h1 := Geo.cd_congr e j
  have hT := Tf_smooth (2 * a j) 0 (Pi.single j (2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2))) 0
  have hd := Geo.cd_smooth hk j
  rw [Geo.cd_add ((hq.mul hd).differentiableAt (by simp)) ((hT.mul hk).differentiableAt (by simp)),
    Geo.cd_mul (hq.differentiableAt (by simp)) (hd.differentiableAt (by simp)),
    Geo.cd_mul (hT.differentiableAt (by simp)) (hk.differentiableAt (by simp)), kk_cd a (qk_pos a).self_of_nhds i j, qk, cd_quad, cd_quad, cd_quad,
    kk_zero] at h1
  simp [Tf] at h1
  split_ifs at h1 ⊢ <;> linarith

/-- normal form of the coordinate change -/
theorem normalize {w : E3 → ℝ} {al e : ℝ} {b : Fin 3 → ℝ} {φ : E3 → E3} (hw : Sm w) (hw0 : 0 < w 0)
    (p : Pair w al e b φ) (μ : ℝ) (hμ : 0 < μ) (hA : Geo.Ja φ 0 * (Geo.Ja φ 0)ᵀ = μ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ al' e' b' φ', Pair w al' e' b' φ' ∧ Geo.Ja φ' 0 = 1 ∧
      dd 2 (dd 2 fun x => φ' x 0) 0 = 0 ∧ dd 0 (dd 0 fun x => φ' x 1) 0 = 0 ∧ dd 0 (dd 0 fun x => φ' x 2) 0 = 0 := by
  obtain ⟨al, e, b, φ, p, hJ⟩ := pair_linear hw hw0 p hμ hA
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℝ, a = ![-(1 / 2) * dd 2 (dd 2 fun x => φ x 0) 0, -(1 / 2) * dd 0 (dd 0 fun x => φ x 1) 0,
    -(1 / 2) * dd 0 (dd 0 fun x => φ x 2) 0] := ⟨_, rfl⟩
  have hks : Smv (kk a) := (qk_pos a).mono fun x hx => kk_smooth a hx.ne'
  have t := hks.tendsto (kk_zero a)
  have hal : 0 < al := p.hal
  -- second derivatives of the composition
  have key : ∀ i j, i ≠ j → dd j (dd j fun x => φ (kk a x) i) 0 = 2 * a i + dd j (dd j fun x => φ x i) 0 := by
    intro i j hij
    have hφ := fun c => (p.s.coord c)
    have e1 : dd j (fun x => φ (kk a x) i) =ᶠ[𝓝 0] fun x => ∑ c, dd j (fun x => kk a x c) x * dd c (fun v => φ v i) (kk a x) := by
      filter_upwards [hks, t.eventually (hφ i)] with x h1 h2
      exact Geo.cd_comp (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp)) j
    have s1 := fun c => ((hks.coord c).d j).self_of_nhds
    have s2 := fun c => (((hφ i).d c).comp hks (kk_zero a)).self_of_nhds
    have e2 : dd j (dd j fun x => φ (kk a x) i) 0 = ∑ c, dd j (fun x => dd j (fun x => kk a x c) x * dd c (fun v => φ v i) (kk a x)) 0 :=
      (Geo.cd_congr e1 j).trans (Geo.cd_sum (fun c => ((s1 c).mul (s2 c)).differentiableAt (by simp)) j)
    have e3 : ∀ c, dd j (fun x => dd j (fun x => kk a x c) x * dd c (fun v => φ v i) (kk a x)) 0 =
        dd j (dd j fun x => kk a x c) 0 * dd c (fun v => φ v i) 0 + dd j (fun x => kk a x c) 0 * dd j (dd c fun v => φ v i) 0 := by
      intro c
      have h3 : dd j (fun x => dd c (fun v => φ v i) (kk a x)) 0 = dd j (dd c fun v => φ v i) 0 := by
        have h4 := Geo.cd_comp (S := dd c fun v => φ v i) (y := kk a) (z := 0)
          (by rw [kk_zero]; exact ((hφ i).d c).self_of_nhds.differentiableAt (by simp)) (hks.self_of_nhds.differentiableAt (by simp)) j
        refine h4.trans ?_
        rw [kk_zero]
        have h5 : ∀ e, Geo.coordDeriv j (fun x => kk a x e) 0 = if e = j then 1 else 0 := fun e =>
          (congrFun (congrFun (kk_Ja_zero a) e) j).trans (by simp [Matrix.one_apply])
        simp only [h5, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rfl
      refine (Geo.cd_mul ((s1 c).differentiableAt (by simp)) ((s2 c).differentiableAt (by simp)) j).trans ?_
      rw [kk_zero]
      exact congrArg₂ _ rfl (congrArg₂ _ rfl h3)
    have h6 : ∀ c, dd c (fun v => φ v i) 0 = if i = c then 1 else 0 := fun c =>
      (congrFun (congrFun hJ i) c).trans (by simp [Matrix.one_apply])
    have h7 : ∀ c, dd j (fun x => kk a x c) 0 = if c = j then 1 else 0 := fun c =>
      (congrFun (congrFun (kk_Ja_zero a) c) j).trans (by simp [Matrix.one_apply])
    rw [e2]
    simp only [e3, h6, h7, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show dd j (dd j fun x => kk a x i) 0 = 2 * a i - (if i = j then 4 * a j else 0) from kk_second a i j 0, if_neg hij, sub_zero]
  refine ⟨al, al * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (b 0 * a 0 + b 1 * a 1 + b 2 * a 2) + e, fun j => 2 * al * a j + b j, fun x => φ (kk a x),
    pair_pull (lam := fun x => (qk a x)⁻¹) hw hw0 p hks (kk_zero a) ((qk_pos a).mono fun x hx => (Tf_smooth _ _ _ x).inv hx.ne')
      (inv_pos.2 (qk_pos a).self_of_nhds) ((qk_pos a).mono fun x hx => kk_conf a hx) hal ?_ ((qk_pos a).mono fun x hx => ?_), ?_, ?_, ?_, ?_⟩
  · have := p.d; linear_combination this
  · have hq : qk a x = 1 + (2 * a 0 * x 0 + 2 * a 1 * x 1 + 2 * a 2 * x 2) + (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := rfl
    have kq : ∀ i, kk a x i = (x i + a i * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / qk a x := by
      intro i
      have : kk a x i = nk a i x / qk a x := rfl
      rw [this]; congr 1
      fin_cases i <;> simp [nk, Tf]
    have h' := hx.ne'
    simp only [Tf]
    rw [kq, kq, kq]
    field_simp
    rw [hq]
    ring
  · rw [Ja_comp p.s hks (kk_zero a), hJ, kk_Ja_zero, one_mul]
  · rw [key 0 2 (by decide), ha]; simp
  · rw [key 1 0 (by decide), ha]; simp
  · rw [key 2 0 (by decide), ha]; simp

end

end Mo488270

namespace Mo488270

open Finset Filter
open scoped ContDiff Topology

noncomputable section

/-- the scalar curvature equation of `V ^ 4 |dx|²` is the Yamabe equation of `V` -/
theorem lap_of_scal {V : E3 → ℝ} {v : E3} (hV : ContDiffAt ℝ ∞ V v) (hp : 0 < V v)
    (h : -2 * (∑ c, Geo.coordDeriv c (Geo.coordDeriv c fun x => V x ^ 4) v) / (V v ^ 4) ^ 2 +
      3 / 2 * (∑ c, Geo.coordDeriv c (fun x => V x ^ 4) v ^ 2) / (V v ^ 4) ^ 3 = 6) : Lap V v = -(3 / 4) * V v ^ 5 := by
  have hev : ∀ᶠ x in 𝓝 v, DifferentiableAt ℝ V x := by
    filter_upwards [(hV.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)] with x hx using hx.differentiableAt (by simp)
  have h1 : ∀ c, ∀ x, DifferentiableAt ℝ V x → Geo.coordDeriv c (fun x => V x ^ 4) x = 4 * V x ^ 3 * Geo.coordDeriv c V x := by
    intro c x hx
    have := (hx.hasFDerivAt.pow 4)
    rw [Geo.coordDeriv, this.fderiv]
    simp [Geo.coordDeriv]
  have hd : ∀ c, DifferentiableAt ℝ (Geo.coordDeriv c V) v := fun c => (Geo.cd_smooth hV c).differentiableAt (by simp)
  have hV1 := hev.self_of_nhds
  have h2 : ∀ c, Geo.coordDeriv c (Geo.coordDeriv c fun x => V x ^ 4) v =
      12 * V v ^ 2 * Geo.coordDeriv c V v ^ 2 + 4 * V v ^ 3 * Geo.coordDeriv c (Geo.coordDeriv c V) v := by
    intro c
    rw [Geo.cd_congr (g := fun x => (4 * V x ^ 3) * Geo.coordDeriv c V x) (hev.mono fun x hx => h1 c x hx),
      Geo.cd_mul (f := fun x => 4 * V x ^ 3) ((hV1.pow 3).const_mul 4) (hd c)]
    have h3 : Geo.coordDeriv c (fun x => 4 * V x ^ 3) v = 12 * V v ^ 2 * Geo.coordDeriv c V v := by
      have := ((hV1.hasFDerivAt.pow 3).const_mul (4 : ℝ))
      rw [Geo.coordDeriv, this.fderiv]
      simp [Geo.coordDeriv]; ring
    rw [h3]; ring
  have e : Lap V v = ∑ c, Geo.coordDeriv c (Geo.coordDeriv c V) v := rfl
  rw [e]
  simp only [h2, h1 _ v hV1, Fin.sum_univ_three] at h ⊢
  field_simp at h
  refine mul_left_cancel₀ hp.ne' ?_
  linear_combination (-1 / 16) * h

theorem det_ne {L : E3 →L[ℝ] E3} (hL : Function.Injective L) :
    (Matrix.of fun c i : Fin 3 => L (EuclideanSpace.single i 1) c).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv
  have e : L (WithLp.toLp 2 v) = 0 := by
    have hx : (WithLp.toLp 2 v : E3) = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    ext c
    have := congrFun h0 c
    rw [hx, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, Pi.zero_apply] at this
    simp only [map_smul, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    linarith
  have h2 := hL (e.trans (map_zero L).symm)
  ext k
  simpa using congrFun (congrArg WithLp.ofLp h2) k

theorem Ja_det {y : E3 → E3} {z : E3} (hy : DifferentiableAt ℝ y z) (hL : Function.Injective (fderiv ℝ y z)) :
    (Geo.Ja y z).det ≠ 0 := by
  have h2 : Geo.Ja y z = Matrix.of fun c i : Fin 3 => (fderiv ℝ y z) (EuclideanSpace.single i 1) c := by
    ext c i
    have := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp z hy.hasFDerivAt
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) this.fderiv
  rw [h2]; exact det_ne hL

/-- stereographic coordinates with respect to an orthonormal basis -/
def yy (o : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (Ψ : E3 → EuclideanSpace ℝ (Fin 4)) (w : E3) : E3 :=
  WithLp.toLp 2 fun c : Fin 3 => 2 * inner ℝ (o c.castSucc) (Ψ w) * (1 + inner ℝ (o 3) (Ψ w))⁻¹

section
variable {o : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))} {Ψ : E3 → EuclideanSpace ℝ (Fin 4)} {z : E3}

theorem yy_smooth (h : ContDiffAt ℝ ∞ Ψ z) (h1 : 0 < 1 + inner ℝ (o 3) (Ψ z)) : ContDiffAt ℝ ∞ (yy o Ψ) z := by
  rw [contDiffAt_euclidean]
  intro c
  exact (contDiffAt_const.mul (contDiffAt_const.inner ℝ h)).mul ((contDiffAt_const.add (contDiffAt_const.inner ℝ h)).inv h1.ne')

theorem yy_deriv (h : DifferentiableAt ℝ Ψ z) (h1 : 0 < 1 + inner ℝ (o 3) (Ψ z)) (hy : DifferentiableAt ℝ (yy o Ψ) z) (u : E3) (c : Fin 3) :
    (fderiv ℝ (yy o Ψ) z u) c = 2 * inner ℝ (o c.castSucc) (fderiv ℝ Ψ z u) / (1 + inner ℝ (o 3) (Ψ z)) -
      2 * inner ℝ (o c.castSucc) (Ψ z) * inner ℝ (o 3) (fderiv ℝ Ψ z u) / (1 + inner ℝ (o 3) (Ψ z)) ^ 2 := by
  have e1 := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp z hy.hasFDerivAt
  have hi : ∀ d, HasFDerivAt (fun w => inner ℝ (o d) (Ψ w)) ((innerSL ℝ (o d)).comp (fderiv ℝ Ψ z)) z := fun d =>
    (innerSL ℝ (o d)).hasFDerivAt.comp z h.hasFDerivAt
  have e2 := ((hi c.castSucc).const_mul (2 : ℝ)).mul ((hasDerivAt_inv h1.ne').comp_hasFDerivAt z ((hi 3).const_add 1))
  have e3 := congrArg (fun L => L u) (e1.unique e2)
  refine e3.trans ?_
  simp
  field_simp
  ring

/-- the round metric in stereographic coordinates -/
theorem yy_gram (h : DifferentiableAt ℝ Ψ z) (h1 : 0 < 1 + inner ℝ (o 3) (Ψ z)) (hy : DifferentiableAt ℝ (yy o Ψ) z)
    (hn : ∀ᶠ w in 𝓝 z, ‖Ψ w‖ = 1) (u u' : E3) :
    inner ℝ (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z u') = Bf 1 (1 / 4) 0 (yy o Ψ z) ^ 4 *
      ∑ c, (fderiv ℝ (yy o Ψ) z u) c * (fderiv ℝ (yy o Ψ) z u') c := by
  have hs : ∀ a b : EuclideanSpace ℝ (Fin 4), inner ℝ a b = inner ℝ (o 0) a * inner ℝ (o 0) b + inner ℝ (o 1) a * inner ℝ (o 1) b +
      inner ℝ (o 2) a * inner ℝ (o 2) b + inner ℝ (o 3) a * inner ℝ (o 3) b := by
    intro a b
    rw [← o.sum_inner_mul_inner a b, Fin.sum_univ_four]
    simp only [real_inner_comm (o _) a]
  have n1 : inner ℝ (Ψ z) (Ψ z) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn.self_of_nhds]; norm_num
  have n2 : ∀ v, inner ℝ (Ψ z) (fderiv ℝ Ψ z v) = (0 : ℝ) := by
    intro v
    have e1 := h.hasFDerivAt.inner ℝ h.hasFDerivAt
    have e2 : HasFDerivAt (fun w => (inner ℝ (Ψ w) (Ψ w) : ℝ)) (0 : E3 →L[ℝ] ℝ) z := by
      refine (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq ?_
      filter_upwards [hn] with w hw
      rw [real_inner_self_eq_norm_sq, hw]; norm_num
    have e3 := congrArg (fun L => L v) (e1.unique e2)
    simp [real_inner_comm] at e3
    linarith
  have m1 := n2 u
  have m2 := n2 u'
  rw [hs] at n1 m1 m2 ⊢
  simp only [yy_deriv h h1 hy, Fin.sum_univ_three]
  have hB : Bf 1 (1 / 4) 0 (yy o Ψ z) ^ 4 = (1 + inner ℝ (o 3) (Ψ z)) ^ 2 / 4 := by
    have q : (1 : ℝ) + ((0 : Fin 3 → ℝ) 0 * (yy o Ψ z) 0 + (0 : Fin 3 → ℝ) 1 * (yy o Ψ z) 1 + (0 : Fin 3 → ℝ) 2 * (yy o Ψ z) 2) +
        1 / 4 * ((yy o Ψ z) 0 ^ 2 + (yy o Ψ z) 1 ^ 2 + (yy o Ψ z) 2 ^ 2) = 2 / (1 + inner ℝ (o 3) (Ψ z)) := by
      have r : ∀ c, (yy o Ψ z) c = 2 * inner ℝ (o c.castSucc) (Ψ z) / (1 + inner ℝ (o 3) (Ψ z)) := fun c => (div_eq_mul_inv _ _).symm
      rw [r, r, r]
      simp only [Pi.zero_apply, Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
      field_simp
      linear_combination 4 * n1
    have hq : (0 : ℝ) < 2 / (1 + inner ℝ (o 3) (Ψ z)) := by positivity
    rw [Bf, q, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    rw [show (-(1 / 2) : ℝ) * (4 : ℕ) = -(2 : ℕ) by norm_num, Real.rpow_neg hq.le, Real.rpow_natCast]
    field_simp
    norm_num
  rw [hB]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
  generalize inner ℝ (o 0) (Ψ z) = g0 at *
  generalize inner ℝ (o 1) (Ψ z) = g1 at *
  generalize inner ℝ (o 2) (Ψ z) = g2 at *
  generalize inner ℝ (o 3) (Ψ z) = g3 at *
  generalize inner ℝ (o 0) (fderiv ℝ Ψ z u) = a0 at *
  generalize inner ℝ (o 1) (fderiv ℝ Ψ z u) = a1 at *
  generalize inner ℝ (o 2) (fderiv ℝ Ψ z u) = a2 at *
  generalize inner ℝ (o 3) (fderiv ℝ Ψ z u) = a3 at *
  generalize inner ℝ (o 0) (fderiv ℝ Ψ z u') = b0 at *
  generalize inner ℝ (o 1) (fderiv ℝ Ψ z u') = b1 at *
  generalize inner ℝ (o 2) (fderiv ℝ Ψ z u') = b2 at *
  generalize inner ℝ (o 3) (fderiv ℝ Ψ z u') = b3 at *
  have k := h1.ne'
  field_simp
  linear_combination (4 * b3 * (1 + g3)) * m1 + (4 * a3 * (1 + g3)) * m2 - (4 * a3 * b3) * n1

theorem yy_inj (h : DifferentiableAt ℝ Ψ z) (h1 : 0 < 1 + inner ℝ (o 3) (Ψ z)) (hy : DifferentiableAt ℝ (yy o Ψ) z)
    (hn : ∀ᶠ w in 𝓝 z, ‖Ψ w‖ = 1) (hi : Function.Injective (fderiv ℝ Ψ z)) : Function.Injective (fderiv ℝ (yy o Ψ) z) := by
  rw [injective_iff_map_eq_zero] at hi ⊢
  intro u hu
  refine hi u ?_
  rw [← inner_self_eq_zero (𝕜 := ℝ), yy_gram h h1 hy hn, hu]
  simp

end

/-- an injective endomorphism as an equivalence -/
theorem exists_equiv {L : E3 →L[ℝ] E3} (hL : Function.Injective L) : ∃ e : E3 ≃L[ℝ] E3, (e : E3 →L[ℝ] E3) = L :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv, by ext x; rfl⟩

/-- the reduction to a local diffeomorphism of `ℝ³` -/
theorem geo_red2 {f : E3 → ℝ} (hf : Sm f) (hf0 : 0 < f 0) {Ψ : E3 → EuclideanSpace ℝ (Fin 4)}
    (hΨ : ∀ᶠ z in 𝓝 (0 : E3), ContDiffAt ℝ ∞ Ψ z ∧ ‖Ψ z‖ = 1 ∧ Function.Injective (fderiv ℝ Ψ z) ∧
      Geo.scalarCurvature (fun w i j => ((f w) ^ 2) ^ 2 *
        inner ℝ (fderiv ℝ Ψ w (EuclideanSpace.single i 1)) (fderiv ℝ Ψ w (EuclideanSpace.single j 1))) z = 6) :
    ∃ φ, Pair f 1 (1 / 4) 0 φ ∧ (Geo.Ja φ 0).det ≠ 0 := by
  obtain ⟨o, ho⟩ : ∃ o : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)), o 3 = Ψ 0 := by
    have hv : Orthonormal ℝ (({3} : Set (Fin 4)).restrict fun _ => Ψ 0) := by
      refine ⟨fun i => hΨ.self_of_nhds.2.1, fun i j hij => ?_⟩
      exact absurd (Subtype.ext (i.2.trans j.2.symm)) hij
    obtain ⟨o, h⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨o, h 3 rfl⟩
  have n0 : inner ℝ (o 3) (Ψ 0) = (1 : ℝ) := by
    rw [ho, real_inner_self_eq_norm_sq, hΨ.self_of_nhds.2.1]; norm_num
  have hcΨ : ContinuousAt Ψ 0 := hΨ.self_of_nhds.1.continuousAt
  have hpos : ∀ᶠ z in 𝓝 (0 : E3), 0 < 1 + inner ℝ (o 3) (Ψ z) := by
    have : ContinuousAt (fun z => (1 : ℝ) + inner ℝ (o 3) (Ψ z)) 0 := continuousAt_const.add (continuousAt_const.inner hcΨ)
    exact this.eventually_const_lt (by show (0 : ℝ) < 1 + inner ℝ (o 3) (Ψ 0); rw [n0]; norm_num)
  have y0 : yy o Ψ 0 = 0 := by
    ext c
    have : inner ℝ (o c.castSucc) (Ψ 0) = (0 : ℝ) := by
      rw [← ho]; exact o.orthonormal.2 (by fin_cases c <;> decide)
    simp [yy, this]
  -- everything good near `0`
  have good : ∀ᶠ z in 𝓝 (0 : E3), ContDiffAt ℝ ∞ (yy o Ψ) z ∧ Function.Injective (fderiv ℝ (yy o Ψ) z) ∧
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (yy o Ψ) w ∧ ∀ i j, inner ℝ (fderiv ℝ Ψ w (EuclideanSpace.single i 1)) (fderiv ℝ Ψ w (EuclideanSpace.single j 1)) =
        Bf 1 (1 / 4) 0 (yy o Ψ w) ^ 4 * ((Geo.Ja (yy o Ψ) w).transpose * Geo.Ja (yy o Ψ) w) i j) ∧
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ 0 < f w) := by
    have hfp : ∀ᶠ w in 𝓝 (0 : E3), 0 < f w := hf.self_of_nhds.continuousAt.eventually_const_lt hf0
    filter_upwards [(hΨ.and hpos).eventually_nhds, (hf.and hfp).eventually_nhds] with z hz hz2
    have a1 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (yy o Ψ) w := hz.mono fun w hw => yy_smooth hw.1.1 hw.2
    have a2 : ∀ᶠ w in 𝓝 z, ‖Ψ w‖ = 1 := hz.mono fun w hw => hw.1.2.1
    have b := hz.self_of_nhds
    refine ⟨a1.self_of_nhds, yy_inj (b.1.1.differentiableAt (by simp)) b.2 (a1.self_of_nhds.differentiableAt (by simp)) a2 b.1.2.2.1, ?_, hz2⟩
    filter_upwards [hz, a1, a2.eventually_nhds] with w h1 h2 h3
    refine ⟨h2, fun i j => ?_⟩
    have hd := h2.differentiableAt (n := ∞) (by simp)
    have hJ : ∀ c i, Geo.Ja (yy o Ψ) w c i = (fderiv ℝ (yy o Ψ) w) (EuclideanSpace.single i 1) c := by
      intro c i
      have := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp w hd.hasFDerivAt
      exact congrArg (fun L => L (EuclideanSpace.single i 1)) this.fderiv
    rw [yy_gram (h1.1.1.differentiableAt (by simp)) h1.2 hd h3, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hJ]
  have g0 := good.self_of_nhds
  obtain ⟨e, he⟩ := exists_equiv g0.2.1
  have hd0 : HasFDerivAt (yy o Ψ) (e : E3 →L[ℝ] E3) 0 := by
    rw [he]; exact (g0.1.differentiableAt (by simp)).hasFDerivAt
  let F := g0.1.toOpenPartialHomeomorph (yy o Ψ) hd0 (by simp)
  have hF : ∀ x, F x = yy o Ψ x := fun x => rfl
  have hs0 : (0 : E3) ∈ F.source := g0.1.mem_toOpenPartialHomeomorph_source hd0 (by simp)
  have ht0 : (0 : E3) ∈ F.target := by have := F.map_source hs0; rwa [hF, y0] at this
  have f0 : F.symm 0 = 0 := by have := F.left_inv hs0; rwa [hF, y0] at this
  have hc : Tendsto F.symm (𝓝 0) (𝓝 0) := by
    have := (F.symm.continuousAt (x := 0) ht0); rwa [ContinuousAt, f0] at this
  have hT : ∀ᶠ v in 𝓝 (0 : E3), v ∈ F.target := F.open_target.mem_nhds ht0
  have hsm : Smv F.symm := by
    filter_upwards [hT, hc.eventually good] with v hv hg
    obtain ⟨e', he'⟩ := exists_equiv hg.2.1
    refine F.contDiffAt_symm (f₀' := e') hv ?_ hg.1
    rw [he']; exact (hg.1.differentiableAt (by simp)).hasFDerivAt
  refine ⟨F.symm, ⟨one_pos, by norm_num, hsm, f0, ?_⟩, ?_⟩
  · filter_upwards [hT, hc.eventually good, hc.eventually hΨ, hsm.eventually_nhds] with v hv hg hP hφ
    have hyv : yy o Ψ (F.symm v) = v := F.right_inv hv
    have hzs : F.symm v ∈ F.source := F.map_target hv
    have hBp : ∀ x : E3, (0 : ℝ) < 1 + ((0 : Fin 3 → ℝ) 0 * x 0 + (0 : Fin 3 → ℝ) 1 * x 1 + (0 : Fin 3 → ℝ) 2 * x 2) +
        1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      intro x; simp only [Pi.zero_apply, zero_mul, add_zero]; positivity
    have hBs : ∀ x, ContDiffAt ℝ ∞ (Bf 1 (1 / 4) 0) x := by
      intro x
      unfold Bf
      refine ContDiffAt.rpow_const_of_ne ?_ (hBp x).ne'
      fun_prop
    have hfφ : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ f (F.symm w) := by
      have : ContinuousAt F.symm v := F.symm.continuousAt hv
      exact (this.eventually hg.2.2.2).mono fun w hw => hw.1
    have hVs : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ (fun x => Bf 1 (1 / 4) 0 x * f (F.symm x)) w := by
      filter_upwards [hfφ, hφ] with w h1 h2 using (hBs w).mul (h1.comp w h2)
    have hVp : 0 < Bf 1 (1 / 4) 0 v * f (F.symm v) :=
      mul_pos (Real.rpow_pos_of_pos (hBp v) _) hg.2.2.2.self_of_nhds.2
    have sc := Geo.scalar_frame (y := yy o Ψ) (S := fun x => (Bf 1 (1 / 4) 0 x * f (F.symm x)) ^ 4) (z := F.symm v)
      (G := fun w i j => ((f w) ^ 2) ^ 2 *
        inner ℝ (fderiv ℝ Ψ w (EuclideanSpace.single i 1)) (fderiv ℝ Ψ w (EuclideanSpace.single j 1)))
      (by
        filter_upwards [hg.2.2.1, F.open_source.mem_nhds hzs] with w h1 h2
        have h3 : F.symm (yy o Ψ w) = w := F.left_inv h2
        ext i j
        rw [Matrix.smul_apply, h1.2 i j, h3, smul_eq_mul]
        ring)
      (hg.2.2.1.mono fun w hw => hw.1) (by rw [hyv]; exact hVs.mono fun w hw => hw.pow 4) (by rw [hyv]; exact (pow_pos hVp 4).ne')
      (Ja_det (hg.1.differentiableAt (by simp)) hg.2.1)
    rw [hP.2.2.2, hyv] at sc
    exact lap_of_scal hVs.self_of_nhds hVp sc.symm
  · have hd : HasFDerivAt F.symm (e.symm : E3 →L[ℝ] E3) 0 := by
      refine F.hasFDerivAt_symm ht0 ?_
      rw [f0]; exact hd0
    refine Ja_det hd.differentiableAt ?_
    rw [hd.fderiv]; exact e.symm.injective

end

end Mo488270

namespace Mo488270

open Finset Filter
open scoped ContDiff Topology

noncomputable section

/-- `1 / (1 + r²/4)` -/
def gs (x : E3) : ℝ := (1 + 1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹

theorem gs_den (x : E3) : 0 < 1 + 1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity

theorem Bf_round (x : E3) : Bf 1 (1 / 4) 0 x ^ 4 = gs x ^ 2 ∧ 0 < Bf 1 (1 / 4) 0 x := by
  have h := gs_den x
  have e : Bf 1 (1 / 4) 0 x = (1 + 1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ (-(1 / 2) : ℝ) := by simp [Bf]
  refine ⟨?_, by rw [e]; positivity⟩
  rw [e, gs]
  generalize 1 + 1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = t at h
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h.le]
  norm_num

theorem Bf_round_smooth (x : E3) : ContDiffAt ℝ ∞ (Bf 1 (1 / 4) 0) x := by
  have e : Bf 1 (1 / 4) 0 = fun x : E3 => (1 + 1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ^ (-(1 / 2) : ℝ) := by
    funext x; simp [Bf]
  rw [e]
  exact ContDiffAt.rpow_const_of_ne (by fun_prop) (gs_den x).ne'

theorem gs_smooth (x : E3) : ContDiffAt ℝ ∞ gs x := ContDiffAt.inv (by fun_prop) (gs_den x).ne'

theorem dd_coord (i k : Fin 3) (x : E3) : dd i (fun x => x k) x = if i = k then 1 else 0 := by
  have h : HasFDerivAt (fun x : E3 => x k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) x := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  rw [dd, h.fderiv]
  simp [Pi.single_apply, eq_comm]

theorem dd_gs (i : Fin 3) (x : E3) : dd i gs x = -(1 / 2) * x i * gs x ^ 2 := by
  have hc : ∀ k, HasFDerivAt (fun x : E3 => x k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) x := fun k => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  have h1 := ((((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).const_mul (1 / 4 : ℝ)).const_add 1)
  have h2 : HasFDerivAt gs _ x := (hasDerivAt_inv (gs_den x).ne').comp_hasFDerivAt x h1
  rw [dd, h2.fderiv]
  fin_cases i <;> simp [gs] <;> ring

/-- inverse stereographic projection -/
def sig (x : E3) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x 0 * gs x, x 1 * gs x, x 2 * gs x, 2 * gs x - 1]

theorem sig_smooth (x : E3) : ContDiffAt ℝ ∞ sig x := by
  have h := gs_smooth x
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (show ContDiffAt ℝ ∞ (fun x : E3 => x 0 * gs x) x by fun_prop)
  · exact (show ContDiffAt ℝ ∞ (fun x : E3 => x 1 * gs x) x by fun_prop)
  · exact (show ContDiffAt ℝ ∞ (fun x : E3 => x 2 * gs x) x by fun_prop)
  · exact (show ContDiffAt ℝ ∞ (fun x : E3 => 2 * gs x - 1) x by fun_prop)

theorem gs_mul (x : E3) : gs x * (1 + 1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := inv_mul_cancel₀ (gs_den x).ne'

theorem sig_norm (x : E3) : ‖sig x‖ = 1 := by
  have h := gs_mul x
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, sig]
  simp
  linear_combination (4 * gs x) * h

theorem sig_comp (x : E3) (i : Fin 3) (c : Fin 4) :
    (fderiv ℝ sig x (EuclideanSpace.single i 1)) c = dd i (fun x => sig x c) x := by
  have h := (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp x ((sig_smooth x).differentiableAt (by simp)).hasFDerivAt
  rw [dd]
  exact (congrArg (fun L => L (EuclideanSpace.single i 1)) h.fderiv).symm

theorem sig_d (x : E3) (i k : Fin 3) : dd i (fun x => x k * gs x) x = (if i = k then 1 else 0) * gs x - 1 / 2 * x i * x k * gs x ^ 2 := by
  have h : HasFDerivAt (fun x : E3 => x k * gs x) _ x :=
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.mul ((gs_smooth x).differentiableAt (by simp)).hasFDerivAt
  have h2 := dd_gs i x
  have h3 := dd_coord i k x
  rw [dd] at h2 h3
  rw [dd, h.fderiv]
  replace h3 : (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) (EuclideanSpace.single i 1) = if i = k then 1 else 0 := by
    rw [← h3]
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).fderiv.symm
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h2, h3]
  rw [show (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) x = x k from rfl]
  ring

theorem sig_d3 (x : E3) (i : Fin 3) : dd i (fun x => 2 * gs x - 1) x = - x i * gs x ^ 2 := by
  have h : HasFDerivAt (fun x : E3 => 2 * gs x - 1) _ x :=
    (((gs_smooth x).differentiableAt (by simp)).hasFDerivAt.const_mul 2).sub_const 1
  have h2 := dd_gs i x
  rw [dd] at h2
  rw [dd, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, h2]
  ring

/-- the round metric in stereographic coordinates -/
theorem sig_gram (x : E3) (i j : Fin 3) :
    inner ℝ (fderiv ℝ sig x (EuclideanSpace.single i 1)) (fderiv ℝ sig x (EuclideanSpace.single j 1)) =
      Bf 1 (1 / 4) 0 x ^ 4 * if i = j then 1 else 0 := by
  have h := gs_mul x
  have e : ∀ i, (fderiv ℝ sig x (EuclideanSpace.single i 1)) 0 = (if i = 0 then 1 else 0) * gs x - 1 / 2 * x i * x 0 * gs x ^ 2 ∧
      (fderiv ℝ sig x (EuclideanSpace.single i 1)) 1 = (if i = 1 then 1 else 0) * gs x - 1 / 2 * x i * x 1 * gs x ^ 2 ∧
      (fderiv ℝ sig x (EuclideanSpace.single i 1)) 2 = (if i = 2 then 1 else 0) * gs x - 1 / 2 * x i * x 2 * gs x ^ 2 ∧
      (fderiv ℝ sig x (EuclideanSpace.single i 1)) 3 = - x i * gs x ^ 2 := fun i =>
    ⟨(sig_comp x i 0).trans (sig_d x i 0), (sig_comp x i 1).trans (sig_d x i 1), (sig_comp x i 2).trans (sig_d x i 2),
      (sig_comp x i 3).trans (sig_d3 x i)⟩
  rw [(Bf_round x).1, PiLp.inner_apply, Fin.sum_univ_four, (e i).1, (e i).2.1, (e i).2.2.1, (e i).2.2.2, (e j).1, (e j).2.1, (e j).2.2.1, (e j).2.2.2]
  simp only [RCLike.inner_apply, conj_trivial]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (x 0 * x 0 * gs x ^ 3) * h
  · linear_combination (x 0 * x 1 * gs x ^ 3) * h
  · linear_combination (x 0 * x 2 * gs x ^ 3) * h
  · linear_combination (x 1 * x 0 * gs x ^ 3) * h
  · linear_combination (x 1 * x 1 * gs x ^ 3) * h
  · linear_combination (x 1 * x 2 * gs x ^ 3) * h
  · linear_combination (x 2 * x 0 * gs x ^ 3) * h
  · linear_combination (x 2 * x 1 * gs x ^ 3) * h
  · linear_combination (x 2 * x 2 * gs x ^ 3) * h

theorem sig_inj (x : E3) : Function.Injective (fderiv ℝ sig x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hB := (Bf_round x).2
  have ev : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  ext j
  have h1 : inner ℝ (fderiv ℝ sig x v) (fderiv ℝ sig x (EuclideanSpace.single j 1)) = Bf 1 (1 / 4) 0 x ^ 4 * v j := by
    conv_lhs => rw [ev]
    rw [map_sum, sum_inner]
    simp only [map_smul, inner_smul_left, sig_gram]
    simp [mul_comm]
  rw [hv, inner_zero_left] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_pos hB 4).ne'

end

end Mo488270

namespace Mo488270

open Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

theorem scalar_congr {n : ℕ} {G G' : Geo.Coefficients n} {z : Geo.E n} (h : G =ᶠ[𝓝 z] G') :
    Geo.scalarCurvature G z = Geo.scalarCurvature G' z := by
  have h1 : ∀ᶠ w in 𝓝 z, ∀ a i j, Geo.christoffel G w a i j = Geo.christoffel G' w a i j := by
    filter_upwards [h.eventually_nhds] with w hw a i j
    have hc : ∀ p q k, Geo.coordDeriv k (fun y => G y p q) w = Geo.coordDeriv k (fun y => G' y p q) w := fun p q k =>
      Geo.cd_congr (hw.mono fun y hy => by simp only [hy]) k
    simp only [Geo.christoffel, hc, hw.self_of_nhds]
  have h2 : ∀ a i j k, Geo.coordDeriv k (fun y => Geo.christoffel G y a i j) z = Geo.coordDeriv k (fun y => Geo.christoffel G' y a i j) z :=
    fun a i j k => Geo.cd_congr (h1.mono fun y hy => hy a i j) k
  simp only [Geo.scalarCurvature, Geo.curvature, h2, h1.self_of_nhds, h.self_of_nhds]

/-- scalar curvature of `U⁴ |dx|²` -/
theorem scalar_flat {U : E3 → ℝ} {z : E3} (hU : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ U x) (h0 : 0 < U z)
    (he : Lap U z = -(3 / 4) * U z ^ 5) :
    Geo.scalarCurvature (fun w => U w ^ 4 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) z = 6 := by
  have hJ : ∀ w : E3, Geo.Ja (fun x => x) w = 1 := by
    intro w; ext c i
    have := dd_coord i c w
    simpa [Geo.Ja, Geo.coordDeriv, dd, Matrix.one_apply, eq_comm] using this
  have hd1 : ∀ x, ContDiffAt ℝ ∞ U x → ∀ i, Geo.coordDeriv i (fun x => U x ^ 4) x = 4 * U x ^ 3 * dd i U x := by
    intro x hx i
    have h : HasFDerivAt (fun x => U x ^ 4) _ x := (hx.differentiableAt (by simp)).hasFDerivAt.pow 4
    rw [Geo.coordDeriv, h.fderiv]
    simp [dd]
  have hUz := hU.self_of_nhds
  have hd2 : ∀ i, Geo.coordDeriv i (Geo.coordDeriv i fun x => U x ^ 4) z = 12 * U z ^ 2 * dd i U z ^ 2 + 4 * U z ^ 3 * dd i (dd i U) z := by
    intro i
    have e : Geo.coordDeriv i (fun x => U x ^ 4) =ᶠ[𝓝 z] fun x => 4 * U x ^ 3 * dd i U x := hU.mono fun x hx => hd1 x hx i
    have hd : ContDiffAt ℝ ∞ (dd i U) z := Geo.cd_smooth hUz i
    have h : HasFDerivAt (fun x => 4 * U x ^ 3 * dd i U x) _ z :=
      (((hUz.differentiableAt (by simp)).hasFDerivAt.pow 3).const_mul 4).mul (hd.differentiableAt (by simp)).hasFDerivAt
    rw [Geo.cd_congr e, Geo.coordDeriv, h.fderiv]
    simp [dd]
    ring
  rw [Geo.scalar_frame (y := fun x => x) (S := fun x => U x ^ 4) (Eventually.of_forall fun w => by simp [hJ])
    (Eventually.of_forall fun w => contDiffAt_id) (hU.mono fun x hx => hx.pow 4) (pow_pos h0 4).ne' (by simp [hJ])]
  simp only [hd2, hd1 z hUz]
  rw [Lap] at he
  simp only [Fin.sum_univ_three] at he ⊢
  have h0' := h0.ne'
  have e2 : dd 2 (dd 2 U) z = -(3 / 4) * U z ^ 5 - dd 0 (dd 0 U) z - dd 1 (dd 1 U) z := by linarith
  rw [e2]
  field_simp
  ring

end

end Mo488270

namespace Mo488270

open Finset Filter Manifold
open scoped ContDiff Topology Matrix

noncomputable section

universe u

/-- the differential of a map on a manifold with a single chart, in that chart -/
theorem mfderiv_chart {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] {g : M → EuclideanSpace ℝ (Fin 4)} {p : M}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 4) g p) :
    mfderiv (𝓡 3) (𝓡 4) g p = fderiv ℝ (g ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p p) := by
  have h0 := hg.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ] at h0
  have key : ∀ (F : E3 → EuclideanSpace ℝ (Fin 4)) (L : E3 →L[ℝ] EuclideanSpace ℝ (Fin 4)) (x : E3),
      HasFDerivWithinAt F L Set.univ x → L = fderiv ℝ F x := fun F L x h => (hasFDerivWithinAt_univ.1 h).fderiv.symm
  exact key _ _ _ h0

theorem geo_red1 (h : type_of% @OMA.S_mo_488270.main.{u}) {r : ℝ} (hr : 0 < r) {U : E3 → ℝ}
    (hU : ∀ x, ‖x‖ < r → ContDiffAt ℝ ∞ U x ∧ 0 < U x ∧ Lap U x = -(3 / 4) * U x ^ 5) :
    ∃ Ψ : E3 → EuclideanSpace ℝ (Fin 4), ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ Ψ z ∧ ‖Ψ z‖ = 1 ∧ Function.Injective (fderiv ℝ Ψ z) ∧
      Geo.scalarCurvature (fun w i j => ((Bf 1 (1 / 4) 0 w / U w) ^ 2) ^ 2 *
        inner ℝ (fderiv ℝ Ψ w (EuclideanSpace.single i 1)) (fderiv ℝ Ψ w (EuclideanSpace.single j 1))) z = 6 := by
  let M := ULift.{u} (Metric.ball (0 : E3) r)
  let f : M → E3 := fun p => p.down.1
  have hf : Topology.IsOpenEmbedding f := Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding
  have hfr : ∀ p, ‖f p‖ < r := fun p => mem_ball_zero_iff.1 p.down.2
  haveI : Nonempty M := ⟨⟨⟨0, by simpa using hr⟩⟩⟩
  letI : ChartedSpace E3 M := hf.singletonChartedSpace
  haveI : IsManifold (𝓡 3) ∞ M := hf.isManifold_singleton
  haveI : ContractibleSpace (Metric.ball (0 : E3) r) := (convex_ball (0 : E3) r).contractibleSpace ⟨0, by simpa using hr⟩
  haveI : ContractibleSpace M := (Homeomorph.ulift (X := Metric.ball (0 : E3) r)).contractibleSpace
  haveI : SecondCountableTopology M := hf.toIsEmbedding.secondCountableTopology
  haveI : T2Space M := hf.toIsEmbedding.t2Space
  haveI : SimplyConnectedSpace M := SimplyConnectedSpace.ofContractible M
  have hc : ∀ p q : M, extChartAt (𝓡 3) p q = f q := fun p q => by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id]
    exact congrFun hf.singletonChartedSpace_chartAt_eq q
  let c : E3 → M := hf.toOpenPartialHomeomorph.symm
  have hcs : ∀ p : M, ((extChartAt (𝓡 3) p).symm : E3 → M) = c := fun p => rfl
  have hfc : ∀ z : E3, ‖z‖ < r → f (c z) = z := fun z hz =>
    hf.toOpenPartialHomeomorph_right_inv f ⟨⟨⟨z, by simpa using hz⟩⟩, rfl⟩
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := contMDiff_isOpenEmbedding hf
  have near : ∀ z : E3, ‖z‖ < r → ∀ᶠ w in 𝓝 z, ‖w‖ < r := fun z hz => (continuous_norm.tendsto z).eventually (gt_mem_nhds hz)
  let ρ₀ : E3 → ℝ := fun x => (Bf 1 (1 / 4) 0 x / U x) ^ 2
  have hρ₀ : ∀ x, ‖x‖ < r → ContDiffAt ℝ ∞ ρ₀ x := fun x hx =>
    ((Bf_round_smooth x).div (hU x hx).1 (hU x hx).2.1.ne').pow 2
  have hΦ : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun p : M => sig (f p)) := fun p =>
    ContMDiffAt.comp (I' := 𝓡 3) (g := sig) p (sig_smooth (f p)).contMDiffAt (hfs p)
  have hΦe : ∀ z, ‖z‖ < r → ((fun p : M => sig (f p)) ∘ c) =ᶠ[𝓝 z] sig := fun z hz =>
    (near z hz).mono fun w hw => by simp only [Function.comp_apply, hfc w hw]
  obtain ⟨Ψ, hΨ, hS⟩ := h 3 (by norm_num) M (fun p => ρ₀ (f p)) (fun p => sig (f p))
    (fun p => ContMDiffAt.comp (I' := 𝓡 3) (g := ρ₀) p (hρ₀ (f p) (hfr p)).contMDiffAt (hfs p))
    (fun p => pow_pos (div_pos (Bf_round _).2 (hU _ (hfr p)).2.1) 2)
    ⟨hΦ, fun p => ⟨sig_norm _, by
      have e := mfderiv_chart ((hΦ p).mdifferentiableAt (by simp))
      rw [hcs, hc, (hΦe _ (hfr p)).fderiv_eq] at e
      have h2 := sig_inj (f p)
      rw [← e] at h2
      exact h2⟩⟩
    (fun p => by
      have hp := hfr p
      have e : OMA.S_mo_488270.pullbackCoefficients (n := 3) (fun p => ((ρ₀ (f p)) ^ 2)⁻¹) (fun p : M => sig (f p)) p =ᶠ[𝓝 (f p)]
          fun w => U w ^ 4 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        filter_upwards [near _ hp] with w hw
        ext i j
        have h1 : OMA.S_mo_488270.pullbackCoefficients (n := 3) (fun p => ((ρ₀ (f p)) ^ 2)⁻¹) (fun p : M => sig (f p)) p w i j =
            ((ρ₀ (f (c w))) ^ 2)⁻¹ * inner ℝ (fderiv ℝ ((fun p : M => sig (f p)) ∘ c) w (EuclideanSpace.single i 1))
              (fderiv ℝ ((fun p : M => sig (f p)) ∘ c) w (EuclideanSpace.single j 1)) := rfl
        rw [h1, hfc w hw, (hΦe w hw).fderiv_eq, sig_gram]
        have b := (Bf_round w).2.ne'
        have u := (hU w hw).2.1.ne'
        simp only [ρ₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [← mul_assoc]
        congr 1
        field_simp
      have h2 := scalar_flat (z := f p) ((near _ hp).mono fun x hx => (hU x hx).1) (hU _ hp).2.1 (hU _ hp).2.2
      rw [← scalar_congr e] at h2
      rw [hc]
      refine Eq.trans h2 (by norm_num))
  have hcd : ∀ z, ‖z‖ < r → ContDiffAt ℝ ∞ (Ψ ∘ c) z := by
    intro z hz
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c z := by
      refine (contMDiffOn_isOpenEmbedding_symm hf).contMDiffAt (hf.isOpen_range.mem_nhds ⟨c z, hfc z hz⟩)
    exact (ContMDiffAt.comp z (hΨ.1 (c z)) h1).contDiffAt
  refine ⟨Ψ ∘ c, (near 0 (by simpa using hr)).mono fun z hz => ⟨hcd z hz, (hΨ.2 (c z)).1, ?_, ?_⟩⟩
  · have h2 := (hΨ.2 (c z)).2
    have e := mfderiv_chart ((hΨ.1 (c z)).mdifferentiableAt (by simp))
    rw [hcs, hc, hfc z hz] at e
    rw [← e]
    exact h2
  · have h2 := hS (c z)
    rw [hc, hfc z hz] at h2
    have e : OMA.S_mo_488270.pullbackCoefficients (n := 3) (fun p => (ρ₀ (f p)) ^ 2) Ψ (c z) =ᶠ[𝓝 z]
        fun w i j => ((Bf 1 (1 / 4) 0 w / U w) ^ 2) ^ 2 *
          inner ℝ (fderiv ℝ (Ψ ∘ c) w (EuclideanSpace.single i 1)) (fderiv ℝ (Ψ ∘ c) w (EuclideanSpace.single j 1)) := by
      filter_upwards [near z hz] with w hw
      ext i j
      have h1 : OMA.S_mo_488270.pullbackCoefficients (n := 3) (fun p => (ρ₀ (f p)) ^ 2) Ψ (c z) w i j =
          ρ₀ (f (c w)) ^ 2 * inner ℝ (fderiv ℝ (Ψ ∘ c) w (EuclideanSpace.single i 1)) (fderiv ℝ (Ψ ∘ c) w (EuclideanSpace.single j 1)) := rfl
      rw [h1, hfc w hw]
    rw [← scalar_congr e]
    refine Eq.trans h2 (by norm_num)

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology

noncomputable section

theorem Sm.pow {f : E3 → ℝ} (hf : Sm f) (n : ℕ) : Sm fun x => f x ^ n := by
  filter_upwards [hf] with z h using h.pow n

theorem Sm.const (c : ℝ) : Sm fun _ => c := Eventually.of_forall fun _ => contDiffAt_const

theorem jet_C_mul {f : E3 → ℝ} (hf : Sm f) (c : ℝ) : jet (fun x => c * f x) = C c * jet f := by
  rw [jet_mul (Sm.const c) hf, jet_const]

theorem jet_mono {a : Fin 3 → E3 → ℝ} (ha : ∀ i, Sm (a i)) (i j k : ℕ) (c : ℝ) :
    Sm (fun x => c * (a 0 x ^ i * a 1 x ^ j * a 2 x ^ k)) ∧
    jet (fun x => c * (a 0 x ^ i * a 1 x ^ j * a 2 x ^ k)) = C c * (jet (a 0) ^ i * jet (a 1) ^ j * jet (a 2) ^ k) := by
  have h0 := (ha 0).pow i
  have h1 := (ha 1).pow j
  have h2 := (ha 2).pow k
  refine ⟨(Sm.const c).mul ((h0.mul h1).mul h2), ?_⟩
  rw [jet_C_mul ((h0.mul h1).mul h2), jet_mul (h0.mul h1) h2, jet_mul h0 h1, jet_pow (ha 0), jet_pow (ha 1), jet_pow (ha 2)]

theorem jet_Psub {a : Fin 3 → E3 → ℝ} (ha : ∀ i, Sm (a i)) :
    jet (fun x => pf (a 0 x) (a 1 x) (a 2 x)) = Psub fun i => jet (a i) := by
  have m := jet_mono ha
  have add : ∀ {f g : E3 → ℝ} {F H : PS}, (Sm f ∧ jet f = F) → (Sm g ∧ jet g = H) → (Sm (fun x => f x + g x) ∧ jet (fun x => f x + g x) = F + H) :=
    fun h h' => ⟨h.1.add h'.1, by rw [jet_add h.1 h'.1, h.2, h'.2]⟩
  have h := add (add (add (add (add (add (add (add (add (add (add (m 1 1 9 5) (m 1 3 7 (-30))) (m 1 5 5 63)) (m 1 7 3 (-30))) (m 1 9 1 5))
    (m 3 1 7 (-30))) (m 3 7 1 (-30))) (m 5 1 5 63)) (m 5 5 1 63)) (m 7 1 3 (-30))) (m 7 3 1 (-30))) (m 9 1 1 5)
  rw [Psub, ← h.2]
  congr 1
  funext x
  simp only [pf]; ring

theorem sm_X (i : Fin 3) : Sm fun x => x i := by
  have h : ContDiff ℝ ∞ fun x : E3 => x i := by fun_prop
  exact Eventually.of_forall fun z => h.contDiffAt

theorem Sm.pf {a : Fin 3 → E3 → ℝ} (ha : ∀ i, Sm (a i)) : Sm (fun x => Mo488270.pf (a 0 x) (a 1 x) (a 2 x)) := by
  filter_upwards [ha 0, ha 1, ha 2] with z h0 h1 h2
  simp only [Mo488270.pf]
  fun_prop

theorem jet_pf' : jet (fun x : E3 => pf (x 0) (x 1) (x 2)) = PP := by
  rw [jet_Psub (a := fun i x => x i) sm_X, PP_eq]
  congr 1; funext i; exact jet_coord i

theorem jet_order_one {f : E3 → ℝ} (h : f 0 = 0) : Dg (1 ≤ ·) (jet f) := by
  intro k hk
  rw [(Finsupp.degree_eq_zero_iff k).1 (by omega), coeff_zero_eq_constantCoeff_apply, jet_zero_coeff, h]

theorem jet_sub {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) : jet (fun z => f z - g z) = jet f - jet g := by
  have h := jet_add hf ((Sm.const (-1)).mul hg)
  rw [jet_mul (Sm.const (-1)) hg, jet_const, map_neg, map_one] at h
  rw [show (fun z => f z - g z) = fun z => f z + -1 * g z by funext z; ring, h]; ring

/-- composition with a map tangent to the identity does not change the lowest part of a jet -/
theorem jet_comp_id (n : ℕ) : ∀ {f : E3 → ℝ} {φ : E3 → E3}, Sm f → Smv φ → φ 0 = 0 → (∀ i, Dg (2 ≤ ·) (jet (fun z => φ z i) - X i)) →
    Dg (n ≤ ·) (jet f) → Dg (n + 1 ≤ ·) (jet (fun z => f (φ z)) - jet f) := by
  induction n with
  | zero =>
    intro f φ _ _ h0 _ _ k hk
    rw [(Finsupp.degree_eq_zero_iff k).1 (by omega), map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, jet_zero_coeff, jet_zero_coeff, h0, sub_self]
  | succ n ih =>
    intro f φ hf hφ h0 h2 h k hk
    rcases hm : k.degree with _ | m
    · rw [(Finsupp.degree_eq_zero_iff k).1 hm, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, jet_zero_coeff, jet_zero_coeff, h0, sub_self]
    · obtain ⟨i, hi⟩ := exists_ne hm
      rw [show (0 : ℝ) = coeff k (0 : PS) by simp]
      refine coeff_step hi ?_
      rw [map_sub, pderiv_comp hf hφ h0, map_zero, map_zero, pderiv_jet hf]
      have h1 : ∀ j, Dg (n ≤ ·) (jet (dd j f)) := fun j => by
        rw [← pderiv_jet hf]; exact (h.pderiv j).mono fun a ha => by omega
      have h3 : ∀ j, Dg (n + 1 ≤ ·) ((pderiv ℝ i (jet fun z => φ z j) - pderiv ℝ i (X j)) * jet fun z => dd j f (φ z)) := fun j => by
        rw [← map_sub]
        exact (((h2 j).pderiv i).mono (B := (1 ≤ ·)) fun a ha => by omega).mul_ge (jet_comp_order n (hf.d j) hφ h0 (h1 j)) |>.weak (by omega)
      have h4 := ih (hf.d i) hφ h0 h2 (h1 i)
      have e : (∑ j, pderiv ℝ i (jet fun z => φ z j) * jet fun z => dd j f (φ z)) - jet (dd i f) =
          (∑ j, (pderiv ℝ i (jet fun z => φ z j) - pderiv ℝ i (X j)) * jet fun z => dd j f (φ z)) + ((jet fun z => dd i f (φ z)) - jet (dd i f)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        have : ∑ j, pderiv ℝ i (X j : PS) * (jet fun z => dd j f (φ z)) = jet fun z => dd i f (φ z) := by
          simp only [pderiv_X, Fin.sum_univ_three]
          fin_cases i <;> simp
        rw [this]; ring
      rw [e]
      simp only [Fin.sum_univ_three]
      exact ((((h3 0).add (h3 1)).add (h3 2)).add h4) _ (by rw [degree_step hi hm]; omega)

theorem jet_Lap {f : E3 → ℝ} (hf : Sm f) : jet (Lap f) = lap (jet f) := by
  have h := fun i => (hf.d i).d i
  have e : Lap f = fun x => dd 0 (dd 0 f) x + dd 1 (dd 1 f) x + dd 2 (dd 2 f) x := by funext x; simp only [Lap, Fin.sum_univ_three]
  rw [e, jet_add ((h 0).add (h 1)) (h 2), jet_add (h 0) (h 1)]
  simp only [lap, Fin.sum_univ_three, pderiv_jet hf, pderiv_jet (hf.d _)]

theorem Ya.jet {V : E3 → ℝ} (hV : Sm V) (h : Ya V) : lap (Mo488270.jet V) = C (-(3 / 4)) * Mo488270.jet V ^ 5 := by
  rw [← jet_Lap hV, jet_congr (g := fun x => -(3 / 4) * V x ^ 5) h, jet_C_mul (hV.pow 5), jet_pow hV]

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology

noncomputable section

theorem Tf_Sm (al e : ℝ) (b : Fin 3 → ℝ) : Sm (Tf al e b) := Eventually.of_forall fun x => Tf_smooth al e b x

theorem dd_Tf (al e : ℝ) (b : Fin 3 → ℝ) (i : Fin 3) (x : E3) : dd i (Tf al e b) x = b i + 2 * e * x i := cd_quad al e b i x

theorem Tf_rpow_Sm {al : ℝ} (hal : 0 < al) (e : ℝ) (b : Fin 3 → ℝ) (p : ℝ) : Sm fun x => Tf al e b x ^ p :=
  (Tf_pos hal e b).mono fun x hx => (Tf_smooth al e b x).rpow_const_of_ne hx.ne'

theorem dd_Tf_rpow {al : ℝ} (hal : 0 < al) (e : ℝ) (b : Fin 3 → ℝ) (p : ℝ) (i : Fin 3) :
    dd i (fun x => Tf al e b x ^ p) =ᶠ[𝓝 0] fun x => (p * (b i + 2 * e * x i)) * Tf al e b x ^ (p - 1) := by
  filter_upwards [Tf_pos hal e b] with x hx
  have h := (((Tf_smooth al e b x).differentiableAt (by simp)).hasFDerivAt.rpow_const (p := p) (Or.inl hx.ne')).fderiv
  have h2 := dd_Tf al e b i x
  simp only [dd] at h2 ⊢
  rw [h, ContinuousLinearMap.smul_apply, h2, smul_eq_mul]; ring

theorem Bf_Sm {al : ℝ} (hal : 0 < al) (e : ℝ) (b : Fin 3 → ℝ) : Sm (Bf al e b) := Tf_rpow_Sm hal e b _

/-- the round factors solve the Yamabe equation -/
theorem Ya_Bf {al e : ℝ} {b : Fin 3 → ℝ} (hal : 0 < al) (hd : 4 * al * e - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) = 1) : Ya (Bf al e b) := by
  have h2 : ∀ i, dd i (dd i (Bf al e b)) =ᶠ[𝓝 0] fun x => (-(1 / 2) * (2 * e)) * Tf al e b x ^ (-(3 / 2) : ℝ) +
      (-(1 / 2) * (b i + 2 * e * x i)) * ((-(3 / 2) * (b i + 2 * e * x i)) * Tf al e b x ^ (-(5 / 2) : ℝ)) := by
    intro i
    have e1 : dd i (Bf al e b) =ᶠ[𝓝 0] fun x => (-(1 / 2) * dd i (Tf al e b) x) * Tf al e b x ^ (-(3 / 2) : ℝ) := by
      filter_upwards [dd_Tf_rpow hal e b (-(1 / 2)) i] with x hx
      rw [dd_Tf, show Bf al e b = fun x => Tf al e b x ^ (-(1 / 2) : ℝ) from rfl, hx, show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num]
    have s1 : Sm fun x => -(1 / 2) * dd i (Tf al e b) x := (Sm.const _).mul ((Tf_Sm al e b).d i)
    have e3 : ∀ x, dd i (fun x => -(1 / 2) * dd i (Tf al e b) x) x = -(1 / 2) * (2 * e) := by
      intro x
      have h := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (2 * e) |>.const_add (b i) |>.const_mul (-(1 / 2))
      rw [show (fun x => -(1 / 2) * dd i (Tf al e b) x) = fun x => -(1 / 2) * (b i + 2 * e * (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x) by
        funext x; rw [dd_Tf]; rfl, dd, h.fderiv]
      simp
    refine (dd_congr e1 i).trans ?_
    filter_upwards [dd_mul s1 (Tf_rpow_Sm hal e b (-(3 / 2))) i, dd_Tf_rpow hal e b (-(3 / 2)) i] with x h1 h2
    rw [h1, h2, e3, dd_Tf, show (-(3 / 2) - 1 : ℝ) = -(5 / 2) by norm_num]
    try ring
  filter_upwards [h2 0, h2 1, h2 2, Tf_pos hal e b] with x h0 h1 h2 hx
  have p1 : Tf al e b x ^ (-(3 / 2) : ℝ) = Tf al e b x * Tf al e b x ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
  have p2 : Bf al e b x ^ 5 = Tf al e b x ^ (-(5 / 2) : ℝ) := by
    rw [show Bf al e b x = Tf al e b x ^ (-(1 / 2) : ℝ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [p2]
  simp only [Lap, Fin.sum_univ_three]
  rw [h0, h1, h2, p1]
  generalize Tf al e b x ^ (-(5 / 2) : ℝ) = q
  simp only [Tf]
  linear_combination (-(3 / 4) * q) * hd

theorem jet_Tf (al e : ℝ) (b : Fin 3 → ℝ) : jet (Tf al e b) = C al + Ln b + C e * R2 := by
  have s := sm_X
  have l := fun i => (Sm.const (b i)).mul (s i)
  have q := fun i => (s i).pow 2
  rw [show Tf al e b = fun x => (al + ((b 0 * x 0 + b 1 * x 1) + b 2 * x 2)) + e * ((x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2) from rfl,
    jet_add ((Sm.const al).add (((l 0).add (l 1)).add (l 2))) ((Sm.const e).mul (((q 0).add (q 1)).add (q 2))),
    jet_add (Sm.const al) (((l 0).add (l 1)).add (l 2)), jet_add ((l 0).add (l 1)) (l 2), jet_add (l 0) (l 1),
    jet_C_mul (((q 0).add (q 1)).add (q 2)), jet_add ((q 0).add (q 1)) (q 2), jet_add (q 0) (q 1),
    jet_const, jet_C_mul (s 0), jet_C_mul (s 1), jet_C_mul (s 2), jet_pow (s 0), jet_pow (s 1), jet_pow (s 2), jet_coord, jet_coord, jet_coord]
  rfl

theorem jet_Bf {al : ℝ} (hal : 0 < al) (e : ℝ) (b : Fin 3 → ℝ) : jet (Bf al e b) ^ 4 * (C al + Ln b + C e * R2) ^ 2 = 1 := by
  rw [← jet_Tf, ← jet_pow (Bf_Sm hal e b), ← jet_pow (Tf_Sm al e b), ← jet_mul ((Bf_Sm hal e b).pow 4) ((Tf_Sm al e b).pow 2), ← map_one C, ← jet_const]
  refine jet_congr ?_
  filter_upwards [Tf_pos hal e b] with x hx
  rw [show Bf al e b x = Tf al e b x ^ (-(1 / 2) : ℝ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast, ← Real.rpow_add hx]
  norm_num

/-- jets of maps tangent to the identity -/
theorem jet_tangent {f : E3 → ℝ} (hf : Sm f) (h0 : f 0 = 0) (i : Fin 3) (h1 : ∀ j, dd j f 0 = if i = j then 1 else 0) :
    Dg (2 ≤ ·) (jet f - X i) := by
  intro k hk
  rcases hm : k.degree with _ | m
  · rw [(Finsupp.degree_eq_zero_iff k).1 hm, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, jet_zero_coeff, h0]; simp
  · obtain ⟨j, hj⟩ := exists_ne hm
    rw [show (0 : ℝ) = coeff k (0 : PS) by simp]
    refine coeff_step hj ?_
    have h := degree_step hj hm
    have hz : k - Finsupp.single j 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    rw [map_sub, pderiv_jet hf, hz, map_sub, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, jet_zero_coeff, h1, pderiv_X]
    by_cases e : i = j <;> simp [e, Pi.single_apply, eq_comm]

theorem cf_second {f : E3 → ℝ} (hf : Sm f) : (dd 0 (dd 0 f) 0 = 0 → cf (jet f) 2 0 0 = 0) ∧ (dd 2 (dd 2 f) 0 = 0 → cf (jet f) 0 0 2 = 0) := by
  have h : ∀ i, cf (pderiv ℝ i (pderiv ℝ i (jet f))) 0 0 0 = dd i (dd i f) 0 := fun i => by
    rw [pderiv_jet hf, pderiv_jet (hf.d i), ← jet_zero_coeff (dd i (dd i f)), ← coeff_zero_eq_constantCoeff_apply, cf,
      show (Finsupp.equivFunOnFinite.symm ![0, 0, 0] : Fin 3 →₀ ℕ) = 0 by ext t; fin_cases t <;> simp]
  constructor <;> intro h1
  · have h2 := h 0
    rw [h1, (cf_pderiv _ _ _ _).1, (cf_pderiv _ _ _ _).1] at h2
    norm_num at h2; exact h2
  · have h2 := h 2
    rw [h1, (cf_pderiv _ _ _ _).2.2, (cf_pderiv _ _ _ _).2.2] at h2
    norm_num at h2; exact h2

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

theorem Ja_apply {φ : E3 → E3} {z : E3} (h : DifferentiableAt ℝ φ z) (c i : Fin 3) : Geo.Ja φ z c i = fderiv ℝ φ z (EuclideanSpace.single i 1) c := by
  have := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp z h.hasFDerivAt
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) this.fderiv

theorem exists_inverse {φ : E3 → E3} (hφ : Smv φ) (h0 : φ 0 = 0) (hd : (Geo.Ja φ 0).det ≠ 0) :
    ∃ y : E3 → E3, Smv y ∧ y 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : E3), φ (y x) = x := by
  have h1 := hφ.self_of_nhds
  have hinj : Function.Injective (fderiv ℝ φ 0) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h2 : (Geo.Ja φ 0).mulVec (WithLp.ofLp u) = 0 := by
      funext c
      have hu' : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Fin.sum_univ_three]; fin_cases j <;> simp
      have h3 := congrArg (fun v : E3 => v c) hu
      simp only at h3
      rw [hu', map_sum] at h3
      simp only [map_smul, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Ja_apply (h1.differentiableAt (by simp))]
      simp only [PiLp.zero_apply] at h3
      rw [Pi.zero_apply]; linarith
    have h4 := Matrix.eq_zero_of_mulVec_eq_zero hd h2
    ext c; exact congrFun h4 c
  obtain ⟨e, he⟩ := exists_equiv hinj
  have hd0 : HasFDerivAt φ (e : E3 →L[ℝ] E3) 0 := by
    rw [he]; exact (h1.differentiableAt (by simp)).hasFDerivAt
  let F := h1.toOpenPartialHomeomorph φ hd0 (by simp)
  have hF : ∀ x, F x = φ x := fun x => rfl
  have hs0 : (0 : E3) ∈ F.source := h1.mem_toOpenPartialHomeomorph_source hd0 (by simp)
  have ht0 : (0 : E3) ∈ F.target := by have := F.map_source hs0; rwa [hF, h0] at this
  have f0 : F.symm 0 = 0 := by have := F.left_inv hs0; rwa [hF, h0] at this
  have hs : ContDiffAt ℝ ∞ F.symm 0 := F.contDiffAt_symm (f₀' := e) ht0 (by rw [f0]; exact hd0) (by rw [f0]; exact h1)
  refine ⟨F.symm, ?_, f0, ?_⟩
  · have hc : Tendsto F.symm (𝓝 0) (𝓝 0) := by
      have := (F.symm.continuousAt (x := 0) ht0); rwa [ContinuousAt, f0] at this
    have hi : ∀ᶠ x in 𝓝 (0 : E3), (Geo.Ja φ x).det ≠ 0 := by
      have : ContinuousAt (fun x => (Geo.Ja φ x).det) 0 := (Geo.det_smooth (Geo.SM.Ja h1)).continuousAt
      exact this.eventually_ne hd
    filter_upwards [F.open_target.mem_nhds ht0, hc.eventually hφ, hc.eventually hi] with v hv h2 h3
    have hinj' : Function.Injective (fderiv ℝ φ (F.symm v)) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h2' : (Geo.Ja φ (F.symm v)).mulVec (WithLp.ofLp u) = 0 := by
        funext c
        have hu' : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [Fin.sum_univ_three]; fin_cases j <;> simp
        have h3 := congrArg (fun v : E3 => v c) hu
        simp only at h3
        rw [hu', map_sum] at h3
        simp only [map_smul, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Ja_apply (h2.differentiableAt (by simp))]
        simp only [PiLp.zero_apply] at h3
        rw [Pi.zero_apply]; linarith
      have h4 := Matrix.eq_zero_of_mulVec_eq_zero h3 h2'
      ext c; exact congrFun h4 c
    obtain ⟨e', he'⟩ := exists_equiv hinj'
    refine F.contDiffAt_symm (f₀' := e') hv ?_ h2
    rw [he']; exact (h2.differentiableAt (by simp)).hasFDerivAt
  · filter_upwards [F.open_target.mem_nhds ht0] with v hv using F.right_inv hv

/-- `lap` of the perturbation has at least the order of the perturbation -/
theorem lap_pert {Bj δ : PS} (h1 : lap Bj = C (-(3 / 4)) * Bj ^ 5) (h2 : lap (Bj - δ) = C (-(3 / 4)) * (Bj - δ) ^ 5) :
    ∃ H, lap δ = H * δ := by
  refine ⟨C (-(3 / 4)) * (5 * Bj ^ 4 - 10 * Bj ^ 3 * δ + 10 * Bj ^ 2 * δ ^ 2 - 5 * Bj * δ ^ 3 + δ ^ 4), ?_⟩
  have h : lap Bj = lap (Bj - δ) + lap δ := by rw [← lap_add]; congr 1; ring
  linear_combination h1 - h - h2

/-- second derivatives of a composition, modulo the terms with a second derivative of the inner map -/
theorem lap_comp {f : E3 → ℝ} {φ : E3 → E3} (hf : Sm f) (hφ : Smv φ) (h0 : φ 0 = 0) {n : ℕ} (hn : Dg (n + 2 ≤ ·) (jet f)) :
    Dg (n + 1 ≤ ·) (lap (jet fun x => f (φ x)) - ∑ i, ∑ k, C ((Geo.Ja φ 0 * (Geo.Ja φ 0)ᵀ) i k) * jet fun x => dd k (dd i f) (φ x)) := by
  have o1 : ∀ i, Dg (n + 1 ≤ ·) (jet fun x => dd i f (φ x)) := fun i => jet_comp_order _ (hf.d i) hφ h0 (by
    rw [← pderiv_jet hf]; exact (hn.pderiv i).mono fun a ha => by omega)
  have o2 : ∀ i k, Dg (n ≤ ·) (jet fun x => dd k (dd i f) (φ x)) := fun i k => jet_comp_order _ ((hf.d i).d k) hφ h0 (by
    rw [← pderiv_jet (hf.d i), ← pderiv_jet hf]; exact ((hn.pderiv i).pderiv k).mono fun a ha => by omega)
  have a1 : ∀ i j, Dg (1 ≤ ·) (pderiv ℝ j (jet fun z => φ z i) - C (Geo.Ja φ 0 i j)) := fun i j => by
    rw [pderiv_jet (hφ.coord i), ← jet_const, ← jet_sub ((hφ.coord i).d j) (Sm.const _)]
    exact jet_order_one (sub_self _)
  have hj : ∀ j, Dg (n + 1 ≤ ·) (pderiv ℝ j (pderiv ℝ j (jet fun x => f (φ x))) - ∑ i, ∑ k, C (Geo.Ja φ 0 i j * Geo.Ja φ 0 k j) * jet fun x => dd k (dd i f) (φ x)) := by
    intro j
    rw [pderiv_comp hf hφ h0]
    have e : pderiv ℝ j (∑ i, pderiv ℝ j (jet fun z => φ z i) * jet fun z => dd i f (φ z)) - ∑ i, ∑ k, C (Geo.Ja φ 0 i j * Geo.Ja φ 0 k j) * (jet fun x => dd k (dd i f) (φ x)) =
        ∑ i, (pderiv ℝ j (pderiv ℝ j (jet fun z => φ z i)) * (jet fun z => dd i f (φ z)) +
          ∑ k, ((pderiv ℝ j (jet fun z => φ z i) - C (Geo.Ja φ 0 i j)) * (pderiv ℝ j (jet fun z => φ z k) * jet fun x => dd k (dd i f) (φ x)) +
            C (Geo.Ja φ 0 i j) * ((pderiv ℝ j (jet fun z => φ z k) - C (Geo.Ja φ 0 k j)) * jet fun x => dd k (dd i f) (φ x)))) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, pderiv_comp (hf.d i) hφ h0]
      simp only [smul_eq_mul, Fin.sum_univ_three, map_mul]
      ring
    rw [e]
    have t : ∀ i k, Dg (n + 1 ≤ ·) ((pderiv ℝ j (jet fun z => φ z i) - C (Geo.Ja φ 0 i j)) * (pderiv ℝ j (jet fun z => φ z k) * jet fun x => dd k (dd i f) (φ x)) +
            C (Geo.Ja φ 0 i j) * ((pderiv ℝ j (jet fun z => φ z k) - C (Geo.Ja φ 0 k j)) * jet fun x => dd k (dd i f) (φ x))) := fun i k =>
      (((a1 i j).mul_ge ((o2 i k).mul_left _)).weak (by omega)).add ((((a1 k j).mul_ge (o2 i k)).weak (by omega)).mul_left _)
    simp only [Fin.sum_univ_three]
    have u := fun i => ((o1 i).mul_left (pderiv ℝ j (pderiv ℝ j (jet fun z => φ z i)))).add (((t i 0).add (t i 1)).add (t i 2))
    exact ((u 0).add (u 1)).add (u 2)
  have e2 : lap (jet fun x => f (φ x)) - ∑ i, ∑ k, C ((Geo.Ja φ 0 * (Geo.Ja φ 0)ᵀ) i k) * (jet fun x => dd k (dd i f) (φ x)) =
      ∑ j, (pderiv ℝ j (pderiv ℝ j (jet fun x => f (φ x))) - ∑ i, ∑ k, C (Geo.Ja φ 0 i j * Geo.Ja φ 0 k j) * jet fun x => dd k (dd i f) (φ x)) := by
    simp only [lap, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply, map_add]
    ring
  rw [e2]
  simp only [Fin.sum_univ_three] at hj ⊢
  exact ((hj 0).add (hj 1)).add (hj 2)

/-- the linear part of `φ` is conformal -/
theorem linear_part {w W : E3 → ℝ} {al e : ℝ} {b : Fin 3 → ℝ} {φ : E3 → E3} (hW : Sm W) (hw : ∀ᶠ x in 𝓝 (0 : E3), w x = 1 - W x)
    (hW2 : Dg (12 ≤ ·) (jet W - PP)) (p : Pair w al e b φ) (hd : (Geo.Ja φ 0).det ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ Geo.Ja φ 0 * (Geo.Ja φ 0)ᵀ = μ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hB := Bf_Sm p.hal e b
  have hWφ := hW.comp p.s p.z
  have hPf : Sm fun x : E3 => pf (x 0) (x 1) (x 2) := Sm.pf (a := fun i x => x i) sm_X
  set P : E3 → ℝ := fun x => pf (x 0) (x 1) (x 2) with hP
  have jP : jet P = PP := jet_pf'
  have hPφ := hPf.comp p.s p.z
  have o0 : Dg (12 ≤ ·) (jet (fun x => W (φ x)) - jet fun x => P (φ x)) := by
    rw [← jet_sub hWφ hPφ]
    have sWP : Sm fun x => W x - P x := by simpa [sub_eq_add_neg] using hW.add ((Sm.const (-1)).mul hPf)
    exact jet_comp_order 12 sWP p.s p.z (by rw [jet_sub hW hPf, jP]; exact hW2)
  have o1 : Dg (11 ≤ ·) (jet fun x => P (φ x)) := jet_comp_order 11 hPf p.s p.z (by rw [jP]; exact Dg_PP.of_eq le_rfl)
  have oW : Dg (11 ≤ ·) (jet fun x => W (φ x)) := by
    rw [show (jet fun x => W (φ x)) = (jet (fun x => W (φ x)) - jet fun x => P (φ x)) + jet fun x => P (φ x) by ring]
    exact (o0.weak (by omega)).add o1
  have hV : Ya fun x => Bf al e b x - Bf al e b x * W (φ x) := by
    refine p.y.congr ?_
    filter_upwards [(p.s.tendsto p.z).eventually hw] with x hx
    rw [hx]; ring
  have sδ := hB.mul hWφ
  have sV : Sm fun x => Bf al e b x - Bf al e b x * W (φ x) := by simpa [sub_eq_add_neg] using hB.add ((Sm.const (-1)).mul sδ)
  have jV := hV.jet sV
  rw [jet_sub hB sδ] at jV
  obtain ⟨H, hH⟩ := lap_pert ((Ya_Bf p.hal p.d).jet hB) jV
  have jδ : jet (fun x => Bf al e b x * W (φ x)) = jet (Bf al e b) * jet fun x => W (φ x) := jet_mul hB hWφ
  have oδ : Dg (11 ≤ ·) (lap (jet fun x => Bf al e b x * W (φ x))) := by
    rw [hH, jδ]; exact (oW.mul_left _).mul_left _
  have hκ : Bf al e b 0 ≠ 0 := by
    have h := (Tf_pos p.hal e b).self_of_nhds
    exact (Real.rpow_pos_of_pos h _).ne'
  have ol : Dg (10 ≤ ·) (lap (jet fun x => P (φ x))) := by
    have h1 : Dg (12 ≤ ·) (jet (fun x => Bf al e b x * W (φ x)) - C (Bf al e b 0) * jet fun x => P (φ x)) := by
      rw [jδ, show jet (Bf al e b) * (jet fun x => W (φ x)) - C (Bf al e b 0) * (jet fun x => P (φ x)) =
        (jet (Bf al e b) - C (Bf al e b 0)) * (jet fun x => W (φ x)) + C (Bf al e b 0) * ((jet fun x => W (φ x)) - jet fun x => P (φ x)) by ring]
      refine Dg.add ((Dg.mul_ge (m := 1) ?_ oW).weak (by omega)) (o0.C_mul _)
      rw [← jet_const, ← jet_sub hB (Sm.const _)]; exact jet_order_one (sub_self _)
    have h2 : Dg (10 ≤ ·) (C (Bf al e b 0) * lap (jet fun x => P (φ x))) := by
      rw [← lap_C, show C (Bf al e b 0) * (jet fun x => P (φ x)) = jet (fun x => Bf al e b x * W (φ x)) + C (-1) *
        (jet (fun x => Bf al e b x * W (φ x)) - C (Bf al e b 0) * jet fun x => P (φ x)) by rw [map_neg, map_one]; ring, lap_add]
      exact (oδ.weak (by omega)).add ((h1.C_mul _).lap_ge (by omega))
    intro k hk
    have h3 := h2 k hk
    rw [coeff_C_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hκ
  have hc := lap_comp hPf p.s p.z (n := 9) (by rw [jP]; exact Dg_PP.of_eq le_rfl)
  obtain ⟨M, hM⟩ : ∃ M, M = Geo.Ja φ 0 * (Geo.Ja φ 0)ᵀ := ⟨_, rfl⟩
  rw [← hM] at hc ⊢
  have hs2 : ∀ i k, Sm (dd k (dd i P)) := fun i k => (hPf.d i).d k
  have t1 := fun i k => (Sm.const (M i k)).mul (hs2 i k)
  have sF : Sm fun x => ∑ i, ∑ k, M i k * dd k (dd i P) x := by
    simp only [Fin.sum_univ_three]
    exact ((((t1 0 0).add (t1 0 1)).add (t1 0 2)).add (((t1 1 0).add (t1 1 1)).add (t1 1 2))).add (((t1 2 0).add (t1 2 1)).add (t1 2 2))
  have jF : ∀ ψ : E3 → E3, Smv ψ → ψ 0 = 0 → jet (fun x => ∑ i, ∑ k, M i k * dd k (dd i P) (ψ x)) = ∑ i, ∑ k, C (M i k) * jet fun x => dd k (dd i P) (ψ x) := by
    intro ψ h1 h2
    have s := fun i k => (hs2 i k).comp h1 h2
    have t := fun i k => (Sm.const (M i k)).mul (s i k)
    simp only [Fin.sum_univ_three]
    rw [jet_add ((((t 0 0).add (t 0 1)).add (t 0 2)).add (((t 1 0).add (t 1 1)).add (t 1 2))) (((t 2 0).add (t 2 1)).add (t 2 2)),
      jet_add (((t 0 0).add (t 0 1)).add (t 0 2)) (((t 1 0).add (t 1 1)).add (t 1 2)), jet_add ((t 0 0).add (t 0 1)) (t 0 2), jet_add (t 0 0) (t 0 1),
      jet_add ((t 1 0).add (t 1 1)) (t 1 2), jet_add (t 1 0) (t 1 1), jet_add ((t 2 0).add (t 2 1)) (t 2 2), jet_add (t 2 0) (t 2 1)]
    simp only [jet_C_mul (s _ _)]
  have oF : Dg (10 ≤ ·) (jet fun x => ∑ i, ∑ k, M i k * dd k (dd i P) (φ x)) := by
    rw [jF φ p.s p.z]
    have := ol.sub hc
    simpa using this
  obtain ⟨y, sy, y0, hy⟩ := exists_inverse p.s p.z hd
  have oF' : Dg (10 ≤ ·) (jet fun x => ∑ i, ∑ k, M i k * dd k (dd i P) x) := by
    have h := jet_comp_order 10 (sF.comp p.s p.z) sy y0 oF
    rwa [jet_congr (g := fun x => ∑ i, ∑ k, M i k * dd k (dd i P) x) (by filter_upwards [hy] with x hx; simp only [hx])] at h
  have jid := jF id (Eventually.of_forall fun x => contDiffAt_id) rfl
  simp only [id] at jid
  rw [jid] at oF'
  have j2 : ∀ i k, (jet fun x => dd k (dd i P) x) = pderiv ℝ k (pderiv ℝ i PP) := fun i k => by
    rw [← jP, pderiv_jet hPf, pderiv_jet (hPf.d i)]
  simp only [j2] at oF'
  have h9 : ∀ i k, Dg (· = 9) (C (M i k) * pderiv ℝ k (pderiv ℝ i PP)) := fun i k => (((Dg_PP.pderiv i).pderiv k).mono fun n hn => by omega).C_mul _
  have hz : ∑ i, ∑ k, C (M i k) * pderiv ℝ k (pderiv ℝ i PP) = 0 := by
    have h := hp_zero_of oF' (n := 9) (by omega)
    rwa [hp_self] at h
    simp only [Fin.sum_univ_three]
    exact ((((h9 0 0).add (h9 0 1)).add (h9 0 2)).add (((h9 1 0).add (h9 1 1)).add (h9 1 2))).add (((h9 2 0).add (h9 2 1)).add (h9 2 2))
  have hsym : ∀ i k, M i k = M k i := fun i k => by
    rw [hM]; simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hcomm : ∀ i k, pderiv ℝ i (pderiv ℝ k PP) = pderiv ℝ k (pderiv ℝ i PP) := fun i k => by
    rw [← j2, ← j2]; exact jet_congr (dd_comm hPf _ _)
  have hf := factA (M 0 0) (M 1 1) (M 2 2) (2 * M 0 1) (2 * M 0 2) (2 * M 1 2) (by
    simp only [Fin.sum_univ_three] at hz
    rw [hsym 1 0, hsym 2 0, hsym 2 1, hcomm 1 0, hcomm 2 0, hcomm 2 1] at hz
    simp only [map_mul, show (C (2 : ℝ) : PS) = 2 from map_ofNat C 2]
    linear_combination hz)
  have hpos : 0 < M 0 0 := by
    have h1 : M 0 0 = Geo.Ja φ 0 0 0 ^ 2 + Geo.Ja φ 0 0 1 ^ 2 + Geo.Ja φ 0 0 2 ^ 2 := by
      rw [hM]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    refine lt_of_le_of_ne (by rw [h1]; positivity) fun h => hd ?_
    rw [h1] at h
    have a0 : Geo.Ja φ 0 0 0 = 0 := by nlinarith [sq_nonneg (Geo.Ja φ 0 0 0), sq_nonneg (Geo.Ja φ 0 0 1), sq_nonneg (Geo.Ja φ 0 0 2)]
    have a1 : Geo.Ja φ 0 0 1 = 0 := by nlinarith [sq_nonneg (Geo.Ja φ 0 0 0), sq_nonneg (Geo.Ja φ 0 0 1), sq_nonneg (Geo.Ja φ 0 0 2)]
    have a2 : Geo.Ja φ 0 0 2 = 0 := by nlinarith [sq_nonneg (Geo.Ja φ 0 0 0), sq_nonneg (Geo.Ja φ 0 0 1), sq_nonneg (Geo.Ja φ 0 0 2)]
    rw [Matrix.det_fin_three, a0, a1, a2]; ring
  refine ⟨Real.sqrt (M 0 0), Real.sqrt_pos.2 hpos, ?_⟩
  rw [Real.sq_sqrt hpos.le]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hf
  have k1 := hsym 1 0
  have k2 := hsym 2 0
  have k3 := hsym 2 1
  ext i k
  fin_cases i <;> fin_cases k <;> simp <;> linarith

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology

noncomputable section

/-- jet of the standard round factor -/
def U0 : PS := jet (Bf 1 (1 / 4) 0)

theorem T0_pos (x : E3) : 0 < Tf 1 (1 / 4) 0 x := by
  simp only [Tf, Pi.zero_apply, zero_mul, add_zero]; positivity

theorem sm_Bf0 : Sm (Bf 1 (1 / 4) 0) :=
  Eventually.of_forall fun x => (Tf_smooth 1 (1 / 4) 0 x).rpow_const_of_ne (T0_pos x).ne'

theorem Bf0_sq (x : E3) : Bf 1 (1 / 4) 0 x ^ 2 * Tf 1 (1 / 4) 0 x = 1 := by
  have h : Bf 1 (1 / 4) 0 x = Tf 1 (1 / 4) 0 x ^ (-(1 / 2) : ℝ) := rfl
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (T0_pos x).le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ (T0_pos x).ne']

theorem sm_c (c : ℝ) : Sm fun _ : E3 => c := Eventually.of_forall fun _ => contDiffAt_const

theorem Bf0_dd (i : Fin 3) (x : E3) : dd i (Bf 1 (1 / 4) 0) x = (-(1 / 4)) * (x i * Bf 1 (1 / 4) 0 x ^ 3) := by
  have h1 := ((Tf_smooth 1 (1 / 4) 0 x).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl (T0_pos x).ne')
  have h3 : dd i (Bf 1 (1 / 4) 0) x = _ := congrArg (fun L => L (EuclideanSpace.single i 1)) h2.fderiv
  have h4 : fderiv ℝ (Tf 1 (1 / 4) 0) x (EuclideanSpace.single i 1) = (0 : Fin 3 → ℝ) i + 2 * (1 / 4) * x i := cd_quad 1 (1 / 4) 0 i x
  have h5 : Bf 1 (1 / 4) 0 x ^ 3 = Tf 1 (1 / 4) 0 x ^ (-(1 / 2) - 1 : ℝ) := by
    have h : Bf 1 (1 / 4) 0 x = Tf 1 (1 / 4) 0 x ^ (-(1 / 2) : ℝ) := rfl
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (T0_pos x).le]; norm_num
  rw [h3, h5]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, h4, Pi.zero_apply]
  ring

theorem jet_sq2 : jet (fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = R2 := by
  have s := sm_X
  have p : ∀ i, Sm fun x : E3 => x i ^ 2 := fun i => (s i).mono fun x hx => hx.pow 2
  rw [jet_add ((p 0).add (p 1)) (p 2), jet_add (p 0) (p 1), jet_pow (s 0), jet_pow (s 1), jet_pow (s 2), jet_coord, jet_coord, jet_coord, R2]

theorem sm_sq2 : Sm fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  have p : ∀ i, Sm fun x : E3 => x i ^ 2 := fun i => (sm_X i).mono fun x hx => hx.pow 2
  exact ((p 0).add (p 1)).add (p 2)

theorem U0_sq : U0 ^ 2 * (C 1 + C (1 / 4) * R2) = 1 := by
  have h : jet (Tf 1 (1 / 4) 0) = C 1 + C (1 / 4) * R2 := by
    rw [← jet_sq2, ← jet_const, ← jet_const, ← jet_mul (sm_c _) sm_sq2, ← jet_add (sm_c _) ((sm_c _).mul sm_sq2)]
    exact jet_congr (Eventually.of_forall fun x => by simp [Tf])
  have hs : Sm (Tf 1 (1 / 4) 0) := Eventually.of_forall fun x => Tf_smooth 1 (1 / 4) 0 x
  have hs2 : Sm fun x => Bf 1 (1 / 4) 0 x ^ 2 := sm_Bf0.mono fun x hx => hx.pow 2
  rw [← h, U0, ← jet_pow sm_Bf0, ← jet_mul hs2 hs, jet_congr (Eventually.of_forall fun x => Bf0_sq x), jet_const, map_one]

theorem U0_pd (i : Fin 3) : pderiv ℝ i U0 = C (-(1 / 4)) * (X i * U0 ^ 3) := by
  have hs3 : Sm fun x => Bf 1 (1 / 4) 0 x ^ 3 := sm_Bf0.mono fun x hx => hx.pow 3
  rw [U0, pderiv_jet sm_Bf0, jet_congr (Eventually.of_forall (Bf0_dd i)), jet_mul (sm_c _) ((sm_X i).mul hs3), jet_const,
    jet_mul (sm_X i) hs3, jet_coord, jet_pow sm_Bf0]

theorem U0_lap : lap U0 = C (-(3 / 4)) * U0 ^ 5 := by
  have h2 : ∀ i, pderiv ℝ i (pderiv ℝ i U0) = C (-(1 / 4)) * (U0 ^ 3 + X i * (3 * U0 ^ 2 * (C (-(1 / 4)) * (X i * U0 ^ 3)))) := by
    intro i
    have hc : ∀ F : PS, pderiv ℝ i (C (-(1 / 4)) * F) = C (-(1 / 4)) * pderiv ℝ i F := fun F => by
      rw [Derivation.leibniz, pderiv_C]; simp
    rw [U0_pd i, hc, Derivation.leibniz, Derivation.leibniz_pow, U0_pd i, pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have c1 : (C (-(3 / 4)) : PS) = 3 * C (-(1 / 4)) := by
    rw [show (3 : PS) = C 3 from (map_ofNat C 3).symm, ← map_mul]; congr 1; norm_num
  have c2 : (C (1 / 4) : PS) = - C (-(1 / 4)) := by rw [← map_neg]; congr 1; norm_num
  have h := U0_sq
  rw [c2, map_one] at h
  simp only [lap, Fin.sum_univ_three, h2]
  rw [c1]
  have e : (R2 : PS) = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := rfl
  rw [e] at h
  linear_combination (-(3 * C (-(1 / 4)) * U0 ^ 3)) * h

theorem U0_zero : constantCoeff U0 = 1 := by
  rw [U0, jet_zero_coeff]; simp [Bf]

/-- the jet of a radial polynomial -/
theorem jet_pr (q : Polynomial ℝ) : ∃ f, Sm f ∧ jet f = pr q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, h1, h2⟩ := hp
    obtain ⟨g, h3, h4⟩ := hq
    exact ⟨_, h1.add h3, by rw [jet_add h1 h3, h2, h4]; simp [pr, Polynomial.eval₂_add]⟩
  | monomial n a =>
    have h : Sm fun x : E3 => (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ n := sm_sq2.mono fun x hx => hx.pow n
    refine ⟨_, (sm_c a).mul h, ?_⟩
    rw [jet_mul (sm_c a) h, jet_pow sm_sq2, jet_sq2, jet_const, pr, Polynomial.eval₂_monomial]

/-- the approximate solution solves the equation up to degree 22 -/
theorem approx {βB : PS} (hβ : Dg (2 ≤ ·) (βB - 1)) (hP : Dg (23 ≤ ·) (lap (βB * PP) - rad (bet 1 (1 / 4)) * (βB * PP))) :
    Dg (23 ≤ ·) (lap (U0 + βB * PP) - C (-(3 / 4)) * (U0 + βB * PP) ^ 5 - C (15 / 2) * (PP * PP)) := by
  have hE := E_zero (Bj := U0) (al := 1) (e := 1 / 4) one_pos (by linear_combination (U0 ^ 2 * (C 1 + C (1 / 4) * R2) + 1) * U0_sq)
  have hPP := Dg_PP.of_eq (n := 11) le_rfl
  have hS : Dg (11 ≤ ·) (βB * PP) := hPP.mul_left _
  have hSP : Dg (13 ≤ ·) (βB * PP - PP) := by
    rw [show βB * PP - PP = (βB - 1) * PP by ring]; exact hβ.mul_ge hPP
  have hU : Dg (1 ≤ ·) (U0 - 1) := by
    intro k hk
    have : k = 0 := (Finsupp.degree_eq_zero_iff k).1 (by omega)
    subst this
    simp [U0_zero]
  have c1 : (C (-(15 / 4)) : PS) = C (-(3 / 4)) * 5 := by
    rw [show (5 : PS) = C 5 from (map_ofNat C 5).symm, ← map_mul]; congr 1; norm_num
  have c2 : (C (15 / 2) : PS) = C (-(3 / 4)) * (-10) := by
    rw [show (-10 : PS) = C (-10) by rw [map_neg]; congr 1, ← map_mul]; congr 1; norm_num
  rw [show lap (U0 + βB * PP) - C (-(3 / 4)) * (U0 + βB * PP) ^ 5 - C (15 / 2) * (PP * PP) =
      (lap (βB * PP) - rad (bet 1 (1 / 4)) * (βB * PP)) - (C (-(15 / 4)) * U0 ^ 4 - rad (bet 1 (1 / 4))) * (βB * PP) +
      C (-(3 / 4)) * (-10) * (U0 ^ 2 + U0 + 1) * ((U0 - 1) * ((βB * PP) * (βB * PP))) +
      C (-(3 / 4)) * (-10) * ((βB * PP - PP) * (βB * PP) + PP * (βB * PP - PP)) +
      C (-(3 / 4)) * (-(10 * U0 ^ 2 + 5 * U0 * (βB * PP) + (βB * PP) ^ 2)) * ((βB * PP) * (βB * PP) * (βB * PP)) by
    rw [lap_add, U0_lap, c1, c2]; ring]
  exact ((((hP.sub ((hE.mul_ge hS).weak (by omega)))).add (((hU.mul_ge (hS.mul_ge hS)).mul_left _).weak (by omega))).add
    ((((hSP.mul_ge hS).weak (by omega)).add ((hPP.mul_ge hSP).weak (by omega))).mul_left _)).add ((((hS.mul_ge hS).mul_ge hS).mul_left _).weak (by omega))

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology

noncomputable section

/-- a positive solution of the Yamabe equation near `0` which differs from the round one by `P` to leading order -/
theorem exists_U : ∃ r > 0, ∃ U om E : E3 → ℝ, (∀ x, ‖x‖ < r → ContDiffAt ℝ ∞ U x ∧ 0 < U x ∧ Lap U x = -(3 / 4) * U x ^ 5) ∧
    Sm om ∧ om 0 = 1 ∧ Sm E ∧ (∀ x, U x = Bf 1 (1 / 4) 0 x + om x * pf (x 0) (x 1) (x 2) + E x) ∧ Dg (24 ≤ ·) (jet E) ∧
    lap (hp 24 (jet E)) = C (-(15 / 2)) * (PP * PP) := by
  obtain ⟨q, p, h⟩ := radial_step (∑ j ∈ range 12, Polynomial.C (bet 1 (1 / 4) j) * Polynomial.X ^ j) 6
  have hb : rad (bet 1 (1 / 4)) = pr (∑ j ∈ range 12, Polynomial.C (bet 1 (1 / 4) j) * Polynomial.X ^ j) := by
    simp [rad, pr, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul]
  rw [← hb] at h
  obtain ⟨βB, hβ0⟩ : ∃ βB : PS, βB = 1 + R2 * pr q := ⟨_, rfl⟩
  rw [← hβ0] at h
  have hβ : Dg (2 ≤ ·) (βB - 1) := by
    rw [hβ0, add_sub_cancel_left]; exact Dg_R2'.mul (Dg.all _) fun i j hi _ => by omega
  have hP : Dg (23 ≤ ·) (lap (βB * PP) - rad (bet 1 (1 / 4)) * (βB * PP)) := by
    rw [h]
    exact ((Dg_R2p 6).mul (Dg.all _) (D := (12 ≤ ·)) fun i j hi _ => by omega).mul Dg_PP fun i j hi hj => by omega
  have hT := approx hβ hP
  obtain ⟨T, hT0⟩ : ∃ T : PS, T = U0 + βB * PP := ⟨_, rfl⟩
  rw [← hT0] at hT
  obtain ⟨d, hd⟩ : ∃ d : PS, ∀ k, coeff k d = if k.degree ≤ 30 then coeff k T else 0 := ⟨fun k => if k.degree ≤ 30 then coeff k T else 0, fun _ => rfl⟩
  obtain ⟨r, hr, U, hC, hU, hdat⟩ := exists_solution d 30 fun k hk => by rw [hd, if_neg (by omega)]
  have hPP2 : Dg (· = 22) (PP * PP) := Dg_PP.mul Dg_PP (by rintro _ _ rfl rfl; rfl)
  have hUT : Dg (24 ≤ ·) (U - T) := by
    refine cauchy_unique (-(3 / 4)) (N := 24) (fun k h0 hk => by rw [hdat k h0, hd, if_pos (by omega)]) (fun k hk => ?_) 24 le_rfl
    have h1 := hT k (by omega)
    rw [map_sub, coeff_C_mul, hPP2 k (by omega), mul_zero, sub_zero] at h1
    rw [h1, hU, sub_self, map_zero]
  have hlap : lap (hp 24 (U - T)) = C (-(15 / 2)) * (PP * PP) := by
    obtain ⟨W, hW⟩ := sub_dvd_pow_sub_pow U T 5
    have hl : lap (U - T) = lap U - lap T := by simp only [lap, Fin.sum_univ_three, map_sub]; ring
    rw [show lap (hp 24 (U - T)) = hp 22 (lap (U - T)) from (hp_lap 22 _).symm, hl,
      show lap U - lap T = C (-(3 / 4)) * W * (U - T) + C (-1) * (lap T - C (-(3 / 4)) * T ^ 5 - C (15 / 2) * (PP * PP)) + C (-(15 / 2)) * (PP * PP) by
        rw [hU, map_neg C 1, map_one, map_neg C (15 / 2)]; linear_combination (C (-(3 / 4))) * hW,
      hp_add, hp_add, hp_zero_of (hUT.mul_left _) (by omega), hp_C, hp_zero_of hT (by omega), hp_C, hp_self hPP2]
    ring
  obtain ⟨g, hg, hgj⟩ := jet_pr q
  have hs := sm_sq2.mul hg
  have hom : Sm fun x : E3 => 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * g x := (sm_c 1).add hs
  have homj : jet (fun x : E3 => 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * g x) = βB := by
    rw [jet_add (sm_c 1) hs, jet_mul sm_sq2 hg, jet_sq2, hgj, jet_const, map_one, hβ0]
  have hpf : Sm fun x : E3 => pf (x 0) (x 1) (x 2) := Sm.pf (a := fun i x => x i) sm_X
  have hUs := ev_sm hr hC
  have hE1 : Sm fun x => ev U x - Bf 1 (1 / 4) 0 x := by
    filter_upwards [hUs, sm_Bf0] with x h1 h2 using h1.sub h2
  have hE : Sm fun x : E3 => ev U x - Bf 1 (1 / 4) 0 x - (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * g x) * pf (x 0) (x 1) (x 2) := by
    filter_upwards [hE1, hom.mul hpf] with x h1 h2 using h1.sub h2
  have hEj : jet (fun x : E3 => ev U x - Bf 1 (1 / 4) 0 x - (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * g x) * pf (x 0) (x 1) (x 2)) = U - T := by
    rw [jet_sub hE1 (hom.mul hpf), jet_sub hUs sm_Bf0, jet_mul hom hpf, homj, jet_pf', jet_ev hr hC, hT0, U0]; ring
  have hU1 : constantCoeff U = 1 := by
    have h1 := hUT 0 (by simp)
    have h2 := (Dg_PP.of_eq (n := 11) le_rfl).mul_left βB
    rw [map_sub, hT0, map_add, h2 0 (by simp), add_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, U0_zero] at h1
    linarith
  have hpos : ∀ᶠ x in 𝓝 (0 : E3), 0 < ev U x :=
    (ev_contDiffAt hC (x := 0) (by simpa using hr)).continuousAt.eventually (lt_mem_nhds (by rw [ev_zero, hU1]; exact one_pos))
  obtain ⟨s, hs0, hs1⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨min r s, lt_min hr hs0, ev U, _, _, fun x hx => ?_, hom, by simp, hE, fun x => by ring, by rw [hEj]; exact hUT, by rw [hEj]; exact hlap⟩
  have hxr := hx.trans_le (min_le_left r s)
  refine ⟨ev_contDiffAt hC hxr, hs1 (by rw [dist_zero_right]; exact hx.trans_le (min_le_right r s)), ?_⟩
  have h5 : ∀ n, Cv r (U ^ n) ∧ ev (U ^ n) x = ev U x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using Cv.C r 1, by simpa using ev_C 1 x⟩
    | succ n ih => exact ⟨by rw [pow_succ]; exact ih.1.mul hC, by rw [pow_succ, ev_mul ih.1 hC hxr, ih.2, pow_succ]⟩
  rw [Lap, lap_ev hC hxr, hU, ev_mul (Cv.C r _) (h5 5).1 hxr, ev_C, (h5 5).2]

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

theorem Sm.inv {f : E3 → ℝ} (hf : Sm f) (h : f 0 ≠ 0) : Sm fun x => (f x)⁻¹ := by
  filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually_ne h] with x h1 h2 using h1.inv h2

/-- the radial factor as a function -/
theorem exists_radial_fun (al e : ℝ) : ∃ f : E3 → ℝ, Sm f ∧ f 0 = 1 ∧ Dg Even (jet f) ∧ Dg (2 ≤ ·) (jet f - 1) ∧
    Dg (20 ≤ ·) (lap (jet f * PP) - rad (bet al e) * (jet f * PP)) := by
  have hb : rad (bet al e) = pr (∑ j ∈ range 12, Polynomial.C (bet al e j) * Polynomial.X ^ j) := by
    simp [rad, pr, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul]
  obtain ⟨q, p, h⟩ := radial_step (∑ j ∈ range 12, Polynomial.C (bet al e j) * Polynomial.X ^ j) 5
  obtain ⟨g, hg, jg⟩ := jet_pr q
  have hr : Sm fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := (((sm_X 0).pow 2).add ((sm_X 1).pow 2)).add ((sm_X 2).pow 2)
  have jr : jet (fun x : E3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = R2 := jet_sq2
  have jf : jet (fun x : E3 => 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * g x) = 1 + R2 * pr q := by
    rw [jet_add (Sm.const 1) (hr.mul hg), jet_const, map_one, jet_mul hr hg, jr, jg]
  have hR := Dg_R2'
  refine ⟨fun x => 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * g x, (Sm.const 1).add (hr.mul hg), by simp, ?_, ?_, ?_⟩
  · rw [jf]
    refine (Dg.one.mono fun n hn => by subst hn; simp).add (hR.mul (pr_even q) ?_)
    rintro _ j rfl hj; exact (by decide : Even 2).add hj
  · rw [jf, add_sub_cancel_left]; exact hR.mul (Dg.all _) fun i j hi _ => by omega
  · rw [jf, hb, h]
    exact ((Dg_R2p 5).mul (Dg.all _) (D := (10 ≤ ·)) fun i j hi _ => by omega).mul Dg_PP fun i j hi hj => by omega

theorem pf_scale (s a b c : ℝ) : pf (s * a) (s * b) (s * c) = s ^ 11 * pf a b c := by simp only [pf]; ring

/-- no normalised map exists -/
theorem norm_false {U om E : E3 → ℝ} (sU : Sm U) (hU1 : U 0 = 1) (som : Sm om) (om1 : om 0 = 1) (sE : Sm E)
    (hU : ∀ x, U x = Bf 1 (1 / 4) 0 x + om x * pf (x 0) (x 1) (x 2) + E x) (hE24 : Dg (24 ≤ ·) (jet E))
    (hElap : lap (hp 24 (jet E)) = C (-(15 / 2)) * (PP * PP)) {al e : ℝ} {b : Fin 3 → ℝ} {φ : E3 → E3}
    (p : Pair (fun x => Bf 1 (1 / 4) 0 x / U x) al e b φ) (hJ : Geo.Ja φ 0 = 1)
    (n0 : dd 2 (dd 2 fun x => φ x 0) 0 = 0) (n1 : dd 0 (dd 0 fun x => φ x 1) 0 = 0) (n2 : dd 0 (dd 0 fun x => φ x 2) 0 = 0) : False := by
  have hB := Bf_Sm p.hal e b
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Bf al e b 0 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact Real.rpow_pos_of_pos (Tf_pos p.hal e b).self_of_nhds _
  have sN : Sm (Bf 1 (1 / 4) 0) := Bf_Sm one_pos _ _
  have hN1 : Bf 1 (1 / 4) 0 0 = 1 := by simp [Bf]
  have hPf : Sm fun x : E3 => pf (x 0) (x 1) (x 2) := Sm.pf (a := fun i x => x i) sm_X
  obtain ⟨βb, sβ, β1, hβe, hβ, hβP⟩ := exists_radial_fun al e
  have cU := sU.comp p.s p.z
  have cN := sN.comp p.s p.z
  have com := som.comp p.s p.z
  have cE := sE.comp p.s p.z
  have cP := hPf.comp p.s p.z
  have cφ := fun i => p.s.coord i
  have iU := cU.inv (by simp only [p.z, hU1]; norm_num)
  have iN := cN.inv (by simp only [p.z, hN1]; norm_num)
  have iβ := sβ.inv (by rw [β1]; norm_num)
  have sκB := (Sm.const κ⁻¹).mul hB
  -- the eleventh root
  have sg := ((sκB.mul com).mul iN).mul iβ
  obtain ⟨g, hg⟩ : ∃ g : E3 → ℝ, g = fun x => κ⁻¹ * Bf al e b x * om (φ x) * (Bf 1 (1 / 4) 0 (φ x))⁻¹ * (βb x)⁻¹ := ⟨_, rfl⟩
  rw [← hg] at sg
  have g1 : g 0 = 1 := by
    rw [hg]; simp only [p.z, om1, hN1, β1, ← hκ]; field_simp
  have gpos : ∀ᶠ x in 𝓝 (0 : E3), 0 < g x := sg.self_of_nhds.continuousAt.eventually (lt_mem_nhds (by rw [g1]; exact one_pos))
  obtain ⟨s, hs⟩ : ∃ s : E3 → ℝ, s = fun x => g x ^ (1 / 11 : ℝ) := ⟨_, rfl⟩
  have ss : Sm s := by
    rw [hs]; filter_upwards [sg, gpos] with x h1 h2 using h1.rpow_const_of_ne h2.ne'
  have s1 : s 0 = 1 := by rw [hs]; simp [g1]
  have s11 : ∀ᶠ x in 𝓝 (0 : E3), s x ^ 11 = g x := by
    filter_upwards [gpos] with x h
    rw [hs]; simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  have sa := fun i => ss.mul (cφ i)
  have sA3 := ((Sm.const (-1)).mul ((((sκB.mul (com.pow 2)).mul iU).mul iN))).mul ((ss.pow 22).inv (by simp only [s1]; norm_num))
  have sH := sκB.mul (iU.add ((Sm.const (-1)).mul (((com.mul cP).mul iU).mul iN)))
  have sPa := Sm.pf (a := fun i x => s x * φ x i) sa
  have sw := hB.mul (cN.mul iU)
  have sD := (Sm.const κ⁻¹).mul (hB.add ((Sm.const (-1)).mul sw))
  -- the jets
  have jD : jet (fun x => κ⁻¹ * (Bf al e b x + -1 * (Bf al e b x * (Bf 1 (1 / 4) 0 (φ x) * (U (φ x))⁻¹)))) =
      jet βb * (Psub fun i => jet fun x => s x * φ x i) +
        jet (fun x => -1 * (κ⁻¹ * Bf al e b x * om (φ x) ^ 2 * (U (φ x))⁻¹ * (Bf 1 (1 / 4) 0 (φ x))⁻¹) * (s x ^ 22)⁻¹) *
          (Psub fun i => jet fun x => s x * φ x i) ^ 2 +
        jet (fun x => κ⁻¹ * Bf al e b x * ((U (φ x))⁻¹ + -1 * (om (φ x) * pf (φ x 0) (φ x 1) (φ x 2) * (U (φ x))⁻¹ * (Bf 1 (1 / 4) 0 (φ x))⁻¹))) *
          jet fun x => E (φ x) := by
    rw [← jet_Psub sa, ← jet_pow sPa, ← jet_mul sβ sPa, ← jet_mul sA3 (sPa.pow 2), ← jet_mul sH cE,
      ← jet_add (sβ.mul sPa) (sA3.mul (sPa.pow 2)), ← jet_add ((sβ.mul sPa).add (sA3.mul (sPa.pow 2))) (sH.mul cE)]
    refine jet_congr ?_
    have q1 : ∀ᶠ x in 𝓝 (0 : E3), U (φ x) ≠ 0 := cU.self_of_nhds.continuousAt.eventually_ne (by simp only [p.z, hU1]; norm_num)
    have q2 : ∀ᶠ x in 𝓝 (0 : E3), Bf 1 (1 / 4) 0 (φ x) ≠ 0 := cN.self_of_nhds.continuousAt.eventually_ne (by simp only [p.z, hN1]; norm_num)
    have q3 : ∀ᶠ x in 𝓝 (0 : E3), βb x ≠ 0 := sβ.self_of_nhds.continuousAt.eventually_ne (by rw [β1]; norm_num)
    filter_upwards [q1, q2, q3, s11, gpos] with x h1 h2 h3 h4 h5
    have h6 : s x ≠ 0 := by
      intro h; rw [h] at h4; norm_num at h4; exact h5.ne h4
    have hu := hU (φ x)
    simp only [pf_scale]
    have t1 : βb x * (s x ^ 11 * pf (φ x 0) (φ x 1) (φ x 2)) = κ⁻¹ * Bf al e b x * om (φ x) * (Bf 1 (1 / 4) 0 (φ x))⁻¹ * pf (φ x 0) (φ x 1) (φ x 2) := by
      rw [h4, hg]; field_simp
    have t2 : ∀ q : ℝ, q * (s x ^ 22)⁻¹ * (s x ^ 11 * pf (φ x 0) (φ x 1) (φ x 2)) ^ 2 = q * pf (φ x 0) (φ x 1) (φ x 2) ^ 2 := by
      intro q; field_simp
    rw [t1, t2]
    generalize Bf 1 (1 / 4) 0 (φ x) = N at *
    generalize U (φ x) = u at *
    generalize pf (φ x 0) (φ x 1) (φ x 2) = P at *
    generalize om (φ x) = o at *
    generalize E (φ x) = E' at *
    have : u * N * (1 + -1 * (N * u⁻¹)) = u * N * (o * N⁻¹ * P + -1 * (o ^ 2 * u⁻¹ * N⁻¹) * P ^ 2 + (u⁻¹ + -1 * (o * P * u⁻¹ * N⁻¹)) * E') := by
      field_simp
      rw [hu]; ring
    have h7 := mul_left_cancel₀ (mul_ne_zero h1 h2) this
    linear_combination (κ⁻¹ * Bf al e b x) * h7
  have hφ2 : ∀ i, Dg (2 ≤ ·) (jet (fun z => φ z i) - X i) := by
    intro i
    refine jet_tangent (cφ i) (by simp [p.z]) i fun j => ?_
    have h : Geo.Ja φ 0 i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rw [hJ]
    rw [Matrix.one_apply] at h; exact h
  have os : Dg (1 ≤ ·) (jet s - 1) := by
    rw [← map_one C, ← jet_const, ← jet_sub ss (Sm.const _)]; exact jet_order_one (by rw [s1, sub_self])
  have oH : Dg (1 ≤ ·) (jet (fun x => κ⁻¹ * Bf al e b x * ((U (φ x))⁻¹ + -1 * (om (φ x) * pf (φ x 0) (φ x 1) (φ x 2) * (U (φ x))⁻¹ * (Bf 1 (1 / 4) 0 (φ x))⁻¹))) - 1) := by
    rw [← map_one C, ← jet_const, ← jet_sub sH (Sm.const _)]
    refine jet_order_one ?_
    simp only [p.z, hU1, hN1, om1, ← hκ, pf, PiLp.zero_apply]
    field_simp; ring
  have oE : Dg (24 ≤ ·) (jet fun x => E (φ x)) := jet_comp_order 24 sE p.s p.z hE24
  have oE' := jet_comp_id 24 sE p.s p.z hφ2 hE24
  have hGe : ∀ i, (jet fun x => s x * φ x i) - X i = (jet s - 1) * (jet (fun z => φ z i) - X i) + (jet s - 1) * X i + (jet (fun z => φ z i) - X i) := by
    intro i; rw [jet_mul ss (cφ i)]; ring
  have hX : (fun i => X i + ((jet fun x => s x * φ x i) - X i) : Fin 3 → PS) = fun i => jet fun x => s x * φ x i := by funext i; ring
  have cfX : ∀ (F : PS) (i : Fin 3) (a b c : ℕ), ![a, b, c] i = 0 → cf (F * X i) a b c = 0 := by
    intro F i a b c h
    have h1 : cf ((X i : PS) * F) a b c = 0 := by
      have e0 : (X 0 : PS) = mo 1 0 0 1 := by rw [mo_eq]; simp
      have e1 : (X 1 : PS) = mo 0 1 0 1 := by rw [mo_eq]; simp
      have e2 : (X 2 : PS) = mo 0 0 1 1 := by rw [mo_eq]; simp
      fin_cases i <;> simp at h
      · simp only [Fin.zero_eta]; rw [e0, cf_mo_mul, sh, if_neg (by omega), mul_zero]
      · simp only [Fin.mk_one]; rw [e1, cf_mo_mul, sh, if_neg (by omega), mul_zero]
      · simp only [Fin.reduceFinMk]; rw [e2, cf_mo_mul, sh, if_neg (by omega), mul_zero]
    rwa [mul_comm] at h1
  have hn : ∀ (i : Fin 3) (a b c : ℕ), a + b + c = 2 → ![a, b, c] i = 0 → cf (jet fun z => φ z i) a b c = 0 → cf ((jet fun x => s x * φ x i) - X i) a b c = 0 := by
    intro i a b c h1 h2 h3
    rw [hGe, cf_add, cf_add, (os.mul_ge (hφ2 i)).cf (by omega), cfX _ _ _ _ _ h2, zero_add, zero_add,
      show jet (fun z => φ z i) - X i = jet (fun z => φ z i) + (-1) * X i by ring, cf_add, h3, cfX _ _ _ _ _ h2, add_zero]
  have hYV := (p.y.congr (V' := fun x => Bf al e b x * (Bf 1 (1 / 4) 0 (φ x) * (U (φ x))⁻¹)) (Eventually.of_forall fun x => by
    simp only; rw [div_eq_mul_inv])).jet sw
  have hYB := (Ya_Bf p.hal p.d).jet hB
  have hκD : C κ * jet (fun x => κ⁻¹ * (Bf al e b x + -1 * (Bf al e b x * (Bf 1 (1 / 4) 0 (φ x) * (U (φ x))⁻¹)))) =
      jet (Bf al e b) - jet fun x => Bf al e b x * (Bf 1 (1 / 4) 0 (φ x) * (U (φ x))⁻¹) := by
    rw [jet_C_mul (hB.add ((Sm.const (-1)).mul sw)), jet_add hB ((Sm.const (-1)).mul sw), jet_C_mul sw, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hκ0.ne', map_one, map_neg, map_one]; ring
  refine alg_false (Bj := jet (Bf al e b)) (G := fun i => (jet fun x => s x * φ x i) - X i) (βB := jet βb) p.hal hκ0 (jet_Bf p.hal e b) ?_ ?_ hβe hβ hβP
    (D := jet (fun x => κ⁻¹ * (Bf al e b x + -1 * (Bf al e b x * (Bf 1 (1 / 4) 0 (φ x) * (U (φ x))⁻¹)))))
    (A3 := jet (fun x => -1 * (κ⁻¹ * Bf al e b x * om (φ x) ^ 2 * (U (φ x))⁻¹ * (Bf 1 (1 / 4) 0 (φ x))⁻¹) * (s x ^ 22)⁻¹))
    (Y := jet (fun x => κ⁻¹ * Bf al e b x * ((U (φ x))⁻¹ + -1 * (om (φ x) * pf (φ x 0) (φ x 1) (φ x 2) * (U (φ x))⁻¹ * (Bf 1 (1 / 4) 0 (φ x))⁻¹))) *
          jet fun x => E (φ x)) ?_ ?_ ?_ ?_ ?_ (oE.mul_left _) ?_
  · rw [← jet_const, ← jet_sub hB (Sm.const _)]; exact jet_order_one (by rw [hκ, sub_self])
  · rw [← lap_C, hκD, sub_sub_cancel, mul_sub, ← hYV, ← hYB]
    simp only [lap, Fin.sum_univ_three, map_sub]; ring
  · rw [hX, jD, sub_self]; intro k _; simp
  · intro i
    simp only [hGe]
    refine Dg.add (Dg.add ((os.mul_ge (hφ2 i)).weak (by omega)) ?_) (hφ2 i)
    exact os.mul_ge ((Dg.X i).of_eq le_rfl)
  · exact hn 0 0 0 2 rfl rfl ((cf_second (cφ 0)).2 n0)
  · exact hn 1 2 0 0 rfl rfl ((cf_second (cφ 1)).1 n1)
  · exact hn 2 2 0 0 rfl rfl ((cf_second (cφ 2)).1 n2)
  · rw [← hElap]
    congr 1
    rw [show ∀ H F K : PS, H * F = ((H - 1) * F + (F - K)) + K by intros; ring, hp_add,
      hp_zero_of (((oH.mul_ge oE).weak (n := 25) (by omega)).add oE') (by omega), zero_add]

end

end Mo488270

namespace Mo488270

open MvPowerSeries Finset Filter
open scoped ContDiff Topology Matrix

noncomputable section

universe u

theorem main_false (h : type_of% @OMA.S_mo_488270.main.{u}) : False := by
  obtain ⟨r, hr, U, om, E, hU, som, om1, sE, hUe, hE24, hElap⟩ := exists_U
  obtain ⟨Ψ, hΨ⟩ := geo_red1 h hr hU
  have sU : Sm U := by
    filter_upwards [Metric.ball_mem_nhds (0 : E3) hr] with x hx using (hU x (by simpa using hx)).1
  have sN : Sm (Bf 1 (1 / 4) 0) := Bf_Sm one_pos _ _
  have hN1 : Bf 1 (1 / 4) 0 0 = 1 := by simp [Bf]
  have hU1 : U 0 = 1 := by
    have hE0 : E 0 = 0 := by
      rw [← jet_zero_coeff E, ← coeff_zero_eq_constantCoeff_apply]; exact hE24 0 (by simp)
    rw [hUe, hN1, hE0]; simp [pf]
  have hU0 : U 0 ≠ 0 := by rw [hU1]; norm_num
  have iU := sU.inv hU0
  have sw : Sm fun x => Bf 1 (1 / 4) 0 x / U x := by simpa only [div_eq_mul_inv] using sN.mul iU
  have hw0 : 0 < Bf 1 (1 / 4) 0 0 / U 0 := by rw [hN1, hU1]; norm_num
  obtain ⟨φ, p, hd⟩ := geo_red2 (f := fun x => Bf 1 (1 / 4) 0 x / U x) sw hw0 hΨ
  have hPf : Sm fun x : E3 => pf (x 0) (x 1) (x 2) := Sm.pf (a := fun i x => x i) sm_X
  have sn := (som.mul hPf).add sE
  have hW2 : Dg (12 ≤ ·) (jet (fun x => (U x)⁻¹ * (om x * pf (x 0) (x 1) (x 2) + E x)) - PP) := by
    rw [jet_mul iU sn, jet_add (som.mul hPf) sE, jet_mul som hPf, jet_pf',
      show jet (fun x => (U x)⁻¹) * (jet om * PP + jet E) - PP = (jet (fun x => (U x)⁻¹) - 1) * (jet om * PP) + (jet om - 1) * PP + jet (fun x => (U x)⁻¹) * jet E by ring]
    have o1 : Dg (1 ≤ ·) (jet (fun x => (U x)⁻¹) - 1) := by
      rw [← map_one C, ← jet_const, ← jet_sub iU (Sm.const _)]; exact jet_order_one (by rw [hU1]; norm_num)
    have o2 : Dg (1 ≤ ·) (jet om - 1) := by
      rw [← map_one C, ← jet_const, ← jet_sub som (Sm.const _)]; exact jet_order_one (by rw [om1]; norm_num)
    have o3 : Dg (11 ≤ ·) PP := Dg_PP.of_eq le_rfl
    exact ((o1.mul_ge (o3.mul_left _)).add (o2.mul_ge o3)).add ((hE24.mul_left _).weak (by omega))
  obtain ⟨μ, hμ, hA⟩ := linear_part (W := fun x => (U x)⁻¹ * (om x * pf (x 0) (x 1) (x 2) + E x)) (iU.mul sn) (by
    filter_upwards [sU.self_of_nhds.continuousAt.eventually_ne hU0] with x hx
    field_simp
    linear_combination -(hUe x)) hW2 p hd
  obtain ⟨al', e', b', φ', p', hJ, n0, n1, n2⟩ := normalize sw hw0 p μ hμ hA
  exact norm_false sU hU1 som om1 sE hUe hE24 hElap p' hJ n0 n1 n2

end

end Mo488270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488270.main) := fun h => Mo488270.main_false h
